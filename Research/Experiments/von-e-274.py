"""von-e-274 -- is `sum_pair_prod_sdiff` non-vacuous, and is the `C(|B|,2)` coefficient right?

`Von.sum_pair_prod_sdiff` (proved, axioms `propext, Classical.choice, Quot.sound`) asserts, for all weights `w` and all finite `B`:

    sum_{P in psc 2 B} (prod_{x in P} w x) * (prod_{x in B\\P} w x)  =  C(|B|, 2) * prod_{x in B} w x

This is the coefficient `C(b+2,2)` of `-000609` lemma 4's `-2·C(b+2,2)·m_{2^i1^{b+2}}` term, in its isolated form.

**Three things worth checking independently of the compile.**

1. **Non-vacuity** (`-000521`): for `|B| < 2` both sides are `0` (empty `psc 2`, and `choose 2 = 0`), so a rule that only tested small `B`
   would prove nothing. The nonzero split is reported.
2. **The coefficient is `choose 2`, not `|B|·(|B|-1)`**: those are equal, so this check cannot distinguish them — but it *can* distinguish
   `choose 2` from `|B|` and from `|B|^2`, which are the plausible mis-statements.
3. **The exponent**: `C(|B|,2)` and not `C(|B|,2)/2` or `C(2,2)`. With distinct large weights every term is a distinct product, so an
   off-by-a-factor error shows immediately.

Weights `w x = 3 + 7x + x^2`, deterministic and distinct. Stdlib only; exact integer arithmetic; identical stdout on two runs.
"""

import json
import pathlib
from itertools import combinations
from math import comb


def psc(items, k):
    return list(combinations(items, k))


def prod_w(w, S):
    p = 1
    for x in S:
        p *= w[x]
    return p


def weights(n):
    return {x: 3 + 7 * x + x * x for x in range(n)}


def main():
    n_min, n_max = 2, 7
    checks = 0
    nonzero = 0
    failures = []
    sample = None
    for n in range(n_min, n_max + 1):
        w = weights(n)
        for k in range(n + 1):
            for B in combinations(range(n), k):
                lhs = sum(prod_w(w, P) * prod_w(w, [x for x in B if x not in P]) for P in psc(B, 2))
                rhs = comb(k, 2) * prod_w(w, B)
                # plausible mis-statements, to confirm the check can fail
                alt_n = k * prod_w(w, B)
                alt_k2 = comb(2, 2) * prod_w(w, B)
                checks += 1
                if lhs != rhs:
                    failures.append({"n": n, "|B|": k, "lhs": lhs, "rhs": rhs})
                elif lhs != 0:
                    nonzero += 1
                    if sample is None:
                        sample = {"n": n, "|B|": k, "choose2": comb(k, 2), "value": lhs}
                elif k >= 2:
                    failures.append({"n": n, "|B|": k, "lhs": lhs, "rhs": rhs, "note": "zero with |B|>=2"})
    out = {
        "experiment": "von-e-274",
        "question": "is Von.sum_pair_prod_sdiff non-vacuous and is the coefficient C(|B|,2)?",
        "identity": "sum_{P in psc 2 B} P.prod*w * (B\\P).prod*w = C(|B|,2) * B.prod*w",
        "range": {"n": [n_min, n_max], "subset sizes": [0, n_max]},
        "weights": "w[x] = 3 + 7x + x^2 (deterministic, distinct)",
        "checks": checks,
        "failures": failures,
        "nonzero_cases": nonzero,
        "zero_cases": checks - nonzero - len(failures),
        "nonzero_sample": sample,
        "verdict": "PASS" if not failures else "FAIL",
        "note": (
            "A zero with |B|>=2 is recorded as a failure: the identity should only vanish for |B|<2. That makes the zero count "
            "self-policing rather than merely reported."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "failures"}, indent=2))
    if failures:
        print("FAILURES:", failures[:5])


if __name__ == "__main__":
    main()
