"""von-e-272 -- is `mShape_sum_erase` (`-000609` lemma 2) non-vacuous and correctly oriented?

`Von.mShape_sum_erase` (proved, axioms `propext, Classical.choice, Quot.sound`) asserts, for all weights `w`, all finite `s`, all `i, b`:

    sum_{a in s} mShape w (s.erase a) i b  =  (|s| - i - b) * mShape w s i b

with `mShape w s i b = sum_{A in psc i s} (prod_{x in A} w x^2) * (sum_{B in psc b (s\\A)} prod_{x in B} w x)`.

**Two things Lean's compile does not give.**

1. **Non-vacuity** (`-000521`): a general identity can hold because both sides vanish. The truncating subtraction `|s| - i - b` makes this
   the *most* likely failure mode here — whenever `i + b > |s|` the right side is `0` by truncation, so a large share of cases are
   automatically zero and prove nothing. This reports how many cases were nonzero, so the check cannot be mistaken for a rule that
   examined only the degenerate ones (`-000522`).
2. **Orientation**: `(n - i - b)` is asymmetric — `(n - i) - b` and `n - (i + b)` agree, but `(n - b)` does not, and a right-hand side of
   `(n - b) * mShape` would still be plausible-looking. The check tests the stated expression.

Weights are `w x = 3 + 7x + x^2`, deterministic and distinct, so no accidental product equality can mask a term error. Stdlib only; exact
integer arithmetic. Deterministic: identical stdout on two runs.
"""

import json
import pathlib
from itertools import combinations


def psc(items, k):
    return list(combinations(items, k))


def mshape(w, s, i, b):
    total = 0
    for A in psc(s, i):
        sq = 1
        for x in A:
            sq *= w[x] ** 2
        rest = [x for x in s if x not in A]
        inner = 0
        for B in psc(rest, b):
            pr = 1
            for x in B:
                pr *= w[x]
            inner += pr
        total += sq * inner
    return total


def weights(n):
    return {x: 3 + 7 * x + x * x for x in range(n)}


def main():
    n_min, n_max, i_max, b_max = 3, 7, 3, 3
    checks = 0
    nonzero = 0
    failures = []
    sample = None
    for n in range(n_min, n_max + 1):
        w = weights(n)
        s = list(range(n))
        for i in range(i_max + 1):
            for b in range(b_max + 1):
                lhs = sum(mshape(w, [x for x in s if x != a], i, b) for a in s)
                factor = n - i - b
                if factor < 0:
                    factor = 0
                rhs = factor * mshape(w, s, i, b)
                checks += 1
                if lhs != rhs:
                    failures.append({"n": n, "i": i, "b": b, "lhs": lhs, "rhs": rhs})
                elif lhs != 0:
                    nonzero += 1
                    if sample is None:
                        sample = {"n": n, "i": i, "b": b, "factor": factor, "value": lhs}
    out = {
        "experiment": "von-e-272",
        "question": "is Von.mShape_sum_erase non-vacuous and correctly oriented?",
        "identity": "sum_{a in s} mShape w (s.erase a) i b = (|s| - i - b) * mShape w s i b",
        "range": {"n": [n_min, n_max], "i": [0, i_max], "b": [0, b_max]},
        "weights": "w[x] = 3 + 7x + x^2 (deterministic, distinct)",
        "checks": checks,
        "failures": failures,
        "nonzero_cases": nonzero,
        "zero_cases": checks - nonzero - len(failures),
        "nonzero_sample": sample,
        "verdict": "PASS" if not failures else "FAIL",
        "note": (
            "Truncating subtraction makes i+b>|s| cases zero on the right automatically; nonzero_cases counts the cases that actually "
            "test the identity. A check with nonzero_cases=0 would prove nothing."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "failures"}, indent=2))
    if failures:
        print("FAILURES:", failures[:5])


if __name__ == "__main__":
    main()
