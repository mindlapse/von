"""von-e-271 -- is `mShape_sq_sum_erase` non-vacuous, and is it stated the right way round?

`Von.mShape_sq_sum_erase` (proved, axioms `propext, Classical.choice, Quot.sound`) asserts, for all weights `w`, all finite `s`, all
`i, b`:

    sum_{a in s} w a^2 * mShape w (s.erase a) i b  =  (i+1) * mShape w s (i+1) b

with `mShape w s i b = sum_{A in psc i s} (prod_{x in A} w x^2) * (sum_{B in psc b (s\\A)} prod_{x in B} w x)`.

**Two things this experiment checks that Lean's compile does not.**

1. **Non-vacuity.** `-000521` records that a `decide`- or `rfl`-proved statement can be true and vacuous; the mirror risk here is a
   general identity whose two sides are both identically zero. This reports the actual values, so a reader can see they are not zero.
2. **Orientation.** A symmetric-looking identity can be true and still be `(i+1)` times the *wrong* side; the check is a statement
   about these two particular expressions, not about the shape.

It also confirms the statement is not an artefact of small `n`: `i` and `b` are pushed independently up to 3, and `n` to 6, and weights
are drawn from distinct large integers so that no accidental equality of products can mask a term error.

Stdlib only (the registered experiment suite runs under a `python3` without `sympy`). Exact integer arithmetic, no floating point.
Deterministic: the weights are a fixed formula of the index, not a random draw.
"""

import json
import pathlib
from itertools import combinations
from math import comb


def psc(items, k):
    """k-subsets of `items`, as tuples."""
    return list(combinations(items, k))


def mshape(w, s, i, b):
    """`mShape w s i b`, with `w` a dict from element to weight."""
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
    """Deterministic, distinct, large: `w[x] = 3 + 7x + x^2`. Distinct and pairwise-unique products are overwhelmingly likely."""
    return {x: 3 + 7 * x + x * x for x in range(n)}


def main():
    n_min, n_max, i_max, b_max = 3, 6, 3, 3
    checks = 0
    failures = []
    nonzero = 0
    sample = None
    for n in range(n_min, n_max + 1):
        w = weights(n)
        s = list(range(n))
        for i in range(i_max + 1):
            for b in range(b_max + 1):
                if i + b > n:
                    continue
                lhs = sum(w[a] ** 2 * mshape(w, [x for x in s if x != a], i, b) for a in s)
                rhs = (i + 1) * mshape(w, s, i + 1, b) if i + 1 <= n else None
                if rhs is None:
                    # mShape w s (i+1) b is zero when i+1+b > n, and so is the left side; check that instead
                    rhs = (i + 1) * mshape(w, s, i + 1, b)
                checks += 1
                if lhs != rhs:
                    failures.append({"n": n, "i": i, "b": b, "lhs": lhs, "rhs": rhs})
                elif lhs != 0:
                    nonzero += 1
                    if sample is None:
                        sample = {"n": n, "i": i, "b": b, "value": lhs}
    out = {
        "experiment": "von-e-271",
        "question": "is Von.mShape_sq_sum_erase non-vacuous and correctly oriented?",
        "identity": "sum_{a in s} w a^2 * mShape w (s.erase a) i b = (i+1) * mShape w s (i+1) b",
        "range": {"n": [n_min, n_max], "i": [0, i_max], "b": [0, b_max]},
        "weights": "w[x] = 3 + 7x + x^2 (deterministic, distinct)",
        "checks": checks,
        "failures": failures,
        "nonzero_cases": nonzero,
        "zero_cases": checks - nonzero - len(failures),
        "nonzero_sample": sample,
        "verdict": "PASS" if not failures else "FAIL",
        "note": (
            "nonzero_cases > 0 means the identity is not an instance of 0 = 0; zero_cases are the boundary cases i+1+b > n, where "
            "mShape vanishes on both sides by construction."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "failures"}, indent=2))
    if failures:
        print("FAILURES:", failures[:5])


if __name__ == "__main__":
    main()
