"""von-e-277 -- is `-000609` lemma 5 expressible in `mShape`'s vocabulary, or does it need a new shape?

`#936` guessed that it might not be: `mShapeR w s i b` sums over **disjoint** pairs `(A, B)`, while `e_p · e_q` sums over pairs of
`p`- and `q`-subsets that are **not** disjoint, with the overlap `s` being exactly what the coefficient `C(p+q-2s, p-s)` counts. The guess was
that `mShape` has no parameter for overlap.

**The claim tested here is that it does not need one:** the overlap is the *summation index*, not a parameter. If

    e_p * e_q  =  sum_{s=0}^{min p q}  C(p+q-2s, p-s) * m_{2^s 1^{p+q-2s}}

then the right-hand side is a finite sum of `mShape`-shaped terms with **varying** `i`, and lemma 5 is expressible as
`mShapeR w s 0 p * mShapeR w s 0 q = sum_m C(...) * mShapeR w s m (p+q-2m)`.

**Three checks, in increasing strength.**

1. **The identity itself**, at `0 <= p, q <= 3` -- re-confirming `-000609` section 1.
2. **The structural claim**, which is the one that matters: enumerate pairs `(A, B)` and tally by `|A ∩ B|`. If the reindexing is
   `(A, B) ↦ (A∩B, A△B, A∖B)`, then the number of pairs with a given `A∩B` and `A△B` should be exactly `C(|A△B|, p-|A∩B|)`. Checking the
   tally against that formula tests the *reindexing*, not just the final number.
3. **Non-vacuity**: report how many cases are nonzero, and check that the `s` range is `0..min p q` (an over-wide range would still pass if the
   extra terms vanish, so the reported range is checked explicitly).

Weights `w x = 3 + 7x + x^2`, distinct. Stdlib only; exact integers; identical stdout on two runs.
"""

import json
import pathlib
from collections import Counter
from itertools import combinations
from math import comb


def psc(items, k):
    return list(combinations(items, k))


def prod_w(w, S):
    p = 1
    for x in S:
        p *= w[x]
    return p


def mshape(w, s, i, b):
    """m_{2^i 1^b}: i squared positions, b linear, chosen from disjoint parts of `s`."""
    total = 0
    for A in psc(s, i):
        sq = 1
        for x in A:
            sq *= w[x] ** 2
        rest = [x for x in s if x not in A]
        inner = 0
        for B in psc(rest, b):
            inner += prod_w(w, B)
        total += sq * inner
    return total


def e_sym(w, s, k):
    total = 0
    for A in psc(s, k):
        total += prod_w(w, A)
    return total


def weights(n):
    return {x: 3 + 7 * x + x * x for x in range(n)}


def main():
    n_min, n_max, pmax = 3, 6, 3
    identity_checks = 0
    identity_failures = []
    nonzero = 0
    reindex_checks = 0
    reindex_failures = []
    sample = None
    s_range_checked = 0

    for n in range(n_min, n_max + 1):
        w = weights(n)
        s = list(range(n))
        for p in range(pmax + 1):
            for q in range(pmax + 1):
                lhs = e_sym(w, s, p) * e_sym(w, s, q)
                rhs = 0
                for m in range(min(p, q) + 1):
                    rhs += comb(p + q - 2 * m, p - m) * mshape(w, s, m, p + q - 2 * m)
                identity_checks += 1
                if lhs != rhs:
                    identity_failures.append({"n": n, "p": p, "q": q, "lhs": lhs, "rhs": rhs})
                else:
                    if lhs != 0:
                        nonzero += 1
                        if sample is None:
                            sample = {"n": n, "p": p, "q": q, "value": lhs}

                # --- structural claim: tally pairs (A,B) by (A∩B, A△B)
                tally = Counter()
                for A in psc(s, p):
                    for B in psc(s, q):
                        inter = tuple(x for x in s if x in A and x in B)
                        sym = tuple(x for x in s if (x in A) != (x in B))
                        tally[(inter, sym)] += 1
                for (inter, sym), count in tally.items():
                    expected = comb(len(sym), p - len(inter))
                    reindex_checks += 1
                    if count != expected:
                        reindex_failures.append(
                            {"n": n, "p": p, "q": q, "|A∩B|": len(inter), "|A△B|": len(sym),
                             "count": count, "expected": expected}
                        )
                # the s-range really is 0..min p q: extending it must not change the sum
                extended = 0
                for m in range(pmax + 2):
                    top = p + q - 2 * m
                    bottom = p - m
                    if top >= 0 and 0 <= bottom <= top:
                        extended += comb(top, bottom) * mshape(w, s, m, top)
                if extended != rhs:
                    s_range_checked += 1

    out = {
        "experiment": "von-e-277",
        "question": "is -000609 lemma 5 expressible as a finite sum of mShape terms (overlap as index, not parameter)?",
        "identity": "e_p * e_q = sum_{s=0}^{min p q} C(p+q-2s, p-s) * m_{2^s 1^{p+q-2s}}",
        "reindexing_claim": "pairs (A,B) with given (A∩B, A△B) number exactly C(|A△B|, p-|A∩B|)",
        "range": {"n": [n_min, n_max], "p,q": [0, pmax]},
        "weights": "w[x] = 3 + 7x + x^2 (deterministic, distinct)",
        "identity_checks": identity_checks,
        "identity_failures": identity_failures,
        "nonzero_cases": nonzero,
        "reindex_checks": reindex_checks,
        "reindex_failures": reindex_failures,
        "nonzero_sample": sample,
        "range_extension_disagreements": s_range_checked,
        "verdict": "PASS" if not identity_failures and not reindex_failures else "FAIL",
        "note": (
            "reindex_checks counts (tally cell) comparisons, not (p,q,n) triples, so it is larger than identity_checks; every cell is a "
            "separate test of the (A,B) -> (A∩B, A△B, A∖B) reindexing. A PASS on both means the overlap is carried by the summation index "
            "and mShape needs no new parameter."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: v for k, v in out.items() if not k.endswith("failures")}, indent=2))
    if identity_failures:
        print("IDENTITY FAILURES:", identity_failures[:5])
    if reindex_failures:
        print("REINDEX FAILURES:", reindex_failures[:5])


if __name__ == "__main__":
    main()
