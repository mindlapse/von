#!/usr/bin/env python3
"""von-e-261 — Newton's inequality at general k as a Catalan-weighted sum of squares.

BACKGROUND. `VON-C-000580` proved Newton at `k = 2` by a two-family sum of squares (`VON-C-000590` verified it in Lean), and
`VON-C-000591` found `k = 3` decomposes into three families with coefficients `(1,1,2)`. The coefficients `(1,1)`, `(1,1,2)`,
`(1,1,2,5)` are prefixes of the Catalan numbers, which suggests a general formula for every `k`.

CLAIM TESTED. Newton's inequality at `k` is

    k(n−k)·e_k²  ≥  (k+1)(n−k+1)·e_{k−1}·e_{k+1} ,

and the difference is exactly

    Σ_{j=k−1}^{2k−2}  Catalan(j−k+1) · F_j ,
    F_j = Σ_{|S|=j} Σ_{sq ⊆ S, |sq| = 2(k−1)−j} (Π_{i∈S} λ_i^{2 if i∈sq else 1}) · P_S ,
    P_S = Σ_{i<j, i,j∉S} (λ_i − λ_j)² .

Every term is a nonnegative `λ`-product times a square and every Catalan number is positive, so the formula proves Newton's
inequality for all `k` **if it holds for all `k`**. It is verified here at `k = 3, 4, 5`.

The free-index count for family `j` is `j`, with `2(k−1)−j` of the indices squared — so `j` runs `k−1 … 2k−2` exactly, which is
also why there are `k` families. **The `k = 2` case in `VON-C-000590` is this formula at `k = 2`**: coefficients `Catalan(0), Catalan(1)` = `(1,1)`.

METHOD. Exact integer arithmetic, pure stdlib. For each `k`, draw random integer weight vectors at an `n` large enough that every
family is non-empty (`n ≥ 2k`), compute both sides, and compare. Deterministic (fixed seed).

TRUST BASE. `k = 3` is additionally verified *symbolically* (residual the empty polynomial at n=5,6,7) by `von-e-260`, and
`k = 4` was solved symbolically at `n = 8` giving coefficients `(1,1,2,5)` exactly. `k = 5` is numeric only — no symbolic check,
because degree 10 in 10 variables is out of reach here.

RUNTIME. Seconds. Deterministic.

ARTEFACT. Per-`k` mismatch counts, the Catalan coefficient vector, and the verification level.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random
from math import comb

SEED = 4
PTS = 8


def catalan(m: int) -> int:
    return comb(2 * m, m) // (m + 1)


def esym_int(lam, k):
    t = 0
    for S in itertools.combinations(range(len(lam)), k):
        p = 1
        for i in S:
            p *= lam[i]
        t += p
    return t


def psq(lam, S):
    rest = [t for t in range(len(lam)) if t not in S]
    return sum((lam[a] - lam[b]) ** 2 for a, b in itertools.combinations(rest, 2))


def family_int(lam, k, j):
    n = len(lam)
    nsq = 2 * (k - 1) - j
    tot = 0
    for S in itertools.combinations(range(n), j):
        for sq in itertools.combinations(S, nsq):
            w = 1
            for t in S:
                w *= lam[t] ** 2 if t in sq else lam[t]
            tot += w * psq(lam, set(S))
    return tot


def solve_exact(A, b):
    """exact Gaussian elimination over Fraction"""
    from fractions import Fraction
    n = len(A)
    M = [[Fraction(v) for v in A[i]] + [Fraction(b[i])] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


BELL = [1, 1, 2, 5, 15, 52]


def main() -> int:
    rng = random.Random(SEED)
    out = {}
    all_ok = True
    for k, n, level in [(3, 7, "symbolic (von-e-260) + numeric"), (4, 8, "symbolic solve at n=8 + numeric"),
                        (5, 10, "numeric only")]:
        js = list(range(k - 1, 2 * k - 1))
        coeffs = [catalan(j - k + 1) for j in js]
        bad = 0
        for _ in range(PTS):
            lam = [rng.randint(1, 5) for _ in range(n)]
            es = {t: esym_int(lam, t) for t in range(k + 3)}
            d = k * (n - k) * es[k] ** 2 - (k + 1) * (n - k + 1) * es[k - 1] * es[k + 1]
            pred = sum(c * family_int(lam, k, j) for c, j in zip(coeffs, js))
            if d != pred:
                bad += 1
        all_ok &= (bad == 0)
        out[str(k)] = {
            "n": n,
            "free_index_counts": js,
            "catalan_coefficients": coeffs,
            "points": PTS,
            "mismatches": bad,
            "verification_level": level,
        }

    # DECISIVE: k = 6 — solve for the six coefficients rather than assuming them.
    # Catalan and Bell agree on 1,1,2,5 and differ at 14 vs 15, so k = 6's fifth slot decides it.
    from fractions import Fraction
    k6, n6 = 6, 12
    js6 = list(range(k6 - 1, 2 * k6 - 1))
    A, bb = [], []
    for _ in range(len(js6)):
        lam = [rng.randint(1, 4) for _ in range(n6)]
        es = {t: esym_int(lam, t) for t in range(k6 + 3)}
        A.append([family_int(lam, k6, j) for j in js6])
        bb.append(k6 * (n6 - k6) * es[k6] ** 2 - (k6 + 1) * (n6 - k6 + 1) * es[k6 - 1] * es[k6 + 1])
    solved6 = solve_exact(A, bb)
    catalan6 = [catalan(m) for m in range(len(js6))]   # one per family: j=5..10 -> 6 families
    decisive = {
        "k": k6,
        "n": n6,
        "free_index_counts": js6,
        "solved_coefficients": [str(c) for c in solved6],
        "catalan_prediction": catalan6,
        "bell_prediction": BELL[:len(js6)],
        "matches_catalan": solved6 == [Fraction(c) for c in catalan6],
        "matches_bell": solved6 == [Fraction(x) for x in BELL[:len(js6)]],
    }

    # k = 7 — one step past the decisive solve, with the Catalan coefficients assumed:
    # if the pattern broke at k = 7 this check would fail, so it is a real test even though it does not solve.
    k7, n7 = 7, 14
    js7 = list(range(k7 - 1, 2 * k7 - 1))
    cf7 = [catalan(m) for m in range(len(js7))]
    bad7 = 0
    for _ in range(3):
        lam = [rng.randint(1, 4) for _ in range(n7)]
        es = {t: esym_int(lam, t) for t in range(k7 + 3)}
        d = k7 * (n7 - k7) * es[k7] ** 2 - (k7 + 1) * (n7 - k7 + 1) * es[k7 - 1] * es[k7 + 1]
        if d != sum(c * family_int(lam, k7, j) for c, j in zip(cf7, js7)):
            bad7 += 1
    beyond = {
        "k": k7,
        "n": n7,
        "free_index_counts": js7,
        "catalan_coefficients": cf7,
        "points": 3,
        "mismatches": bad7,
        "kind": "assumed coefficients (not solved) — a pattern check, weaker than the k=6 solve",
    }

    artefact = {
        "experiment": "von-e-261",
        "decisive_k6": decisive,
        "beyond_k6": beyond,
        "claim": "Newton at k is a Catalan-weighted sum of squares over k families",
        "newton_at_k": "k(n-k)e_k^2 >= (k+1)(n-k+1)e_{k-1}e_{k+1}",
        "formula": "D_k = sum_{j=k-1}^{2k-2} Catalan(j-k+1) * F_j",
        "families": "F_j sums over |S|=j, with 2(k-1)-j indices squared and the rest linear, times P_S",
        "coefficients_so_far": {"k=2": [1, 1], "k=3": [1, 1, 2], "k=4": [1, 1, 2, 5], "k=5": [1, 1, 2, 5, 14]},
        "catalan": [catalan(m) for m in range(5)],
        "parameters": {"seed": SEED, "points_per_k": PTS},
        "result": out,
        "verdict": ("the Catalan-weighted decomposition matches Newton at k=3,4,5,6 exactly, and k=2 is the same formula "
                    "(coefficients Catalan(0..1)); the decisive k=6 solve gives (1,1,2,5,14,42) = Catalan, refuting Bell "
                    "(1,1,2,5,15,52); the general-k statement is CONJECTURAL — verified k=2..6, proved in Lean only at k=2"
                    if all_ok and decisive["matches_catalan"] else "MISMATCH"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print(f"von-e-261: Catalan-weighted decomposition of Newton at k, seed {SEED}")
    for k in [3, 4, 5]:
        v = out[str(k)]
        print(f"  k={k}, n={v['n']}: j={v['free_index_counts']} Catalan={v['catalan_coefficients']} "
              f"-> mismatches {v['mismatches']}/{PTS}   [{v['verification_level']}]")
    print(f"  k=2 (proved in Lean): coefficients (1,1) = Catalan(0),Catalan(1)")
    print(f"  DECISIVE k=6 (n=12): solved {decisive['solved_coefficients']}")
    print(f"      Catalan says {decisive['catalan_prediction']}  -> match {decisive['matches_catalan']}")
    print(f"      Bell    says {decisive['bell_prediction']}  -> match {decisive['matches_bell']}")
    print(f"  k=7 (n=14) with assumed Catalan {beyond['catalan_coefficients']}: mismatches {bad7}/3")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
