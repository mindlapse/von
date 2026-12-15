#!/usr/bin/env python3
"""
von-e-282 — Is the Catalan coefficient vector the ONLY solution, or one choice among many?

QUESTION (`#896`, "why Catalan"). `VON-C-000611`/`-000610` prove the certificate

    D_k  =  k(n-k)e_k^2 - (k+1)(n-k+1)e_{k-1}e_{k+1}
         =  sum_{a<b} (l_a - l_b)^2 * w_k(l minus {a,b}),

    w_k(S) = sum_{i<k} catalan(k-1-i) * mshape(S, i, 2(k-1-i)).

The proof *derives* those coefficients. This asks the sharper question: **treat the coefficients as unknowns
`c_i >= 0` and solve for them.** If the system has a unique solution, the Catalan vector is FORCED by the
identity and "why Catalan" has a proof rather than an explanation. If the solution space has dimension > 1,
the Catalan vector is one non-negative choice among many and the certificate's coefficients are a
presentation, not a consequence.

METHOD. For fixed `k` and `n = 2k` (the smallest `n` at which every term's support is satisfied, so no
truncation confounds the answer), the identity is linear in `c`:

    A(lam) · c  =  d(lam),      A_i(lam) = sum_{a<b} (l_a-l_b)^2 * mshape(S_ab, i, 2(k-1-i))
                                d(lam)   = D_k(lam)

One equation per weight vector `lam`. Stack `k + 3` of them from a deterministic family, do exact Gaussian
elimination over `Fraction`, and report (a) the rank, (b) whether the Catalan vector is a solution,
(c) whether any solution other than Catalan exists.

ALSO REPORTED. The *smallest* capstone instance that exhibits a Catalan coefficient greater than one --
`catalan(j) > 1` needs `j >= 2`, so `k >= 3`; and `catalan(k-1)` survives only when `|S| >= 2k-2`, i.e.
`n >= 2k`, which means `C(2k,2) = k(2k-1)` pairs. That number decides whether instance-by-instance
formalisation can ever exhibit the Catalan content.

Stdlib only (no sympy). Deterministic: the weight family is fixed, not random.
Artefact written beside this script.
"""
import json
import pathlib
from fractions import Fraction
from itertools import combinations
from math import comb


def catalan(j):
    return comb(2 * j, j) // (j + 1)


def psc(r, items):
    return [frozenset(c) for c in combinations(sorted(items), r)]


def w_of(lam, x):
    return lam[x]


def esymm(lam, r, U):
    t = 0
    for A in psc(r, U):
        p = 1
        for a in A:
            p *= w_of(lam, a)
        t += p
    return t


def mshape(lam, U, i, b):
    tot = 0
    for A in psc(i, U):
        sq = 1
        for a in A:
            sq *= w_of(lam, a) ** 2
        inner = 0
        for B in psc(b, U - A):
            p = 1
            for y in B:
                p *= w_of(lam, y)
            inner += p
        tot += sq * inner
    return tot


def weight_vectors(k):
    """k+3 deterministic weight vectors on n = 2k points: positive, distinct, varied."""
    n = 2 * k
    fams = []
    fams.append(tuple(2 + 3 * x for x in range(n)))                    # linear
    fams.append(tuple(1 + x * x for x in range(n)))                    # quadratic
    fams.append(tuple(3 + x * x * x for x in range(n)))                # cubic
    fams.append(tuple(2 ** x + 1 for x in range(n)))                   # exponential
    fams.append(tuple(1 + (x + 1) * (x + 2) for x in range(n)))        # shifted quadratic
    fams.append(tuple(5 + 7 * x + x * x for x in range(n)))            # mixed
    while len(fams) < k + 3:
        m = len(fams)
        fams.append(tuple(1 + (x + 1) ** (m % 5 + 1) + x for x in range(n)))
    return fams[: k + 3]


def row_for(lam, k, n):
    U = frozenset(range(n))
    d = k * (n - k) * esymm(lam, k, U) ** 2 - (k + 1) * (n - k + 1) * esymm(lam, k - 1, U) * esymm(lam, k + 1, U)
    row = []
    for i in range(k):
        b = 2 * (k - 1 - i)
        acc = 0
        for a, bb in combinations(sorted(U), 2):
            comp = U - {a, bb}
            acc += (w_of(lam, a) - w_of(lam, bb)) ** 2 * mshape(lam, comp, i, b)
        row.append(Fraction(acc))
    return row, Fraction(d)


def gauss(rows, rhs, ncols):
    """Exact row reduction. Returns (rank, solution or None if underdetermined/inconsistent)."""
    M = [r[:] + [rhs[j]] for j, r in enumerate(rows)]
    nrows = len(M)
    piv_of_col = {}
    r = 0
    for c in range(ncols):
        piv = None
        for rr in range(r, nrows):
            if M[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for rr in range(nrows):
            if rr != r and M[rr][c] != 0:
                f = M[rr][c]
                M[rr] = [a - f * b2 for a, b2 in zip(M[rr], M[r])]
        piv_of_col[c] = r
        r += 1
        if r == nrows:
            break
    # inconsistency?
    for rr in range(r, nrows):
        if all(M[rr][c] == 0 for c in range(ncols)) and M[rr][ncols] != 0:
            return r, None, True
    sol = [Fraction(0)] * ncols
    for c, rr in piv_of_col.items():
        sol[c] = M[rr][ncols]
    return len(piv_of_col), sol, False


def main():
    out_rows = []
    for k in range(2, 5):
        n = 2 * k
        rows, rhs = [], []
        for lam in weight_vectors(k):
            rw, d = row_for(lam, k, n)
            rows.append(rw)
            rhs.append(d)
        rank, sol, inconsistent = gauss(rows, rhs, k)
        cat = [catalan(k - 1 - i) for i in range(k)]
        cat_ok = None if sol is None else (sol == [Fraction(c) for c in cat])
        # is the solution non-negative?
        nonneg = None if sol is None else all(v >= 0 for v in sol)
        # the smallest n at which catalan(k-1) survives, and the pair count there
        min_n_full = 2 * k
        pairs = comb(min_n_full, 2)
        out_rows.append({
            "k": k,
            "n": n,
            "unknowns": k,
            "equations": len(rows),
            "rank": rank,
            "underdetermined": rank < k,
            "inconsistent": inconsistent,
            "solution": None if sol is None else [str(v) for v in sol],
            "catalan_vector": cat,
            "solution_is_catalan": cat_ok,
            "solution_nonnegative": nonneg,
            "smallest_n_showing_catalan_k_minus_1": min_n_full,
            "pairs_at_that_n": pairs,
            "catalan_k_minus_1": catalan(k - 1),
            "catalan_gt_one": catalan(k - 1) > 1,
        })

    print("von-e-282  is the Catalan vector forced?   n = 2k, exact rational elimination")
    print()
    print(" k   n  unk  rank  underdet  inconsistent  solution == catalan  catalan vector  sol >= 0")
    for r in out_rows:
        print("%2d  %2d  %3d  %4d  %8s  %12s  %19s  %-12s  %s"
              % (r["k"], r["n"], r["unknowns"], r["rank"], r["underdetermined"], r["inconsistent"],
                 r["solution_is_catalan"], r["catalan_vector"], r["solution_nonnegative"]))
    print()
    print(" smallest instance exhibiting catalan > 1:")
    for r in out_rows:
        print("   k=%d: catalan(%d)=%d, needs n >= %d, i.e. C(%d,2) = %d pairs"
              % (r["k"], r["k"] - 1, r["catalan_k_minus_1"], r["smallest_n_showing_catalan_k_minus_1"],
                 r["smallest_n_showing_catalan_k_minus_1"], r["pairs_at_that_n"]))
    first = next((r for r in out_rows if r["catalan_gt_one"]), None)
    print(" first k with catalan(k-1) > 1: k=%d (catalan %d), at n=%d, %d pairs"
          % (first["k"], first["catalan_k_minus_1"], first["smallest_n_showing_catalan_k_minus_1"],
             first["pairs_at_that_n"]) if first else " none in range")

    res = {
        "experiment": "von-e-282",
        "question": "is the Catalan coefficient vector forced by the identity, or one choice among many?",
        "method": "exact rational Gaussian elimination on A(lam) c = d(lam), lam from a fixed deterministic family",
        "n_choice": "n = 2k: the smallest n at which every term's support is satisfied, so no truncation confounds the answer",
        "rows": out_rows,
        "verdict": "see rows: rank == k and solution == catalan means FORCED",
    }
    p = pathlib.Path(__file__).with_suffix(".json")
    p.write_text(json.dumps(res, indent=1) + "\n")
    print()
    print("wrote %s" % p.name)


if __name__ == "__main__":
    main()
