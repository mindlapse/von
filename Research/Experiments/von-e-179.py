"""VON-E-179 — does representation cost see the determinant?

`VON-C-000352`: the floor `k` is attained by `k^k` patterns, and the construction puts rows on the `k`-chain, so every column is a
row-subset.  With only `k` nodes available (the chain), each column is a chain element `a_j = {a_{j-1}}`, i.e. a column with AT MOST ONE 1,
and `a_0 = {}` is the zero column — so at most `k-1` columns are non-empty and the matrix cannot be a permutation matrix.

Conjecture: `m(A) = k  =>  det A = 0`, i.e. every pattern realisable on `k` nodes is singular, so `det A != 0 => m(A) >= k+1`.

This tests it on the construction cost (an upper bound on m, exact for the cheap end) for `k <= 4`.
"""
import json
from itertools import product


def chain(k):
    rows = [frozenset()]
    for _ in range(k - 1):
        rows.append(frozenset({rows[-1]}))
    return rows


def cl(sets):
    seen, stack = set(), list(sets)
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


def build(A, k):
    rows = chain(k)
    cols = [frozenset({rows[i] for i in range(k) if A[i][j]}) for j in range(k)]
    return len(cl(rows + cols))


def det(M):
    k = len(M)
    if k == 1: return M[0][0]
    if k == 2: return M[0][0]*M[1][1] - M[0][1]*M[1][0]
    t = 0
    for j in range(k):
        minor = [[M[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1) ** j) * M[0][j] * det(minor)
    return t


report = {}
for k in (2, 3, 4):
    cheap_nonsingular = []
    nonsingular_costs = {}
    cheap_total = cheap_det0 = 0
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        c = build(M, k)
        d = det(M)
        if c == k:
            cheap_total += 1
            if d == 0:
                cheap_det0 += 1
            else:
                cheap_nonsingular.append(M)
        if d != 0:
            nonsingular_costs[c] = nonsingular_costs.get(c, 0) + 1
    report[k] = {
        "patterns_at_floor_k": cheap_total,
        "of_which_singular": cheap_det0,
        "cheap_but_nonsingular": len(cheap_nonsingular),
        "example": cheap_nonsingular[:2],
        "costs_of_nonsingular": dict(sorted(nonsingular_costs.items())),
        "min_cost_nonsingular": min(nonsingular_costs) if nonsingular_costs else None,
        "k_plus_1": k + 1,
    }
    print(f"k={k}: floor-k patterns {cheap_total}, singular among them {cheap_det0}, "
          f"nonsingular costs {dict(sorted(nonsingular_costs.items()))}", flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-179.json", "w"), indent=2, default=str)
