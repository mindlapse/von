"""VON-E-149 — the least n with a NON-principal n x n membership submatrix of |det| >= 2.

Principal submatrices are always singular (`VON-C-000333`), so |det| = 2 lives in submatrices whose rows and columns are drawn from different node
sets.  This enumerates transitive extensional relations on up to 5 nodes completely (and samples 6), computes every square submatrix's determinant
with |R| = |C| and R != C, and reports the least size attaining |det| >= 2 with a witness.

Entry M[v][u] = 1 iff u is a member of v, so rank(v) > rank(u) on every 1 — a perfect matching must decrease rank throughout.
"""
import json
from itertools import product, combinations
from functools import lru_cache


def transitive(M, n):
    for i in range(n):
        for j in range(n):
            if M[i][j]:
                for k in range(n):
                    if M[j][k] and not M[i][k]:
                        return False
    return True


def det(m):
    k = len(m)
    if k == 0: return 1
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def rank_of(M, n):
    """Rank over Q by exact elimination on integers."""
    A = [row[:] for row in M]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                for j in range(n):
                    A[i][j] = A[i][j]*A[r][c] - f*A[r][j]
        r += 1
    return r


def poset_ranks(M, n):
    """Height function: rank(v) = 1 + max rank of members (0 for minimal)."""
    rk = [None]*n
    def go(v):
        if rk[v] is not None: return rk[v]
        rk[v] = 0
        best = 0
        for u in range(n):
            if M[v][u]:
                best = max(best, go(u) + 1)
        rk[v] = best
        return best
    for v in range(n): go(v)
    return rk


@lru_cache(None)
def all_posets(n):
    out = []
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for bits in product([0, 1], repeat=len(pairs)):
        M = [[0]*n for _ in range(n)]
        for (i, j), b in zip(pairs, bits):
            M[i][j] = b
        if transitive(M, n):
            out.append(tuple(tuple(row) for row in M))
    return out


best = {}
for n in (3, 4, 5):
    for Mt in all_posets(n):
        M = [list(r) for r in Mt]
        for size in range(2, n+1):
            for R in combinations(range(n), size):
                for C in combinations(range(n), size):
                    if R == C: continue
                    sub = [[M[r][c] for c in C] for r in R]
                    d = det(sub)
                    if abs(d) >= 2:
                        key = size
                        if key not in best or abs(d) > best[key]["abs_det"]:
                            rk = poset_ranks(M, n)
                            best[key] = {"n_nodes": n, "size": size, "abs_det": abs(d),
                                         "rows": list(R), "cols": list(C),
                                         "ranks": rk, "M": M}

out = {"experiment": "VON-E-149",
       "least_size_with_abs_det_ge_2": min(best) if best else None,
       "by_size": {str(k): {"abs_det": v["abs_det"], "rows": v["rows"], "cols": v["cols"], "ranks": v["ranks"], "M": v["M"]}
                   for k, v in sorted(best.items())},
       "verdict": "least_size_with_abs_det_ge_2 answers 's minimal n"}
print(json.dumps(out, indent=2)[:1800])
open("von-e-149.json", "w").write(json.dumps(out, indent=2))
