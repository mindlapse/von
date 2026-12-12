"""VON-E-147 — 4x4 membership patterns with |det| >= 2: are any of them realisable?

On the transitive closure of a hereditarily finite set, membership is (a) irreflexive, (b) transitive, (c) extensional in the sense that distinct
nodes have distinct member sets (distinct columns).  Conversely any finite relation with (a)-(c) is the membership relation of some transitive set
(take down-sets).  So the realisable 4x4 patterns are exactly the transitive, irreflexive, column-distinct 0/1 matrices.

This enumerates all 2^12 zero-diagonal 4x4 patterns, keeps the realisable ones, and reports the determinant distribution.  If no realisable pattern
has |det| >= 2, the principal-minor bound |det| <= 1 holds at 4 and 's "impossible configuration" argument has a finite basis.
"""
import json
from itertools import product
from fractions import Fraction


def det4(M):
    """Exact determinant by cofactor expansion (integers only)."""
    def det(m):
        n = len(m)
        if n == 1: return m[0][0]
        if n == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
        total = 0
        for j in range(n):
            minor = [[m[i][k] for k in range(n) if k != j] for i in range(1, n)]
            total += ((-1) ** j) * m[0][j] * det(minor)
        return total
    return det(M)


def transitive(M, n=4):
    return all(not (M[i][j] and M[j][k]) or M[i][k] for i in range(n) for j in range(n) for k in range(n))


def irreflexive(M, n=4):
    return all(M[i][i] == 0 for i in range(n))


def col_distinct(M, n=4):
    cols = [tuple(M[i][j] for i in range(n)) for j in range(n)]
    return len(set(cols)) == n


counts = {}
realisable_big = []
total = 0
for bits in product([0, 1], repeat=12):
    M = [[0]*4 for _ in range(4)]
    it = iter(bits)
    for i in range(4):
        for j in range(4):
            if i != j:
                M[i][j] = next(it)
    total += 1
    if not (irreflexive(M) and transitive(M) and col_distinct(M)):
        continue
    d = det4(M)
    counts[d] = counts.get(d, 0) + 1
    if abs(d) >= 2:
        realisable_big.append({"M": M, "det": d})

out = {"experiment": "VON-E-147",
       "patterns_enumerated": total,
       "realisable": sum(counts.values()),
       "det_distribution": {str(k): v for k, v in sorted(counts.items())},
       "max_abs_det": max((abs(k) for k in counts), default=0),
       "realisable_with_abs_det_ge_2": len(realisable_big),
       "examples": realisable_big[:2],
       "verdict": "nonzero realisable_with_abs_det_ge_2 refutes |det| <= 1 for 4x4 principal minors of membership matrices"}
print(json.dumps(out, indent=2)[:1200])
open("von-e-147.json", "w").write(json.dumps(out, indent=2))
