"""VON-E-152 — the terminology collision: "membership matrix" on a set's ELEMENTS vs on its CLOSURE.

Take the VON-C-000199 configuration as the membership pattern of a five-element SET x (x itself not transitive):

    x = {a, b, c, d, e}   with   a in c, a in e, b in c, b in d, c in d, c in e

On the elements of x this is a legitimate membership matrix: irreflexive, nothing else required.  Its closure, however, is forced by transitivity
(a in c and c in d => a in d, etc.), and the extra memberships destroy the det-2 minor.

This script builds both matrices and prints both determinants, plus the closure's full membership table.
"""
import json

names = ["a", "b", "c", "d", "e"]
idx = {n: i for i, n in enumerate(names)}
memberships = [("a", "c"), ("a", "e"), ("b", "c"), ("b", "d"), ("c", "d"), ("c", "e")]

n = 5
# convention of VON-C-000199: entry (row, col) = 1 iff the ROW vertex is a member of the COLUMN vertex
M = [[0]*n for _ in range(n)]
for u, v in memberships:
    M[idx[u]][idx[v]] = 1

rows = [idx["a"], idx["b"], idx["c"]]      # ranks 0,1,2  (members)
cols = [idx["c"], idx["d"], idx["e"]]      # ranks 2,3,4  (containers)


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


sub = [[M[r][c] for c in cols] for r in rows]

# closure: add all transitive consequences u in v & v in w => u in w
C = [row[:] for row in M]
changed = True
while changed:
    changed = False
    for v in range(n):
        for u in range(n):
            if C[u][v]:
                for w in range(n):
                    if C[v][w] and not C[u][w]:
                        C[u][w] = 1; changed = True

subC = [[C[r][c] for c in cols] for r in rows]

out = {"experiment": "VON-E-152",
       "set_level_minor": sub, "set_level_det": det(sub),
       "closure_minor": subC, "closure_det": det(subC),
       "added_memberships": [(f"{names[u]} in {names[v]}") for u in range(n) for v in range(n) if C[u][v] and not M[u][v]],
       "verdict": "det 2 at the set level and not at the closure level is exactly the collision: the two matrices are different objects"}
print(json.dumps(out, indent=2))
open("von-e-152.json", "w").write(json.dumps(out, indent=2))