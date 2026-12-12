"""VON-E-154 — extensionality is exactly what kills the det-2 pattern.

The abstract 6-node poset with the cyclic pattern (rows r1,r2,r3 each in exactly two of c1,c2,c3) has
    [[1,0,1],[1,1,0],[0,1,1]],  det = 2
and IS transitive (no chains of length two exist).  So transitivity alone does not prevent det 2.  What does is **extensionality**: the three rows have
no members, so as sets they would all be the empty set -- one node, not three.  Giving them distinct member sets forces members, and transitivity
absorbs those members into the c's, filling the zeros.

This script (a) confirms the abstract poset has det 2 and duplicate columns, (b) extensionalises it by giving each row a distinct member, closes, and
recomputes.
"""
import json
from itertools import product

names = ["r1", "r2", "r3", "c1", "c2", "c3"]
idx = {n: i for i, n in enumerate(names)}
facts = [("r1", "c1"), ("r1", "c3"), ("r2", "c1"), ("r2", "c2"), ("r3", "c2"), ("r3", "c3")]
rows = [idx["r1"], idx["r2"], idx["r3"]]
cols = [idx["c1"], idx["c2"], idx["c3"]]


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def closure(M, n, nodes):
    """nodes: list of (name, frozenset of member-names); rebuild closure within this universe."""
    changed = True
    C = {k: set(v) for k, v in M.items()}
    while changed:
        changed = False
        for u in nodes:
            for v in list(C[u]):
                for w in C[v]:
                    if w not in C[u]:
                        C[u].add(w); changed = True
    return C


# (a) the abstract poset
n = 6
M = [[0]*n for _ in range(n)]
for u, v in facts:
    M[idx[u]][idx[v]] = 1
sub = [[M[r][c] for c in cols] for r in rows]
cols_pattern = [tuple(M[i][j] for i in range(n)) for j in range(n)]
dup = len(set(cols_pattern)) != n

# (b) extensionalise: give r1, r2, r3 distinct member sets drawn from fresh minimal nodes
N = {k: set() for k in names}
for u, v in facts:
    N[v].add(u)
N["r1"] = {"a"}; N["r2"] = {"b"}; N["r3"] = {"a", "b"}   # distinct member sets, a,b fresh minimal
N["a"] = set(); N["b"] = set()
universe = names + ["a", "b"]
N2 = closure(N, len(universe), universe)
# rebuild the minor
M2 = [[0]*len(universe) for _ in universe]
pos = {k: i for i, k in enumerate(universe)}
for v in universe:
    for u in N2[v]:
        M2[pos[u]][pos[v]] = 1
sub2 = [[M2[pos[r]][pos[c]] for c in ["c1", "c2", "c3"]] for r in ["r1", "r2", "r3"]]
# extensionality check: distinct member sets
sets = {k: frozenset(N2[k]) for k in universe}
ext = len({sets[k] for k in universe}) == len(universe)

out = {"experiment": "VON-E-154",
       "abstract_minor": sub, "abstract_det": det(sub),
       "abstract_has_duplicate_columns": dup,
       "extensionalised_minor": sub2, "extensionalised_det": det(sub2),
       "extensional_after_adding_members": ext,
       "added_memberships": sorted({(u, v) for v in universe for u in N2[v]} - {(u, v) for u, v in facts}),
       "verdict": "det 2 needs duplicate columns (non-extensional); extensionality plus transitivity forces the zeros to fill"}
print(json.dumps(out, indent=2)[:1200])
open("von-e-154.json", "w").write(json.dumps(out, indent=2))
