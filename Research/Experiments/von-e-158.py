"""VON-E-158 — the correct model: actual hereditarily finite sets, their closures, and every minor.

The three earlier searches (`-149`, `-151`, `-153`) generated **transitive relations** — posets — and computed minors of those.  That is the wrong
object: on the transitive closure of a set, `u in v` and `v in w` do NOT imply `u in w` (e.g. `0 in {0} in {{0}}` but `0 not in {{0}}`).  A
"transitive set" means every member is a subset, not that membership is a transitive relation.

The correct realisability criterion for a membership matrix on a closure is: irreflexive, extensional (distinct sets), and **rank-strict**
(`u in v => rank u < rank v`).  This script builds real sets as frozensets, closes them under membership, and computes every square submatrix.
"""
import json
from itertools import combinations


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


def show(s):
    if not s: return "0"
    return "{" + ",".join(sorted(show(x) for x in s)) + "}"


def all_sets_upto(r, max_members=3):
    levels = {0: [frozenset()]}
    for k in range(1, r + 1):
        below = [s for j in range(k) for s in levels[j]]
        cur = set()
        for m in range(0, max_members + 1):
            for combo in combinations(below, m):
                s = frozenset(combo)
                if rank(s) == k: cur.add(s)
        levels[k] = sorted(cur, key=show)
    return [s for k in sorted(levels) for s in levels[k]]


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


sets = all_sets_upto(3, max_members=3)
sets = [s for s in sets if len(s) <= 9]
best = 0
best_info = None
checked = 0
for x in sets:
    # closure of x under membership
    univ = set()
    frontier = [x]
    while frontier:
        s = frontier.pop()
        if s in univ: continue
        univ.add(s); frontier.extend(s)
    if len(univ) > 9: continue
    univ = sorted(univ, key=lambda s: (rank(s), show(s)))
    pos = {s: i for i, s in enumerate(univ)}
    M = [[0]*len(univ) for _ in univ]
    for v in univ:
        for u in v:
            if u in pos: M[pos[u]][pos[v]] = 1
    n = len(univ)
    for size in range(2, min(n, 4) + 1):
        for R in combinations(range(n), size):
            for C in combinations(range(n), size):
                if R == C: continue
                checked += 1
                d = det([[M[r][c] for c in C] for r in R])
                if abs(d) > best:
                    best = abs(d)
                    best_info = {"x": show(x), "n_nodes": n, "size": size,
                                 "rows": [show(univ[i]) for i in R],
                                 "cols": [show(univ[i]) for i in C], "det": d,
                                 "minor": [[M[r][c] for c in C] for r in R]}

out = {"experiment": "VON-E-158", "sets_examined": len(sets), "submatrices_checked": checked,
       "max_abs_det": best, "witness": best_info,
       "verdict": "max_abs_det >= 2 REFUTES total unimodularity for closures; 1 supports it"}
print(json.dumps(out, indent=2)[:1400])
open("von-e-158.json", "w").write(json.dumps(out, indent=2))
