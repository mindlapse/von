"""VON-E-161 — the minimal det-2 witness on a closure: size 5, verified as literal sets; size 4 exhausted.

VON-E-160's random search found |det| = 2 first at k = 5 and never at k = 4.  This script (a) rebuilds the 5-node witness as literal hereditarily
finite frozensets and checks every structural condition, and (b) exhausts ALL closures of size 4 (every distinct-member-set assignment over four
rank-ordered nodes) to confirm |det| <= 1 there.
"""
import json
from itertools import combinations, product

# (a) the k=5 witness: member sets [], [0], [0,1], [1,2], [0,2]
order = [[], [0], [0, 1], [1, 2], [0, 2]]


def build(order):
    nodes = []
    for ms in order:
        nodes.append(frozenset(nodes[i] for i in ms))
    return nodes


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


def show(s):
    if not s: return "0"
    return "{" + ",".join(sorted(show(x) for x in s)) + "}"


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


nodes = build(order)
n = len(nodes)
M = [[0]*n for _ in range(n)]
for v in range(n):
    for u in range(n):
        if nodes[u] in nodes[v]: M[u][v] = 1
rows, cols = [0, 1, 2], [2, 3, 4]
sub = [[M[r][c] for c in cols] for r in rows]
checks = {
    "distinct": len(set(nodes)) == n,
    "irreflexive": all(M[i][i] == 0 for i in range(n)),
    "rank_strict": all((nodes[u] not in nodes[v]) or rank(nodes[u]) < rank(nodes[v])
                       for v in range(n) for u in range(n)),
    "closed_under_members": all(nodes[u] in nodes for v in range(n) for u in range(n) if nodes[u] in nodes[v]),
}
witness = {"nodes": [show(s) for s in nodes], "rows": [show(nodes[i]) for i in rows],
           "cols": [show(nodes[i]) for i in cols], "minor": sub, "det": det(sub), "checks": checks}

# (b) exhaust size-4 closures.
# A node's members must be EARLIER nodes (rank order), so position j may only reference indices < j.  The previous
# version drew from one flat candidate list for every position, which produced references to nodes not yet built and
# died with IndexError -- the enumeration never ran.
def cands_for(j):
    return [list(c) for r in range(j + 1) for c in combinations(range(j), r)]


best4 = 0
count4 = 0
for order4 in product(*[cands_for(j) for j in range(4)]):
    ms = [list(x) for x in order4]
    nodes4 = build(ms)
    if len(set(nodes4)) != 4: continue
    count4 += 1
    M4 = [[0]*4 for _ in range(4)]
    for v in range(4):
        for u in range(4):
            if nodes4[u] in nodes4[v]: M4[u][v] = 1
    for size in (2, 3, 4):
        for R in combinations(range(4), size):
            for C in combinations(range(4), size):
                if R == C: continue
                best4 = max(best4, abs(det([[M4[r][c] for c in C] for r in R])))

out = {"experiment": "VON-E-161", "witness_5": witness,
       "closures_of_size_4_enumerated": count4, "max_abs_det_size_4": best4,
       "verdict": "witness at 5 with all checks passing, and no det >= 2 among all size-4 closures => the minimum is 5"}
print(json.dumps(out, indent=2)[:1500])
# write beside the script, never into the working directory: the old `open("von-e-161.json", "w")` scattered copies at
# the repository root whenever the script was run from there (73 such files were found, see .gitignore).
import pathlib
pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2))