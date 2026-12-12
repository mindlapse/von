#!/usr/bin/env python3
"""VON-E-109 -- per-coordinate step bound along ancestor-rebuild edges (VON-C-000263's step (2)).

Reuses VON-E-089's move (add a as a child of b, rebuild ancestors, intern). For each edge inside a fixed
profile, records (a) how many coordinates of the pairwise vector change, and (b) the max |delta| of any coordinate.
Step (2) of the reduction needs: every coordinate moves by at most 1.
"""
import json
from itertools import combinations
from collections import defaultdict, Counter

children = {}
id_of = {}
def intern(k):
    if k not in id_of:
        id_of[k] = len(children); children[id_of[k]] = k
    return id_of[k]
def cid(x):
    return intern(frozenset(cid(y) for y in x))
def nodes(i):
    seen, st = set(), [i]
    while st:
        a = st.pop()
        if a in seen: continue
        seen.add(a); st.extend(children[a])
    return seen
def replace(node, target, newnode):
    if node == target: return newnode
    return intern(frozenset(replace(c, target, newnode) for c in children[node]))
_rank = {}
def lvl(i):
    if i in _rank: return _rank[i]
    r = 0 if not children[i] else 1 + max(lvl(c) for c in children[i]); _rank[i] = r; return r
def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        prev = list(s)
        s = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return s

info = {}
for x in all_sets_below_rank(4):
    i = cid(x)
    ns = nodes(i)
    lev = defaultdict(list)
    for v in ns: lev[lvl(v)].append(v)
    ks = sorted(lev)
    coords = list(combinations(ks, 2))
    vec = tuple(sum(1 for u in lev[a] for v in lev[b] if u not in children[v] and v not in children[u]) for a, b in coords)
    info[i] = {"prof": tuple((k, len(lev[k])) for k in ks), "vec": vec}

groups = defaultdict(list)
for i, r in info.items(): groups[r["prof"]].append(i)

nch = Counter(); maxd = Counter(); edges = 0; tested = 0
for prof, members in sorted(groups.items()):
    idx = set(members)
    if len(members) > 1500 or len(members) < 3: 
        tested += 1
        continue
    tested += 1
    for i in members:
        for b in nodes(i):
            base = children[b]
            for a in nodes(i):
                if a == b or a in base: continue
                nb = intern(base | {a})
                nr = replace(i, b, nb)
                if nr != i and nr in idx:
                    v1, v2 = info[i]["vec"], info[nr]["vec"]
                    if len(v1) != len(v2): continue
                    edges += 1
                    diffs = [abs(x - y) for x, y in zip(v1, v2)]
                    nch[sum(1 for d in diffs if d != 0)] += 1
                    maxd[max(diffs) if diffs else 0] += 1
out = {"profiles_tested": tested, "edges": edges,
       "coords_changed_per_edge": dict(sorted(nch.items())),
       "max_delta_per_edge": dict(sorted(maxd.items()))}
print(json.dumps(out, indent=1)[:800])
with open("Research/Experiments/von-e-109.json", "w") as f: json.dump(out, f, indent=1)
