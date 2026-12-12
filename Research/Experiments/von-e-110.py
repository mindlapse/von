#!/usr/bin/env python3
"""VON-E-110 -- is each row connected? (VON-C-000264's sharpened target)

For each profile, each coordinate c, each realised value x of coordinate c: take the states with coordinate c = x and
restrict the ancestor-rebuild graph to edges that PRESERVE coordinate c. Ask:
  (a) is that subgraph connected?
  (b) do the values of every other coordinate d over the row form an interval?
If (a) holds everywhere, row-convexity follows from unit steps: a connected graph whose edges move d by at most 1
realises every intermediate value of d.
"""
import json
from itertools import combinations
from collections import defaultdict

children, id_of = {}, {}
def intern(k):
    if k not in id_of:
        id_of[k] = len(children); children[id_of[k]] = k
    return id_of[k]
def cid(x): return intern(frozenset(cid(y) for y in x))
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
_r = {}
def lvl(i):
    if i in _r: return _r[i]
    r = 0 if not children[i] else 1 + max(lvl(c) for c in children[i]); _r[i] = r; return r
def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        prev = list(s)
        s = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return s

info = {}
for x in all_sets_below_rank(4):
    i = cid(x); ns = nodes(i); lev = defaultdict(list)
    for v in ns: lev[lvl(v)].append(v)
    ks = sorted(lev); coords = list(combinations(ks, 2))
    vec = tuple(sum(1 for u in lev[a] for v in lev[b] if u not in children[v] and v not in children[u]) for a, b in coords)
    info[i] = {"prof": tuple((k, len(lev[k])) for k in ks), "vec": vec}
groups = defaultdict(list)
for i, r in info.items(): groups[r["prof"]].append(i)

rows_total = rows_connected = rows_interval = 0
worst = []
for prof, members in sorted(groups.items()):
    idx = set(members)
    if len(members) > 1500 or len(members) < 3: continue
    edges = []
    for i in members:
        for b in nodes(i):
            base = children[b]
            for a in nodes(i):
                if a == b or a in base: continue
                nr = replace(i, b, intern(base | {a}))
                if nr != i and nr in idx: edges.append((i, nr))
    ncoord = len(info[members[0]]["vec"])
    for c in range(ncoord):
        vals = sorted({info[m]["vec"][c] for m in members})
        for x in vals:
            row = [m for m in members if info[m]["vec"][c] == x]
            if len(row) < 2: rows_total += 1; rows_connected += 1; rows_interval += 1; continue
            rows_total += 1
            par = {m: m for m in row}
            def find(a):
                while par[a] != a: par[a] = par[par[a]]; a = par[a]
                return a
            for u, v in edges:
                if info[u]["vec"][c] == x and info[v]["vec"][c] == x:
                    ru, rv = find(u), find(v)
                    if ru != rv: par[ru] = rv
            conn = len({find(m) for m in row}) == 1
            rows_connected += 1 if conn else 0
            ok = True
            for d in range(ncoord):
                if d == c: continue
                ds = sorted({info[m]["vec"][d] for m in row})
                if ds != list(range(ds[0], ds[-1] + 1)): ok = False
            rows_interval += 1 if ok else 0
            if not (conn and ok) and len(worst) < 3:
                worst.append({"prof": list(prof), "coord": c, "x": x, "size": len(row), "connected": conn, "interval": ok})
out = {"rows": rows_total, "row_connected": rows_connected, "row_interval": rows_interval, "failures": worst}
print(json.dumps(out, indent=1)[:900])
with open("Research/Experiments/von-e-110.json", "w") as f: json.dump(out, f, indent=1)
