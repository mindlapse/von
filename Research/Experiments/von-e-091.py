#!/usr/bin/env python3
"""VON-E-091 -- does connectivity survive if we keep only the INFORMATIVE toggles?

VON-C-000215: within a profile class, toggles are either informative (a not in tc b, Delta c = -1) or inert (a in tc b, Delta c = 0). If the class is
connected using informative edges alone, then a minimum-c and a maximum-c set are joined by a MONOTONE path, and the interval property follows from a
strictly stronger statement than 5.1a: reachability by count-decreasing toggles.
"""
import json
from itertools import combinations
from collections import defaultdict, Counter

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
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

ids = list(dict.fromkeys(cid(x) for x in all_sets_below_rank(5)))
info = {}
for i in ids:
    ns = nodes(i)
    prof = tuple(Counter(lvl(v) for v in ns)[k] for k in range(max(lvl(v) for v in ns) + 1))
    nl = sorted(ns, key=lvl); cross = 0
    for u in range(len(nl)):
        for v in range(u + 1, len(nl)):
            a, b = nl[u], nl[v]
            if lvl(a) != lvl(b) and a not in nodes(b) and b not in nodes(a): cross += 1
    info[i] = {"prof": prof, "cross": cross}
groups = defaultdict(list)
for i, r in info.items(): groups[r["prof"]].append(i)

res = []
for prof, members in sorted(groups.items()):
    if len(members) > 1500: continue
    idx = set(members)
    parent = {i: i for i in members}
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    informative = 0
    for i in members:
        for b in nodes(i):
            base = children[b]
            for a in nodes(i):
                if a == b or a in base or lvl(a) >= lvl(b): continue
                if a in nodes(b): continue          # inert: keep only informative
                nb = intern(base | {a})
                nr = replace(i, b, nb)
                if nr == i or nr not in idx: continue
                informative += 1
                ra, rb = find(i), find(nr)
                if ra != rb: parent[ra] = rb
    comp = len({find(i) for i in members})
    res.append({"profile": list(prof), "size": len(members), "informative_edges": informative,
                "components_informative_only": comp, "connected": comp == 1})
print(json.dumps({
    "profiles_tested": len(res),
    "all_connected_using_informative_only": all(r["connected"] for r in res),
    "disconnected": [r["profile"] for r in res if not r["connected"]],
    "small_disconnected_detail": [r for r in res if not r["connected"]][:3],
    "detail": res,
}, indent=2))
