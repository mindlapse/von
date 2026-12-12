#!/usr/bin/env python3
"""VON-E-096 -- is the realised set of pairwise vectors closed under complementation?

For a profile with levels a<b of sizes c_a,c_b, the number of unordered cross pairs is n_{a,b}=c_a*c_b, and
    d_{a,b} = #incomparable,   n_{a,b} - d_{a,b} = #comparable.
Complementing the vector coordinatewise (d -> n-d) is the value-level shadow of order reversal. If the realised
vector set V is closed under it, the low and high deficits must coincide -- the duality of VON-C-000236 -- and the
hypothesis is confirmed at the level where it is checkable without building any bijection on sets.
"""
import json
from itertools import combinations
from collections import defaultdict

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        prev = list(s)
        s = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return s
def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
_rc = {}
def rank(x):
    if x in _rc: return _rc[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _rc[x] = r; return r

groups = defaultdict(list)
for x in all_sets_below_rank(5):
    A = list(tc(x)); lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    ks = sorted(lev)
    d = {}
    for a, b in combinations(ks, 2):
        d[(a, b)] = sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u))
    n = {(a, b): len(lev[a]) * len(lev[b]) for a, b in combinations(ks, 2)}
    groups[(tuple((k, len(lev[k])) for k in ks), len(A))].append((d, n))

rep = {"groups": 0, "closed": 0, "not_closed": 0, "witnesses": []}
for key, rows in sorted(groups.items()):
    if len(rows) < 2: continue
    rep["groups"] += 1
    keys = sorted(rows[0][0])
    V = {tuple(r[0][k] for k in keys) for r in rows}
    n = rows[0][1]
    comp = {tuple(n[k] - v[i] for i, k in enumerate(keys)) for v in V}
    if comp == V: rep["closed"] += 1
    else:
        rep["not_closed"] += 1
        if len(rep["witnesses"]) < 5:
            rep["witnesses"].append({"profile": [list(p) for p in key[0]], "vectors": len(V),
                                     "complemented": len(comp), "shared": len(comp & V),
                                     "missing": sorted(comp - V)[:3], "extra": sorted(V - comp)[:3]})
print(json.dumps(rep, indent=1)[:1400])
with open("Research/Experiments/von-e-096.json", "w") as f: json.dump(rep, f, indent=1)
