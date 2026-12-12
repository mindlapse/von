#!/usr/bin/env python3
"""VON-E-097 -- what is the ARITY of the coupling between level pairs?

For a fixed profile with coordinates (level pairs) k, and realised vector set V:
V is k-wise independent up to level t when every t-coordinate projection of V equals the product of those coordinates'
marginals. Full independence = independent at t = #coords. This locates where the constraint lives: if all 2-projections
are full boxes but the joint is not, the coupling is at least 3-way (a genuine global relation, not a pairwise one).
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
    groups[(tuple((k, len(lev[k])) for k in ks), len(A))].append(
        tuple(sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u))
              for a, b in combinations(ks, 2)))

rep = {"groups": 0, "max_tested": 0, "t_records": [], "witnesses": []}
for key, V in sorted(groups.items()):
    V = set(V)
    if len(V) < 2: continue
    rep["groups"] += 1
    n = len(next(iter(V)))
    best = 0
    for t in range(1, n + 1):
        ok = True
        for S in combinations(range(n), t):
            proj = {tuple(v[i] for i in S) for v in V}
            marg = [sorted({v[i] for v in V}) for i in S]
            box = 1
            for m in marg: box *= len(m)
            if len(proj) != box: ok = False; break
        if ok: best = t
        else: break
    rep["max_tested"] = max(rep["max_tested"], n)
    rep["t_records"].append({"profile": [list(p) for p in key[0]], "coords": n, "vectors": len(V), "independent_up_to": best})
print(json.dumps({"groups": rep["groups"], "max_coords": rep["max_tested"]}, indent=1))
print(json.dumps(rep["t_records"], indent=1)[:1200])
with open("Research/Experiments/von-e-097.json", "w") as f: json.dump(rep, f, indent=1)
