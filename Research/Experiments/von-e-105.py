#!/usr/bin/env python3
"""VON-E-105 -- exact realised (x,y) for the family (1,1,2,s,1), printed unambiguously as triples.

No grid rendering: emits the sorted list of realised (d_{0,3}, d_{2,3}) pairs and, for each x, the set of admissible y.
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

acc = defaultdict(set)
for x in all_sets_below_rank(5):
    A = list(tc(x)); lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    if len(lev) != 5: continue
    sizes = {k: len(lev[k]) for k in sorted(lev)}
    if [sizes[k] for k in sorted(sizes)][0:3] != [1, 1, 2] or sizes[4] != 1: continue
    s = sizes[3]
    d03 = sum(1 for v in lev[3] if frozenset() not in v)
    d23 = sum(1 for u in lev[2] for v in lev[3] if not (u in v) and not (v in u))
    acc[s].add((d03, d23))

out = {}
for s, pts in sorted(acc.items()):
    by_x = {x: sorted(y for (a, y) in pts if a == x) for x in range(s + 1)}
    by_x = {k: v for k, v in by_x.items() if v}
    out[str(s)] = {"n": len(pts), "by_x": by_x}
print(json.dumps(out, indent=1)[:2200])
with open("Research/Experiments/von-e-105.json", "w") as f: json.dump(out, f, indent=1)
