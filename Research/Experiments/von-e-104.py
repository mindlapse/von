#!/usr/bin/env python3
"""VON-E-104 -- the exact grid for the (1,1,2,s,1) family: which (d_{0,3}, d_{2,3}) pairs occur for s = 3,4,5?

VON-C-000247 described the exclusions as a "staircase". Printing the full grid decides whether that description is
right: a staircase has no rows, a y-indexed exclusion has whole rows missing.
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
    prof = tuple((k, len(lev[k])) for k in sorted(lev))
    if len(prof) != 5: continue
    sizes = [p[1] for p in prof]
    if sizes[0] != 1 or sizes[1] != 1 or sizes[2] != 2 or sizes[4] != 1: continue
    s = sizes[3]
    d03 = sum(1 for v in lev[3] if frozenset() not in v)
    d23 = sum(1 for u in lev[2] for v in lev[3] if not (u in v) and not (v in u))
    acc[s].add((d03, d23))

out = {}
for s, pts in sorted(acc.items()):
    mx = s
    grid = []
    for a in range(mx + 1, -1, -1):   # rows = d03 descending
        grid.append("".join("#" if (a, b) in pts else "." for b in range(s + 1)))
    out[s] = {"n_pairs": len(pts), "rows_x_desc": grid,
              "missing": sorted({(a, b) for a in range(s + 1) for b in range(s + 1)} - pts)}
print(json.dumps(out, indent=1)[:1500])
with open("Research/Experiments/von-e-104.json", "w") as f: json.dump(out, f, indent=1)
