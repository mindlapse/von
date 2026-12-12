#!/usr/bin/env python3
"""VON-E-106 -- does row-convexity + row overlap hold for EVERY profile and EVERY coordinate pair?

VON-C-000249 found it in the family (1,1,2,s,1). Here: for every profile of rank < 5 and every pair of coordinates
(i,j), check
  (a) row-convex: for each realised value of coord i, the realised coords j form a contiguous interval;
  (b) row overlap: consecutive realised i-values have j-intervals that intersect.
Row-convexity alone explains why a projection has no gaps; overlap makes the sum projection gapless too.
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

groups = defaultdict(set)
for x in all_sets_below_rank(5):
    A = list(tc(x)); lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    ks = sorted(lev)
    vec = tuple(sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u)) for a, b in combinations(ks, 2))
    groups[tuple((k, len(lev[k])) for k in ks)].add(vec)

tested = rc_ok = rc_bad = ov_ok = ov_bad = 0
bad_rc, bad_ov = [], []
for prof, V in sorted(groups.items()):
    V = sorted(V)
    if len(V) < 2: continue
    n = len(V[0])
    for i, j in combinations(range(n), 2):
        tested += 1
        rows = defaultdict(set)
        for v in V: rows[v[i]].add(v[j])
        convex = all(sorted(s) == list(range(min(s), max(s) + 1)) for s in rows.values())
        if convex: rc_ok += 1
        else:
            rc_bad += 1
            if len(bad_rc) < 4: bad_rc.append({"profile": [list(p) for p in prof], "coords": [i, j],
                                               "rows": {str(k): sorted(v) for k, v in sorted(rows.items())}})
        xs = sorted(rows)
        overlap = all(set(range(min(rows[a]), max(rows[a]) + 1)) & set(range(min(rows[b]), max(rows[b]) + 1))
                      for a, b in zip(xs, xs[1:]))
        if overlap: ov_ok += 1
        else:
            ov_bad += 1
            if len(bad_ov) < 4: bad_ov.append({"profile": [list(p) for p in prof], "coords": [i, j], "x_values": xs})
out = {"coordinate_pairs": tested, "row_convex_ok": rc_ok, "row_convex_bad": rc_bad,
       "overlap_ok": ov_ok, "overlap_bad": ov_bad, "bad_convex": bad_rc, "bad_overlap": bad_ov}
print(json.dumps(out, indent=1)[:1400])
with open("Research/Experiments/von-e-106.json", "w") as f: json.dump(out, f, indent=1)
