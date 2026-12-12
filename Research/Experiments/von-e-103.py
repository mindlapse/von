#!/usr/bin/env python3
"""VON-E-103 -- which interior points do the 21 failing hexagons lose?

For each shared-upper-level pair whose realised set is a strict subset of its fitted hexagon, list the missing points
and classify them: is the loss always at the centre? always on a specific diagonal? always where x+y is a fixed value?
"""
import json
from itertools import combinations
from collections import defaultdict, Counter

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
    coords = list(combinations(ks, 2))
    vec = tuple(sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u)) for a, b in coords)
    groups[(tuple((k, len(lev[k])) for k in ks), len(A))].append((vec, coords, {k: len(lev[k]) for k in ks}))

rows = []
for key, items in sorted(groups.items()):
    if len(items) < 2: continue
    coords = items[0][1]; sizes = items[0][2]; V = [it[0] for it in items]
    n = len(coords)
    for i, j in combinations(range(n), 2):
        (a1, c1), (a2, c2) = coords[i], coords[j]
        common = {x for x in (a1, c1)} & {x for x in (a2, c2)}
        upper = [x for x in common if x > a1 and x > a2]
        if not upper: continue
        pts = {(v[i], v[j]) for v in V}
        smin = min(x + y for x, y in pts); smax = max(x + y for x, y in pts)
        w = max(abs(x - y) for x, y in pts)
        mx = max(p[0] for p in pts); my = max(p[1] for p in pts)
        hexa = {(x, y) for x in range(mx + 1) for y in range(my + 1)
                if smin <= x + y <= smax and abs(x - y) <= w}
        miss = hexa - pts
        if miss:
            rows.append({"coords": [list(coords[i]), list(coords[j])],
                         "sizes": [sizes[a1], sizes[upper[0]], sizes[a2]],
                         "missing": sorted(miss), "n_hex": len(hexa), "n_miss": len(miss),
                         "centres_only": all(abs(x - y) <= 1 and smin + 2 <= x + y <= smax - 2 for x, y in miss)})
out = {"failing_pairs": len(rows),
       "all_centre_like": sum(1 for r in rows if r["centres_only"]),
       "missing_sizes": dict(Counter(r["n_miss"] for r in rows)),
       "rows": rows[:10]}
print(json.dumps(out, indent=1)[:1500])
with open("Research/Experiments/von-e-103.json", "w") as f: json.dump(out, f, indent=1)
