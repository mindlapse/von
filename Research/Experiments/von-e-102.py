#!/usr/bin/env python3
"""VON-E-102 -- does (d_{a,c}, d_{b,c}) fill a hexagon, for ALL profiles sharing an upper level?

VON-C-000245 found the shape for one pair: realised = {(x,y) : smin <= x+y <= smax, |x-y| <= w}.
This tests the SHAPE (not predicted constants) for every pair of level pairs (a,c),(b,c), a<b<c, over all sets
of rank < 5. A pair matches when its realised set equals the hexagon fitted from its own sum range and max difference.
Also reports whether w equals |L_c| - min(|L_a|,|L_b|) or similar, to see if the constants are predictable.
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
    coords = list(combinations(ks, 2))
    vec = tuple(sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u)) for a, b in coords)
    groups[(tuple((k, len(lev[k])) for k in ks), len(A))].append((vec, coords, {k: len(lev[k]) for k in ks}))

tested = matched = 0
w_vs = []
bad = []
for key, items in sorted(groups.items()):
    if len(items) < 2: continue
    coords = items[0][1]; sizes = items[0][2]
    V = [it[0] for it in items]
    n = len(coords)
    for i, j in combinations(range(n), 2):
        (a1, c1), (a2, c2) = coords[i], coords[j]
        common = ({x for x in (a1, c1)} & {x for x in (a2, c2)})
        upper = [x for x in common if x > a1 and x > a2]
        if not upper: continue          # only pairs sharing an upper level
        tested += 1
        pts = {(v[i], v[j]) for v in V}
        smin = min(x + y for x, y in pts); smax = max(x + y for x, y in pts)
        w = max(abs(x - y) for x, y in pts)
        mx = max(p[0] for p in pts); my = max(p[1] for p in pts)
        hexa = {(x, y) for x in range(mx + 1) for y in range(my + 1)
                if smin <= x + y <= smax and abs(x - y) <= w}
        if hexa == pts:
            matched += 1
            w_vs.append({"sizes": [sizes[a1], sizes[upper[0]], sizes[a2]], "w": w})
        elif len(bad) < 4:
            bad.append({"coords": [list(coords[i]), list(coords[j])], "sizes": [sizes[a1], sizes[upper[0]], sizes[a2]],
                        "realised": len(pts), "hexagon": len(hexa), "only_real": sorted(pts - hexa)[:4]})
out = {"pairs_with_shared_upper": tested, "hexagon_exact": matched, "not_hexagon": tested - matched,
       "w_examples": w_vs[:12], "bad": bad}
print(json.dumps(out, indent=1)[:1500])
with open("Research/Experiments/von-e-102.json", "w") as f: json.dump(out, f, indent=1)