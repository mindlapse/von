#!/usr/bin/env python3
"""VON-E-099 -- is every cell with BOTH coordinates non-extreme realisable? (VON-C-000243)

VON-E-098 refuted "missing cells are extreme in both coordinates" (13/21 fail). The witnesses all show missing cells
with at least ONE extreme coordinate. This tests the sharper claim: the 2-projection contains the whole INTERIOR box
(cells where neither coordinate is at its min or max). If true for all pairs, the pair-level coupling is a boundary
phenomenon in the weaker sense: only cells touching an extreme can be absent.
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

pairs = with_missing = interior_full = interior_hole = 0
w = []
for key, rows in sorted(groups.items()):
    V = set(rows)
    if len(V) < 2: continue
    n = len(next(iter(V)))
    for i, j in combinations(range(n), 2):
        mi = sorted({v[i] for v in V}); mj = sorted({v[j] for v in V})
        proj = {(v[i], v[j]) for v in V}
        pairs += 1
        miss = {(a, b) for a in mi for b in mj} - proj
        if not miss: continue
        with_missing += 1
        ii = set(mi[1:-1]); jj = set(mj[1:-1])       # non-extreme (interior) values
        interior = {(a, b) for a in ii for b in jj}
        if interior <= proj: interior_full += 1
        else:
            interior_hole += 1
            if len(w) < 4: w.append({"profile": [list(p) for p in key[0]], "coords": [i, j],
                                     "marginals": [mi, mj], "holes": sorted(interior - proj)[:6],
                                     "missing": sorted(miss)[:6]})
out = {"pairs": pairs, "with_missing": with_missing, "interior_full": interior_full,
       "interior_hole": interior_hole, "witnesses": w}
print(json.dumps(out, indent=1)[:900])
with open("Research/Experiments/von-e-099.json", "w") as f: json.dump(out, f, indent=1)
