#!/usr/bin/env python3
"""VON-E-098 -- are the missing cells of a failing 2-projection always extreme in BOTH coordinates?

If projection V_{ij} = box minus {cells with both coords extreme}, then the coupling is boundary-only at the pair level,
which is exactly the hypothesis VON-C-000242 isolated.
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

bad_pairs, missing_total, boundary_only, interior = 0, 0, 0, 0
witness = []
for key, rows in sorted(groups.items()):
    V = set(rows)
    if len(V) < 2: continue
    n = len(next(iter(V)))
    for i, j in combinations(range(n), 2):
        mi = sorted({v[i] for v in V}); mj = sorted({v[j] for v in V})
        proj = {(v[i], v[j]) for v in V}
        box = {(a, b) for a in mi for b in mj}
        miss = box - proj
        if not miss: continue
        bad_pairs += 1; missing_total += len(miss)
        ei = {mi[0], mi[-1]}; ej = {mj[0], mj[-1]}
        if all(a in ei and b in ej for a, b in miss):
            boundary_only += 1
        else:
            interior += 1
            if len(witness) < 4: witness.append({"profile": [list(p) for p in key[0]], "coords": [i, j],
                                                 "missing": sorted(miss)[:6], "marginals": [mi, mj]})
print(json.dumps({"failing_pairs": bad_pairs, "missing_cells": missing_total,
                  "boundary_only": boundary_only, "has_interior_gap": interior,
                  "witnesses": witness}, indent=1)[:1200])
with open("Research/Experiments/von-e-098.json", "w") as f: json.dump(
    {"failing_pairs": bad_pairs, "missing_cells": missing_total, "boundary_only": boundary_only,
     "has_interior_gap": interior, "witnesses": witness}, f, indent=1)
