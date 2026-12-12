#!/usr/bin/env python3
"""VON-E-073 -- the component decomposition of (, third and last attempt on this formulation).

VON-C-000192: the profile classes are NOT connected under same-level shifts, and all-singleton classes have no edges at all yet still satisfy the
interval property. So the property must be a statement about how values distribute across components:

  (a) does each component realise a CONTIGUOUS set of counts?
  (b) does the union of the components' value sets cover every integer from min to max (no gaps ACROSS components)?

Measured on all 65,536 sets below rank 5.
"""
import json
from itertools import combinations
from collections import Counter, defaultdict

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s
_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _c[x] = r; return r
POP = all_sets_below_rank(5)
def closure(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
def profile(x): return tuple(sorted(Counter(rank(v) for v in closure(x)).values()))
def cross_count(x):
    V = sorted(closure(x), key=rank); c = 0
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            if rank(V[i]) == rank(V[j]): continue
            if not (V[i] in V[j]) and not (V[j] in V[i]): c += 1
    return c
def moves(x):
    out = set()
    for a in x:
        for e in a:
            for b in x:
                if b == a or rank(b) != rank(a): continue
                out.add((x - {a, b}) | {frozenset(a - {e}), frozenset(b | {e})})
    return out

groups = defaultdict(set)
for x in POP: groups[profile(x)].add(x)

res = {"profiles": 0, "tested": 0, "each_component_contiguous": 0, "union_tiles_interval": 0,
       "property_holds": 0, "failures": [], "skipped": []}
for prof, cls in groups.items():
    res["profiles"] += 1
    cc = {x: cross_count(x) for x in cls}
    vals = sorted(set(cc.values()))
    if vals == list(range(vals[0], vals[-1] + 1)): res["property_holds"] += 1
    if len(cls) > 1200:
        res["skipped"].append([list(prof), len(cls)]); continue
    res["tested"] += 1
    parent = {x: x for x in cls}
    def find(a):
        while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for x in cls:
        for y in moves(x):
            if y in cls:
                ra, rb = find(x), find(y)
                if ra != rb: parent[ra] = rb
    comp = defaultdict(set)
    for x in cls: comp[find(x)].add(cc[x])
    all_contig = all(sorted(s) == list(range(min(s), max(s) + 1)) for s in comp.values())
    union = set().union(*comp.values())
    tiles = sorted(union) == list(range(min(union), max(union) + 1))
    if all_contig: res["each_component_contiguous"] += 1
    if tiles: res["union_tiles_interval"] += 1
    if not (all_contig and tiles) and len(res["failures"]) < 4:
        res["failures"].append({"profile": list(prof), "components": len(comp), "size": len(cls),
                                "all_contig": all_contig, "tiles": tiles,
                                "comp_value_sets": sorted([sorted(s) for s in comp.values()])[:6]})
print(json.dumps(res, indent=2))
