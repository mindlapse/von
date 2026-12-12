#!/usr/bin/env python3
"""VON-E-074 -- what separates the same-level-shift components?

VON-C-000193 reduced to: component intervals tile [min,max]. So the question is what distinguishes components.

The shift moves `e` from `a` to `b` with `rank a = rank b`. It therefore preserves, for every element `e`, the MULTISET of ranks of the vertices
containing `e` -- because the containers' ranks are unchanged. Candidate invariant:

  I(x) = multiset over e of (multiset of ranks of vertices v with e in v).

Tested: is I constant on each component, and do distinct components have distinct I? If both, the components are exactly the fibres of I and
's content becomes a statement about how I moves the count.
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
def inv(x):
    V = list(closure(x))
    out = []
    for e in V:
        out.append(tuple(sorted(rank(v) for v in V if e in v)))
    return tuple(sorted(out, key=repr))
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

res = {"tested": 0, "inv_constant_on_components": 0, "inv_separates_components": 0,
       "components_equal_inv_fibres": 0, "details": [], "skipped": []}
for prof, cls in groups.items():
    if len(cls) > 900:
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
    for x in cls: comp[find(x)].add(inv(x))
    const_on_comp = all(len(s) == 1 for s in comp.values())
    comp_invs = [next(iter(s)) for s in comp.values()]
    separates = len(set(comp_invs)) == len(comp_invs)
    comps_per_inv = Counter(comp_invs)
    equal_fibres = all(v == 1 for v in comps_per_inv.values()) and len(comps_per_inv) == len(comp)
    if const_on_comp: res["inv_constant_on_components"] += 1
    if separates: res["inv_separates_components"] += 1
    if equal_fibres: res["components_equal_inv_fibres"] += 1
    if len(res["details"]) < 5:
        res["details"].append({"profile": list(prof), "size": len(cls), "components": len(comp),
                               "distinct_inv": len(set(comp_invs)), "const": const_on_comp, "sep": separates})
print(json.dumps(res, indent=2))
