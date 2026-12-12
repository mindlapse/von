#!/usr/bin/env python3
"""VON-E-071 -- connectivity of each profile class under single-membership toggles ( mechanism, ).

Fix over the abandoned first attempt: structural keys are integer ids from the start (`kid`), so canonicalisation sorts integers instead of
reprs of nested tuples. That was the entire cost.

A set is encoded as a bitmask over (kid, kid) membership pairs, comparable across sets with the same profile. Within a profile class we
union-find masks differing in exactly one bit, and record the change in the unordered cross count along each edge.

If a class is connected and every edge changes the count by exactly 1, the interval property follows by discrete intermediate value.
Profiles with more than 1500 members are skipped and listed.
"""
import json
from itertools import combinations
from collections import Counter, defaultdict

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s
_id_of = {}
_kid = {}
def kid(x):
    if x in _kid: return _kid[x]
    t = tuple(sorted(kid(y) for y in x))
    if t not in _id_of: _id_of[t] = len(_id_of)
    _kid[x] = _id_of[t]; return _kid[x]
_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _c[x] = r; return r
def closure(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
def cross_count(V):
    c = 0
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            if rank(V[i]) == rank(V[j]): continue
            if not (V[i] in V[j]) and not (V[j] in V[i]): c += 1
    return c

by_profile = defaultdict(list)
for x in all_sets_below_rank(5):
    V = sorted(closure(x), key=rank)
    by_profile[tuple(sorted(Counter(rank(v) for v in V).values()))].append(x)

out = {"profiles": len(by_profile), "tested": 0, "connected": 0, "disconnected": [],
       "edges_change_by_1": 0, "edges_other": [], "skipped_too_large": [], "interval": 0}
for prof, sets in by_profile.items():
    counts = sorted({cross_count(sorted(closure(x), key=rank)) for x in sets})
    if counts == list(range(counts[0], counts[-1] + 1)): out["interval"] += 1
    if len(sets) > 1500:
        out["skipped_too_large"].append([list(prof), len(sets)]); continue
    out["tested"] += 1
    pairs = sorted({(kid(v), kid(w)) for x in sets for v in closure(x) for w in closure(x) if v in w})
    idx = {p: i for i, p in enumerate(pairs)}
    mask_of = {}
    for x in sets:
        V = list(closure(x)); m = 0
        for v in V:
            kv = kid(v)
            for w in V:
                if v in w: m |= 1 << idx[(kv, kid(w))]
        V2 = sorted(V, key=rank)
        mask_of[m] = cross_count(V2)
    parent = {m: m for m in mask_of}
    def find(a):
        while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for m in list(mask_of):
        for i in range(len(pairs)):
            mm = m ^ (1 << i)
            if mm in mask_of:
                ra, rb = find(m), find(mm)
                if ra != rb: parent[ra] = rb
                if abs(mask_of[mm] - mask_of[m]) == 1: out["edges_change_by_1"] += 1
                elif len(out["edges_other"]) < 3: out["edges_other"].append([mask_of[m], mask_of[mm]])
    roots = {find(m) for m in mask_of}
    if len(roots) == 1: out["connected"] += 1
    elif len(out["disconnected"]) < 4:
        out["disconnected"].append({"profile": list(prof), "components": len(roots),
                                    "values": len({mask_of[m] for m in mask_of})})
print(json.dumps(out, indent=2))
