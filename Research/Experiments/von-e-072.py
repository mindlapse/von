#!/usr/bin/env python3
"""VON-E-072 -- does the profile-preserving "shift an element between same-level vertices" connect profile classes?

VON-C-000191 refuted single-membership toggles (they change the profile, so every profile class is discrete under them). The natural
profile-preserving move is: take e in a, a member b of x with rank b = rank a, and replace a by a\{e}, b by b∪{e}. Both ranks are meant to be
unchanged, so the level profile should be preserved by construction -- but a\{e} can drop a rank, so the move must be filtered.

Measured on all 65,536 sets below rank 5: for each profile class, (a) is it connected under this move, (b) by how much does the unordered
cross count change along an edge?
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
SETS = set(POP)
def profile(x): return tuple(sorted(Counter(rank(v) for v in closure(x)).values()))
def closure(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
def cross_count(x):
    V = sorted(closure(x), key=rank); c = 0
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            if rank(V[i]) == rank(V[j]): continue
            if not (V[i] in V[j]) and not (V[j] in V[i]): c += 1
    return c

groups = defaultdict(set)
for x in POP: groups[profile(x)].add(x)

def moves(x):
    out = set()
    for a in x:
        for e in a:
            for b in x:
                if b == a or rank(b) != rank(a): continue
                y = (x - {a, b}) | {frozenset(a - {e}), frozenset(b | {e})}
                out.add(y)
    return out

res = {"profiles": len(groups), "tested": 0, "connected": 0, "disconnected": [],
       "edge_delta": {}, "edges": 0, "interval": 0, "skipped": []}
for prof, cls in groups.items():
    counts = sorted({cross_count(x) for x in cls})
    if counts == list(range(counts[0], counts[-1] + 1)): res["interval"] += 1
    if len(cls) > 1200:
        res["skipped"].append([list(prof), len(cls)]); continue
    res["tested"] += 1
    parent = {x: x for x in cls}
    def find(a):
        while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
        return a
    cc = {x: cross_count(x) for x in cls}
    for x in cls:
        for y in moves(x):
            if y in cls:
                res["edges"] += 1
                d = abs(cc[y] - cc[x])
                res["edge_delta"][str(d)] = res["edge_delta"].get(str(d), 0) + 1
                ra, rb = find(x), find(y)
                if ra != rb: parent[ra] = rb
    roots = {find(x) for x in cls}
    if len(roots) == 1: res["connected"] += 1
    elif len(res["disconnected"]) < 5:
        res["disconnected"].append({"profile": list(prof), "components": len(roots), "size": len(cls),
                                    "values": len(set(cc.values()))})
print(json.dumps(res, indent=2))
