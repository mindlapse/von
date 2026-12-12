#!/usr/bin/env python3
"""VON-E-090 -- does the step bound split into a provable half?

VON-C-000214: every toggle changes c by at most 1 (Delta in {0,1}). Why is Delta almost always 0? Hypothesis: a toggle of a into b is
RANK-PRESERVING when rank(a) < rank(b) -- then no rank changes at all, the only cross-level pair affected is {a,b}, and c must drop by exactly 1.
Toggles with rank(a) >= rank(b) raise rank(b) and its ancestors, hence can move c by 0 or 1.

If that is right, the mechanism splits: one half is a clean statement about a local edit, the other is the hard global one.
"""
import json
from itertools import combinations
from collections import Counter, defaultdict

children = {}
id_of = {}
def intern(k):
    if k not in id_of:
        id_of[k] = len(children); children[id_of[k]] = k
    return id_of[k]
def cid(x):
    return intern(frozenset(cid(y) for y in x))
def nodes(i):
    seen, st = set(), [i]
    while st:
        a = st.pop()
        if a in seen: continue
        seen.add(a); st.extend(children[a])
    return seen
def replace(node, target, newnode):
    if node == target: return newnode
    return intern(frozenset(replace(c, target, newnode) for c in children[node]))
_r = {}
def lvl(i):
    if i in _r: return _r[i]
    r = 0 if not children[i] else 1 + max(lvl(c) for c in children[i]); _r[i] = r; return r

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

ids = list(dict.fromkeys(cid(x) for x in all_sets_below_rank(5)))
info = {}
for i in ids:
    ns = nodes(i)
    prof = tuple(Counter(lvl(v) for v in ns)[k] for k in range(max(lvl(v) for v in ns) + 1))
    cross = 0
    nl = sorted(ns, key=lvl)
    for u in range(len(nl)):
        for v in range(u + 1, len(nl)):
            a, b = nl[u], nl[v]
            if lvl(a) != lvl(b) and a not in nodes(b) and b not in nodes(a):
                cross += 1
    info[i] = {"prof": prof, "cross": cross}

groups = defaultdict(list)
for i, r in info.items(): groups[r["prof"]].append(i)

by_class = defaultdict(Counter)
for prof, members in groups.items():
    if len(members) > 1500: continue
    idx = set(members)
    for i in members:
        for b in nodes(i):
            base = children[b]
            for a in nodes(i):
                if a == b or a in base: continue
                nb = intern(base | {a})
                new_root = replace(i, b, nb)
                if new_root == i or new_root not in idx: continue
                d = info[new_root]["cross"] - info[i]["cross"]
                already = a in nodes(b)
                cls = ("already_member" if already else "new_member") if lvl(a) < lvl(b) else "rank_raising"
                by_class[cls][d] += 1

print(json.dumps({
    "delta_by_toggle_class": {k: {str(d): c for d, c in sorted(v.items())} for k, v in by_class.items()},
    "new_member_always_minus_one": set(by_class["new_member"]) == {-1},
    "already_member_always_zero": set(by_class["already_member"]) == {0},
}, indent=2))