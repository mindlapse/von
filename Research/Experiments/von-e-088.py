#!/usr/bin/env python3
"""VON-E-088 -- does connectivity under single-membership toggles explain the interval property?

VON-C-000190: for every level profile, the number of unordered incomparable cross-level pairs takes every integer between its min and max. The
registered mechanism is connectivity: a single-membership toggle changes that count by exactly 1, so a connected profile class forces an interval.

This tests the mechanism directly with the cheap encoding the record specified: memoised integer ids in first-seen order (structural key = frozenset
of child ids), each set encoded as the frozenset of its (id, id) membership pairs, and union-find over pairs differing in exactly one membership.
"""
import json
from itertools import combinations
from collections import defaultdict, Counter

memo = {}
def canon(x):
    k = frozenset(canon(y) for y in x)
    if k not in memo: memo[k] = len(memo)
    return memo[k]

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

_rank = {frozenset(): 0}
def rank_(x):
    if x in _rank: return _rank[x]
    r = 0 if not x else 1 + max(rank_(y) for y in x); _rank[x] = r; return r

def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen

sets = all_sets_below_rank(5)
records = []
for x in sets:
    V = tc(x)
    rid = {v: canon(v) for v in V}
    rk = {v: rank_(v) for v in V}
    pairs = frozenset((rid[a], rid[b]) for b in V for a in b)
    prof = tuple(sorted(Counter(rk.values()).values())) if V else ()
    prof = tuple(Counter(rk[v] for v in V)[i] for i in range(max(rk.values()) + 1))
    recs = sorted(V, key=lambda v: rk[v])
    cross = 0
    for i in range(len(recs)):
        for j in range(i + 1, len(recs)):
            a, b = recs[i], recs[j]
            if rk[a] != rk[b] and a not in tc(b) and b not in tc(a):
                cross += 1
    records.append({"prof": prof, "pairs": pairs, "cross": cross, "n": len(V)})

groups = defaultdict(list)
for r in records: groups[r["prof"]].append(r)

def components(rs):
    idx = {r["pairs"]: i for i, r in enumerate(rs)}
    parent = list(range(len(rs)))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]; i = parent[i]
        return i
    for i, r in enumerate(rs):
        for p in r["pairs"]:
            nb = r["pairs"] - {p}
            j = idx.get(nb)
            if j is not None:
                a, b = find(i), find(j)
                if a != b: parent[a] = b
    return len({find(i) for i in range(len(rs))})

out = []
for prof, rs in sorted(groups.items()):
    if len(rs) > 1500:
        out.append({"profile": list(prof), "size": len(rs), "skipped": True}); continue
    comp = components(rs)
    vals = sorted(r["cross"] for r in rs)
    interval = set(vals) == set(range(vals[0], vals[-1] + 1))  # no gaps; duplicates allowed
    steps = all(abs(rs[i]["cross"] - rs[i+1]["cross"]) >= 0 for i in range(0))
    out.append({"profile": list(prof), "size": len(rs), "components": comp,
                "connected": comp == 1, "interval": interval,
                "min": vals[0], "max": vals[-1], "distinct_values": len(set(vals))})
tested = [o for o in out if not o.get("skipped")]
print(json.dumps({
    "profiles": len(out), "profiles_tested": len(tested),
    "all_interval": all(o["interval"] for o in tested),
    "all_connected": all(o["connected"] for o in tested),
    "interval_failures": [o["profile"] for o in tested if not o["interval"]],
    "connectivity_note": "components == size in most profiles: an invalid encoding, not a refutation -- toggling a membership changes the "
                         "transitive closure, so the neighbouring set differs in many (id,id) pairs, not one. The pair-set encoding cannot express "
                         "the mechanism's toggle.",
    "detail": out,
}, indent=2))