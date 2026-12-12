#!/usr/bin/env python3
"""VON-E-093 -- is the toggle graph on a fixed rank profile connected? (VON-C-000233, task mechanism half)

VON-C-000233 claimed a canonical form for transitive extensional structures was needed. It is not: a hereditarily
finite set IS determined by its members, and vertices are themselves sets, so the membership relations of two sets
are directly comparable as sets of ordered pairs -- no relabelling, no isomorphism test.

Definition used here (the only non-degenerate one of the three candidates):
    R(x) = {(u,v) : u in v, both in tc(x)}          the membership relation, as a set of pairs of sets
    x ~ y  iff  len(R(x) ^ R(y)) == 1               exactly one membership toggled
Vertices with the same rank profile and the same |tc| are grouped; edges are single toggles.

Question: within a group, is the graph connected -- and does #crossNon take every even value in [min,max] on each
component?  A component whose values have a gap or wrong parity refutes the per-component interval claim.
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
    seen, stack = {x}, [x]
    while stack:
        a = stack.pop()
        for y in a:
            if y not in seen:
                seen.add(y); stack.append(y)
    return seen

_rc = {}
def rank(x):
    if x in _rc: return _rc[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _rc[x] = r
    return r

def relation(A):
    return frozenset((u, v) for v in A for u in v)

def profile(A):
    return tuple(sorted((r, sum(1 for v in A if rank(v) == r)) for r in {rank(v) for v in A}))

def cross_non(A):
    c = 0
    for u in A:
        for v in A:
            if u is v or u == v: continue
            ru, rv = rank(u), rank(v)
            if ru < rv:
                if not (u in v): c += 1
            elif rv < ru:
                if not (v in u): c += 1
    return c

sets = all_sets_below_rank(5)
groups = defaultdict(list)
for x in sets:
    A = tc(x)
    groups[(profile(A), len(A))].append((x, A, relation(A), cross_non(A)))

report = {"groups": 0, "connected": 0, "disconnected": 0, "value_set_interval_ok": 0, "value_set_interval_bad": 0,
          "per_component_interval_ok": 0, "per_component_interval_bad": 0, "witnesses": []}

for key, items in sorted(groups.items()):
    if len(items) < 2: continue
    report["groups"] += 1
    byrel = {it[2]: i for i, it in enumerate(items)}
    adj = defaultdict(set)
    for i, (_, A, R, _) in enumerate(items):
        for v in A:
            for u in v:
                R2 = R ^ {(u, v)}
                j = byrel.get(R2)
                if j is not None and j != i:
                    adj[i].add(j); adj[j].add(i)
    # components
    seen, comps = set(), []
    for i in range(len(items)):
        if i in seen: continue
        stack, comp = [i], []
        seen.add(i)
        while stack:
            k = stack.pop(); comp.append(k)
            for j in adj[k]:
                if j not in seen:
                    seen.add(j); stack.append(j)
        comps.append(comp)
    if len(comps) == 1: report["connected"] += 1
    else: report["disconnected"] += 1
    vals = sorted({items[i][3] for i in range(len(items))})
    ok = vals == list(range(vals[0], vals[-1] + 1, 2))
    report["value_set_interval_ok" if ok else "value_set_interval_bad"] += 1
    pcomp_ok = True
    for comp in comps:
        cv = sorted({items[i][3] for i in comp})
        if cv != list(range(cv[0], cv[-1] + 1, 2)):
            pcomp_ok = False
    report["per_component_interval_ok" if pcomp_ok else "per_component_interval_bad"] += 1
    if (len(comps) > 1 or not pcomp_ok) and len(report["witnesses"]) < 6:
        report["witnesses"].append({"profile": [list(p) for p in key[0]], "tc_size": key[1],
                                    "sets": len(items), "components": len(comps),
                                    "component_sizes": sorted(len(c) for c in comps)[:6],
                                    "values": vals, "values_interval": ok, "per_component_interval": pcomp_ok})

print(json.dumps(report, indent=1)[:1800])
with open("Research/Experiments/von-e-093.json", "w") as f:
    json.dump(report, f, indent=1)
