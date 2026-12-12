#!/usr/bin/env python3
"""VON-E-094 -- WHY is #crossNon an interval? Independence across level pairs (VON-C-000234's open question).

#crossNon counts ORDERED incomparable cross-level pairs, so with d_{a,b} = #(unordered incomparable pairs between
level a and level b),  #crossNon = 2 * sum_{a<b} d_{a,b}.

Hypothesis: each d_{a,b} ranges over a full integer interval within a profile, and the totals are the Minkowski sum of
the marginals (the level pairs vary INDEPENDENTLY). If both hold, sum ranges over an integer interval, so #crossNon is
an even interval -- the property, explained, with no graph and no path.

A profile refutes independence if its total set is a strict subset of the Minkowski sum.
"""
import json
from itertools import combinations, product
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

def is_interval(s):
    return s == set(range(min(s), max(s) + 1))

groups = defaultdict(list)
for x in all_sets_below_rank(5):
    A = sorted(tc(x), key=lambda z: (rank(z), sorted(map(repr, tc(z)))))
    lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    ks = sorted(lev)
    d = {}
    for a, b in combinations(ks, 2):
        d[(a, b)] = sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u))
    groups[(tuple((k, len(lev[k])) for k in ks), len(A))].append(d)

rep = {"groups": 0, "marginals_interval": 0, "marginals_interval_bad": 0, "independent": 0, "dependent": 0,
       "total_interval": 0, "total_interval_bad": 0, "witnesses": []}
for key, rows in sorted(groups.items()):
    if len(rows) < 2: continue
    rep["groups"] += 1
    keys = sorted(rows[0])
    marg = {k: {r[k] for r in rows} for k in keys}
    ok_marg = all(is_interval(marg[k]) for k in keys)
    rep["marginals_interval" if ok_marg else "marginals_interval_bad"] += 1
    tot = {sum(r[k] for k in keys) for r in rows}
    mink = set()
    for combo in product(*[sorted(marg[k]) for k in keys]):
        mink.add(sum(combo))
    indep = tot == mink
    rep["independent" if indep else "dependent"] += 1
    ok_tot = is_interval(tot)
    rep["total_interval" if ok_tot else "total_interval_bad"] += 1
    if (not ok_marg or not indep) and len(rep["witnesses"]) < 5:
        rep["witnesses"].append({"profile": [list(p) for p in key[0]], "sets": len(rows),
            "marginal_intervals": ok_marg, "independent": indep,
            "totals": sorted(tot), "minkowski_size": len(mink), "totals_size": len(tot),
            "missing_from_total": sorted(mink - tot)[:6]})

print(json.dumps(rep, indent=1)[:1500])
with open("Research/Experiments/von-e-094.json", "w") as f:
    json.dump(rep, f, indent=1)
