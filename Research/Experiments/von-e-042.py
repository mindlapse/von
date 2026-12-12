#!/usr/bin/env python3
"""VON-E-042 -- is the cross-non-edge count an INTERVAL for a fixed rank profile?

Conjecture: for a fixed rank profile (the counts c_r of vertices at each rank), the realised values of
#crossNonEdges are exactly the even numbers in [min, max].

Method: enumerate every hereditarily finite set below rank 5, group by rank profile, and for each group check
    realised == {m : m even, min <= m <= max}
A group with a gap or a parity violation is a counterexample to the conjecture as stated.
"""
import json
from itertools import combinations
from collections import defaultdict

def all_sets_below_rank(n):
    all_sets = [frozenset()]
    for _ in range(n - 1):
        prev = list(all_sets)
        all_sets = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return all_sets

def tc(x):
    seen, stack = {x}, [x]
    while stack:
        a = stack.pop()
        for y in a:
            if y not in seen:
                seen.add(y); stack.append(y)
    return seen

_rank_cache = {}
def rank(x):
    if x in _rank_cache:
        return _rank_cache[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _rank_cache[x] = r
    return r

sets = all_sets_below_rank(5)
by_profile = defaultdict(set)
for x in sets:
    A = list(tc(x))
    prof = tuple(sorted((r, sum(1 for v in A if rank(v) == r)) for r in {rank(v) for v in A}))
    cross = sum(1 for u in A for v in A
                if (rank(u) < rank(v) and not (u in v)) or (rank(v) < rank(u) and not (v in u)))
    by_profile[prof].add(cross)

violations = []
for prof, vals in sorted(by_profile.items(), key=lambda kv: (sum(c for _, c in kv[0]), kv[0])):
    lo, hi = min(vals), max(vals)
    expected = {m for m in range(lo, hi + 1) if m % 2 == 0}
    if vals != expected:
        violations.append({
            "profile": str(prof),
            "realised": sorted(vals),
            "expected_even_interval": sorted(expected),
            "missing": sorted(expected - vals),
            "extra": sorted(vals - expected),
        })

print(json.dumps({
    "population": len(sets),
    "profiles": len(by_profile),
    "profiles_violating_interval": len(violations),
    "violations": violations[:12],
    "profiles_by_size": sorted(
        [[str(sum(c for _, c in p)), str(p), sorted(v)] for p, v in by_profile.items()],
        key=lambda t: (int(t[0]), t[1]))[:18],
}, indent=2))