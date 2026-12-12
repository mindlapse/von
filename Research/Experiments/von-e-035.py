#!/usr/bin/env python3
"""VON-E-035 -- the defect splits into same-level pairs and cross-level non-edges.

For every hereditarily finite set below rank 5, checks
    #incomparable == #sameRankPairs + #crossNonEdges
    2E + #sameRankPairs + #crossNonEdges == width(width-1)
and reports the cross-level non-edge count for the 71 sets whose levels are all singletons (VON-E-034).
"""
import json
from itertools import combinations
from math import comb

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

def rank(x):
    return 0 if not x else 1 + max(rank(y) for y in x)

sets = all_sets_below_rank(5)
bad_split = bad_identity = 0
singleton_cross = {}
for x in sets:
    A = list(tc(x))
    w, e = len(A), sum(len(v) for v in A)
    inc = sum(1 for u in A for v in A if u != v and not (u in v) and not (v in u))
    sr = sum(1 for u in A for v in A if u != v and rank(u) == rank(v))
    cross = sum(1 for u in A for v in A
                if (rank(u) < rank(v) and not (u in v)) or (rank(v) < rank(u) and not (v in u)))
    if inc != sr + cross:
        bad_split += 1
    if 2 * e + sr + cross != w * (w - 1):
        bad_identity += 1
    if sr == 0:
        singleton_cross[cross] = singleton_cross.get(cross, 0) + 1

result = {
    "population": len(sets),
    "violations_split": bad_split,
    "violations_identity": bad_identity,
    "singleton_level_sets_by_cross_nonedges": dict(sorted(singleton_cross.items())),
    "note": "cross-level non-edges are the structural part of the defect; same-level pairs are forced by the profile",
}
print(json.dumps(result, indent=2))
