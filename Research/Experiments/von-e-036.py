#!/usr/bin/env python3
"""VON-E-036 -- realisable cross-non-edge counts, grouped by level profile.

For every hereditarily finite set below rank 5, group by its level profile (the tuple of level sizes, bottom rank first) and
record the set of cross-non-edge counts realised within that profile. The question is whether each such set is
`{min, min+2, ..., max}` -- an interval of even numbers.
"""
import json
from itertools import combinations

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

profiles = {}
for x in all_sets_below_rank(5):
    A = list(tc(x))
    prof = [0] * (max(rank(v) for v in A) + 1)
    for v in A:
        prof[rank(v)] += 1
    prof = tuple(prof)
    cross = sum(1 for u in A for v in A
                if (rank(u) < rank(v) and not (u in v)) or (rank(v) < rank(u) and not (v in u)))
    profiles.setdefault(prof, set()).add(cross)

noninterval = {str(k): sorted(v) for k, v in profiles.items()
               if sorted(v) != list(range(min(v), max(v) + 1, 2))}
odd = {str(k): sorted(c for c in v if c % 2) for k, v in profiles.items() if any(c % 2 for c in v)}
result = {
    "profiles": len(profiles),
    "profiles_not_even_interval": noninterval,
    "profiles_with_odd_count": odd,
    "single_valued_profiles": sum(1 for v in profiles.values() if len(v) == 1),
    "widest_profile": max(profiles.items(), key=lambda kv: len(kv[1]))[0],
    "widest_profile_counts": sorted(max(profiles.values(), key=len)),
    "note": "each level profile realises a contiguous run of even cross counts, or the data says otherwise",
}
print(json.dumps(result, indent=2))
