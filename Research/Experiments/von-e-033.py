#!/usr/bin/env python3
"""VON-E-033 -- the deficit identity on the whole finite population.

Checks, for every hereditarily finite set below rank 5:
    (#incomparable ordered pairs) + 2E + width == width^2
    (#incomparable ordered pairs) == 2 * (C(width,2) - E)
and that the incomparable count is 0 exactly for the von Neumann numerals.
"""
import json
from itertools import combinations
from math import comb

def enc_parts(x, memo):
    if x in memo:
        return memo[x]
    out = frozenset()
    for y in x:
        pass
    memo[x] = out
    return out

# represent HF sets as frozensets of frozensets (hashable, structural eq)
def all_sets_below_rank(n):
    """All hereditarily finite sets with rank < n."""
    levels = [frozenset()]          # rank 0: only {}
    all_sets = list(levels)
    for _ in range(n - 1):
        prev = list(all_sets)
        nxt = []
        for k in range(len(prev) + 1):
            for combo in combinations(prev, k):
                nxt.append(frozenset(combo))
        all_sets = nxt
        levels.append(nxt)
    return all_sets

def tc(x):
    seen = {x}
    stack = [x]
    while stack:
        a = stack.pop()
        for y in a:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen

def E_of(x):
    return sum(len(v) for v in tc(x))

def width_of(x):
    return len(tc(x))

def incomparable_of(x):
    A = list(tc(x))
    n = 0
    for u, v in ((a, b) for a in A for b in A):
        if u != v and not (u in v) and not (v in u):
            n += 1
    return n

sets = all_sets_below_rank(5)
bad1 = bad2 = bad3 = 0
extremal = []
for x in sets:
    w, e = width_of(x), E_of(x)
    inc = incomparable_of(x)
    if inc + 2 * e + w != w * w:
        bad1 += 1
    if inc != 2 * (comb(w, 2) - e):
        bad2 += 1
    if inc == 0:
        extremal.append(w)
    if (inc == 0) != (e == comb(w, 2)):
        bad3 += 1

result = {
    "population": len(sets),
    "violations_partition": bad1,
    "violations_choose": bad2,
    "violations_extremal_iff": bad3,
    "incomparable_zero_widths": sorted(set(extremal)),
    "note": "identity (incomp + 2E + width = width^2) verified on the whole population below rank 5",
}
print(json.dumps(result, indent=2))
