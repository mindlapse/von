#!/usr/bin/env python3
"""VON-E-034 -- the level-profile sharpening of the clique bound.

For every hereditarily finite set below rank 5, checks the statement actually proved,
    2E + (#ordered same-rank distinct pairs) <= width(width-1),
and the sufficiency direction `same-rank pair exists => E < C(width,2)`.

It also measures the *converse*, which is NOT claimed and is false: sets whose levels are all singletons but which still fall
short of the clique, i.e. incomparability arising between vertices of different ranks.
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
    # rank({}) = 0, rank(x) = sup(rank y)+1
    if not x:
        return 0
    return 1 + max(rank(y) for y in x)

def E(x):
    return sum(len(v) for v in tc(x))

sets = all_sets_below_rank(5)
bad_bound = bad_suff = 0
single_level_not_clique = 0
examples = []
for x in sets:
    A = tc(x)
    w, e = len(A), E(x)
    sr = sum(1 for u in A for v in A if u != v and rank(u) == rank(v))
    if 2 * e + sr > w * (w - 1):
        bad_bound += 1
    # sufficiency, as proved: a same-rank pair forces a strict gap below the clique
    if sr > 0 and not (e < comb(w, 2)):
        bad_suff += 1
    # the converse is not claimed: singleton levels but still short of the clique
    if sr == 0 and e < comb(w, 2):
        single_level_not_clique += 1
        if len(examples) < 3:
            examples.append({"width": w, "E": e, "clique": comb(w, 2),
                             "ranks": sorted(rank(v) for v in A)})

result = {
    "population": len(sets),
    "violations_level_bound": bad_bound,
    "violations_sufficiency": bad_suff,
    "singleton_levels_but_not_clique": single_level_not_clique,
    "examples": examples,
    "note": "incomparability is not only a same-level phenomenon; the level-profile bound is necessary, not sufficient",
}
print(json.dumps(result, indent=2))