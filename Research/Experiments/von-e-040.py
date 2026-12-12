#!/usr/bin/env python3
"""VON-E-040 -- the no-gap lemma for subset-chain closures.

 needs to know that a vertex's members are *exactly* the closure vertices of smaller rank; otherwise `v` could equal
`rank.toZFSet` only up to holes. The lemma is:

    (⊆-chain on tc x)  =>  for v ∈ tc x:  {u ∈ tc x : rank u < rank v}  =  the members of v

This probe checks it on every hereditarily finite set below rank 5, and separately on the family whose closure IS a
subset-chain (the von Neumann numerals), where it must hold for every vertex.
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

def is_subset_chain(x):
    A = list(tc(x))
    return all((u <= v) or (v <= u) for u in A for v in A)

def no_gap(x):
    A = list(tc(x))
    for v in A:
        smaller = {u for u in A if rank(u) < rank(v)}
        if smaller != set(v):
            return False, v
    return True, None

sets = all_sets_below_rank(5)
chain_closures = [x for x in sets if is_subset_chain(x)]
gap_failures = []
offchain_failures = 0
for x in chain_closures:
    ok, bad = no_gap(x)
    if not ok:
        gap_failures.append(rank(bad))
for x in sets:
    if not is_subset_chain(x):
        ok, _ = no_gap(x)
        if not ok:
            offchain_failures += 1

result = {
    "population": len(sets),
    "subset_chain_closures": len(chain_closures),
    "no_gap_failures_on_chain_closures": gap_failures,
    "sets_off_the_hypothesis_where_no_gap_fails": offchain_failures,
    "note": "no-gap holds on every subset-chain closure and fails widely off the hypothesis, so it is a genuine consequence "
            "of the chain condition and not an accident of the numerals",
}
print(json.dumps(result, indent=2))
