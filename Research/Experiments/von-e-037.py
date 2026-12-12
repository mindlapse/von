#!/usr/bin/env python3
"""VON-E-037 -- `enc` reflects inclusion on a closure exactly when the closure is a subset-chain.

Checks the iff `Von.enc_reflects_iff_chain` on every hereditarily finite set below rank 5, and reports which sets have
chain closures (expected: the von Neumann numerals, one per width).
"""
import json
from itertools import combinations

def all_sets_below_rank(n):
    all_sets = [frozenset()]
    for _ in range(n - 1):
        prev = list(all_sets)
        all_sets = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return all_sets

def enc(x, memo={}):
    key = x
    if key in memo:
        return memo[key]
    v = sum(1 << enc(y) for y in x)
    memo[key] = v
    return v

def tc(x):
    seen, stack = {x}, [x]
    while stack:
        a = stack.pop()
        for y in a:
            if y not in seen:
                seen.add(y); stack.append(y)
    return seen

sets = all_sets_below_rank(5)
mismatch = 0
chain_closures = []
for x in sets:
    A = list(tc(x))
    reflects = all(not (enc(u) <= enc(v)) or (u <= v) for u in A for v in A)
    chain = all((u <= v) or (v <= u) for u in A for v in A)
    if reflects != chain:
        mismatch += 1
    if chain:
        chain_closures.append((len(A), enc(x), sorted(
            tuple(sorted(enc(z) for z in v)) for v in A)[:1]))

result = {
    "population": len(sets),
    "violations_of_iff": mismatch,
    "chain_closure_count": len(chain_closures),
    "chain_closures_width_code": sorted((w, c) for (w, c, _) in chain_closures),
    "note": "expected: one chain-closure set per width 1..5, the von Neumann numerals",
}
print(json.dumps(result, indent=2))
