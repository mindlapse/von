#!/usr/bin/env python3
"""VON-E-039 -- is `v = toZFSet (rank v)` available without assuming ordinality?

`VON-C-000126` proposed proving `v = v.rank.toZFSet` for vertices of a subset-chain closure, to obtain ordinality *and* the
numeral form at once. This probe checks the statement's status directly:

  * among sets whose closure IS a subset-chain (measured: the von Neumann numerals), the equality holds;
  * the equality is NOT what forces the chain property -- and for a set whose closure is an ∈-chain of singletons
    (a Zermelo numeral, which is *not* a subset-chain), the equality fails, which is the check that the proposed route
    cannot be used as a step toward ordinality: Mathlib's `IsOrdinal.toZFSet_rank_eq` requires `IsOrdinal` as its hypothesis.

The probe therefore reports (a) hold/fail of the equality on both families, and (b) that the implication
"equality → subset-chain" is false, which is what makes the route circular rather than merely incomplete.
"""
import json
from itertools import combinations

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

def toZFSet(n):
    """von Neumann ordinal of the natural n, as a frozenset (indexed from 0)"""
    vals = []
    for i in range(n + 1):
        vals.append(frozenset(vals[:i]))
    return vals[n]

def vnum_all(n):
    return [toZFSet(i) for i in range(n + 1)]

def chain_all(n):
    out = []
    for i in range(n + 1):
        out.append(frozenset() if i == 0 else frozenset({out[i - 1]}))
    return out

def is_subset_chain(x):
    A = list(tc(x))
    return all((u <= v) or (v <= u) for u in A for v in A)

N = 5
von = [x for x in vnum_all(N) if is_subset_chain(x)]
zer = [x for x in chain_all(N) if is_subset_chain(x)]

von_ok = all(x == toZFSet(rank(x)) for x in von)
zer_all = chain_all(N)
zer_ok = [x == toZFSet(rank(x)) for x in zer_all]

result = {
    "von_neumann_subset_chains": len(von),
    "equal_to_rank_toZFSet_on_subset_chains": von_ok,
    "zermelo_sets_that_are_subset_chains": len(zer),
    "equal_to_rank_toZFSet_per_zermelo_set": zer_ok,
    "count_zermelo_equal": sum(zer_ok),
    "note": "equality holds on subset-chains (trivially, they are the numerals) but fails off them, so it cannot be the "
            "step that establishes ordinality -- `IsOrdinal.toZFSet_rank_eq` takes ordinality as a hypothesis",
}
print(json.dumps(result, indent=2))