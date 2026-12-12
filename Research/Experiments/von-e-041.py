#!/usr/bin/env python3
"""VON-E-041 -- maximal edge count for a rank profile = downward closure in the rank order.

Theorems under test (VON-C-000137):
    two_mul_edgeCount_le_sub_sameRank     : 2E <= w(w-1) - #sameRank
    crossNonEdges_card_eq_zero_iff        : #crossNon == 0  <=>  every lower-rank vertex is a member
    two_mul_edgeCount_eq_iff_contains_lower : equality above <=> downward closure

Discovery to be tested: is the maximal family exactly the numerals, and can the *chain* hypothesis of VON-C-000130/000132 be
replaced by the weaker "every vertex of tc x is transitive"?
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

def transitive(x):
    return all(z in x for y in x for z in y)

def vnum(n):
    v = frozenset()
    for _ in range(n):
        v = frozenset([v])
    # vNum n = {0,...,n-1}
    out = frozenset()
    cur = frozenset()
    for _ in range(n):
        out = out | {cur}
        cur = out
    return out

sets = all_sets_below_rank(5)
numerals = {vnum(n) for n in range(5)}
bad_bound = bad_iff = bad_eq = 0
zero_cross, all_trans, num_hit = set(), set(), set()
chain_sets = set()
trans_count_by_rank = {}

for x in sets:
    A = list(tc(x))
    w, e = len(A), sum(len(v) for v in A)
    sr = sum(1 for u in A for v in A if u != v and rank(u) == rank(v))
    cross = sum(1 for u in A for v in A
                if (rank(u) < rank(v) and not (u in v)) or (rank(v) < rank(u) and not (v in u)))
    downward = all(u in v for u in A for v in A if rank(u) < rank(v))
    if 2 * e > w * (w - 1) - sr:
        bad_bound += 1
    if (cross == 0) != downward:
        bad_iff += 1
    if (2 * e == w * (w - 1) - sr) != downward:
        bad_eq += 1
    if cross == 0:
        zero_cross.add(x)
    av = all(transitive(v) for v in A)
    if av:
        all_trans.add(x)
    if x in numerals:
        num_hit.add(x)
    if all(u <= v or v <= u for u in A for v in A):
        chain_sets.add(x)
    if transitive(x):
        r = rank(x)
        trans_count_by_rank[r] = trans_count_by_rank.get(r, 0) + 1

print(json.dumps({
    "population": len(sets),
    "violations_profile_bound": bad_bound,
    "violations_zero_iff_downward": bad_iff,
    "violations_equality_iff_downward": bad_eq,
    "counts": {
        "zero_cross": len(zero_cross),
        "all_vertices_transitive": len(all_trans),
        "numerals_in_population": len(num_hit),
        "closure_is_a_chain": len(chain_sets),
        "x_transitive": sum(trans_count_by_rank.values()),
    },
    "zero_cross_equals_numerals": zero_cross == num_hit,
    "all_vertices_transitive_equals_numerals": all_trans == num_hit,
    "chain_equals_numerals": chain_sets == num_hit,
    "transitive_sets_per_rank": dict(sorted(trans_count_by_rank.items())),
    "note": "if all_vertices_transitive == numerals but chain is strictly smaller elsewhere, the chain hypothesis of "
            "VON-C-000130 is stronger than necessary",
}, indent=2))
