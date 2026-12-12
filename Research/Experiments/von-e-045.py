#!/usr/bin/env python3
"""VON-E-045 -- an explicit witness pair: equal invariants, different matrix rank.

VON-E-044 showed no tuple of (width, E, sameRank/2, distinct ranks, height, member pairs, sum |M|^2) determines the rank.
This finds the SMALLEST such witness pair, so the claim "the matrix rank is a new invariant" is an existence theorem, not a
statistical remark.
"""
import json
from itertools import combinations
from fractions import Fraction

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

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _c[x] = r
    return r

def matrix_rank(rows):
    m = [list(map(Fraction, r)) for r in rows]
    nrows, ncols = len(m), (len(m[0]) if m else 0)
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if m[i][c] != 0), None)
        if piv is None: continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(nrows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
        if r == nrows: break
    return r

def describe(x, limit=4000):
    def s(y, depth=0):
        if depth > 3: return "…"
        if not y: return "{}"
        return "{" + ",".join(s(z, depth + 1) for z in sorted(y, key=lambda t: (len(t), repr(t)))) + "}"
    out = s(x)
    return out if len(out) <= limit else out[:limit] + "…"

def invariants(x):
    A = sorted(tc(x), key=rank)
    n = len(A)
    E = sum(len(v) for v in A)
    sr = sum(1 for u in range(n) for v in range(n) if u != v and rank(A[u]) == rank(A[v])) // 2
    return {
        "width": n, "E": E, "sameRank2": sr,
        "distinct_ranks": len({rank(v) for v in A}),
        "height": max(rank(v) for v in A),
        "pairs_of_members": sum(1 for u in A for v in A if u in v and len(u) > 0),
        "sum_sq_members": sum(len(v) ** 2 for v in A),
    }, matrix_rank([[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)])

sets = all_sets_below_rank(5)
buckets = {}
for x in sets:
    inv, r = invariants(x)
    key = tuple(inv[k] for k in sorted(inv))
    buckets.setdefault(key, {}).setdefault(r, []).append(x)

witness = None
for key, byrank in sorted(buckets.items(), key=lambda kv: kv[0]):
    if len(byrank) > 1:
        ranks = sorted(byrank)
        a = byrank[ranks[0]][0]
        b = byrank[ranks[1]][0]
        def profile(y):
            A = sorted(tc(y), key=rank)
            idx = {v: i for i, v in enumerate(A)}
            return [sorted(idx[m] for m in v) for v in A]
        witness = {
            "invariants": dict(zip(sorted(invariants(a)[0]), key)),
            "rank_of_first": ranks[0], "rank_of_second": ranks[1],
            "first_profile_members_by_vertex": profile(a),
            "second_profile_members_by_vertex": profile(b),
            "first": describe(a), "second": describe(b),
        }
        break

print(json.dumps({
    "population": len(sets),
    "witness_pair": witness,
    "note": "equal values of every tested invariant, different matrix rank",
}, indent=2, ensure_ascii=False))