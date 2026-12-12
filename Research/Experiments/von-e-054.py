#!/usr/bin/env python3
"""VON-E-054 -- is a disjoint-union decomposition of a member set the *only* source of nullity?

The smallest non-sharp set has kernel `span{e_∅, -e_{{∅}} - e_{{{∅}}} + e_{∅,{∅}}}` (`VON-E-053`), and that second vector is exactly
the column relation

    col({∅,{∅}}) = col({∅}) + col({{∅}})        i.e.      M({∅,{∅}}) = M({∅}) ⊎ M({{∅}}),

a disjoint-union decomposition of one member set into two others.  Call such a vertex **decomposable**.

Claim A (sufficient, easy): a decomposable vertex forces nullity >= 2, because four columns (0, col u, col w, col u + col w) then span
at most two dimensions.

Question here: is decomposability also *necessary* for nullity >= 2?  Measure, over all sets below rank 5:
  * how many non-sharp sets (nullity >= 2) contain a decomposable vertex,
  * and for the rest, what the nullity is.
"""
import json
from itertools import combinations
from fractions import Fraction

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s)
        s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen:
                seen.add(y); st.append(y)
    return seen

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _c[x] = r; return r

def rankF2(rows):
    n = len(rows[0]) if rows else 0
    rs = [sum((1 << j) for j, v in enumerate(r) if v % 2) for r in rows]
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
        if p is None: continue
        rs[r], rs[p] = rs[p], rs[r]
        for i in range(len(rs)):
            if i != r and (rs[i] >> c) & 1: rs[i] ^= rs[r]
        r += 1
    return r

def decomposable(V):
    """Is some vertex's member set a disjoint union of >= 2 OTHER vertices' member sets (any arity)?"""
    members = {v: frozenset(v) for v in V}
    for v in V:
        M = members[v]
        if len(M) < 2: continue
        cands = [members[u] for u in V if u != v and members[u] and members[u] <= M]
        # exact cover of M by pairwise disjoint candidates, using >= 2 of them
        from functools import lru_cache
        cl = sorted({c for c in cands}, key=len, reverse=True)
        def cover(remaining, used):
            if not remaining:
                return used >= 2
            if not cl or used > len(M):
                return False
            x = min(remaining)
            for c in cl:
                if x in c and c <= remaining:
                    if cover(remaining - c, used + 1):
                        return True
            return False
        if cover(M, 0):
            return True
    return False

sets = all_sets_below_rank(5)
nonsharp = decomposable_count = 0
missing = []
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    rows = [[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)]
    if rankF2(rows) >= n - 1: continue          # sharp: nullity 1
    nonsharp += 1
    if decomposable(A):
        decomposable_count += 1
    elif len(missing) < 5:
        missing.append({"width": n, "set_rank": rank(x), "nullity": n - rankF2(rows),
                        "ranks": [rank(v) for v in A]})

print(json.dumps({
    "population": len(sets),
    "non_sharp_sets": nonsharp,
    "with_a_decomposable_vertex": decomposable_count,
    "without": nonsharp - decomposable_count,
    "examples_without": missing,
    "decomposability_is_necessary": nonsharp == decomposable_count,
}, indent=2))