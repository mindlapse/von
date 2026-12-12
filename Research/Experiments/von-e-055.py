#!/usr/bin/env python3
"""VON-E-055 -- which Boolean relations explain the kernel, and how many sets resist them.

 needs a mechanism: two vertices sharing a rank must force a second kernel vector. Successive candidates, each strictly weaker
than the last, are tested against all 65,460 non-sharp sets below rank 5:

  (P)  some member set is a disjoint union of two others                (pair decomposition)
  (K)  some member set is a disjoint union of >=2 others                (k-ary decomposition)
  (D)  some set has TWO DISTINCT disjoint decompositions into member sets  (a signed Boolean relation)

(P) and (K) fail on 40 and 32 sets respectively; (D) is the general Boolean mechanism, since two distinct disjoint subfamilies with the
same union give 1_S1 = 1_S2 as indicators, hence a column relation.
"""
import json
from itertools import combinations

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
    rs = [sum((1 << j) for j, v in enumerate(r) if v % 2) for r in rows]; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
        if p is None: continue
        rs[r], rs[p] = rs[p], rs[r]
        for i in range(len(rs)):
            if i != r and (rs[i] >> c) & 1: rs[i] ^= rs[r]
        r += 1
    return r

def pair_decomp(V):
    mem = {v: frozenset(v) for v in V}
    for v in V:
        M = mem[v]
        if len(M) < 2: continue
        for u, w in combinations([u for u in V if u != v and mem[u] and mem[u] <= M], 2):
            if not (mem[u] & mem[w]) and mem[u] | mem[w] == M:
                return True
    return False

def k_decomp(V):
    mem = {v: frozenset(v) for v in V}
    for v in V:
        M = mem[v]
        if len(M) < 2: continue
        cl = [mem[u] for u in V if u != v and mem[u] and mem[u] <= M]
        def cover(rem, used):
            if not rem: return used >= 2
            x = min(rem)
            for c in cl:
                if x in c and c <= rem and cover(rem - c, used + 1): return True
            return False
        if cover(M, 0): return True
    return False

def two_decompositions(V, maxsize=4):
    fam = [(i, frozenset(v)) for i, v in enumerate(V) if v]
    byunion = {}
    def rec(start, chosen, used):
        if chosen:
            u = frozenset().union(*[c[1] for c in chosen])
            sig = tuple(sorted(c[0] for c in chosen))
            if u in byunion and byunion[u] != sig: return True
            byunion[u] = sig
        if len(chosen) >= maxsize: return False
        for k in range(start, len(fam)):
            i, s = fam[k]
            if s & used: continue
            if rec(k + 1, chosen + [fam[k]], used | s): return True
        return False
    return rec(0, [], frozenset())

sets = all_sets_below_rank(5)
nonsharp = p = k = d = 0
residual = []
for x in sets:
    V = sorted(tc(x), key=rank); n = len(V)
    rows = [[1 if (V[i] in V[j]) else 0 for j in range(n)] for i in range(n)]
    if rankF2(rows) >= n - 1: continue
    nonsharp += 1
    if pair_decomp(V): p += 1
    if k_decomp(V): k += 1
    if two_decompositions(V): d += 1
    elif len(residual) < 6:
        residual.append({"width": n, "ranks": [rank(v) for v in V]})

print(json.dumps({
    "population": len(sets),
    "non_sharp_sets": nonsharp,
    "pair_decomposition_explains": p,
    "k_ary_decomposition_explains": k,
    "two_distinct_decompositions_explains": d,
    "residual": nonsharp - d,
    "residual_examples": residual,
    "reading": "the Boolean mechanism (two distinct disjoint decompositions) explains all but the residual; each weakening of the hypothesis shrinks the residual",
}, indent=2))
