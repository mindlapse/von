#!/usr/bin/env python3
"""VON-E-066 -- is the EXCESS nullity beyond |L_r| explained by the top-level block?

VON-C-000173: nullity >= |L_r| (highest repeated level), 0 violations, slack in {0,1}.
VON-E-060: on profile (1,1,1,2,2), nullity = 3 iff a specific 4x4 minor is singular -- a determinant condition.

Question: is the excess nullity - |L_r| explained by the rank of the block A[rows rank < r, cols L_r]?
Candidate C1:  nullity = |L_r| + (|L_r| - rank A[rows < r, cols L_r]).
Also measured: the profile of (excess, deficiency of that block) pairs, to see what the excess is a function of.
"""
import json
from itertools import combinations
from collections import Counter, defaultdict

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s
def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _c[x] = r; return r
def nul(rows, cols, V):
    m = [[1 if V[i] in V[j] else 0 for j in cols] for i in rows]
    nc = len(cols); rk = 0
    for c in range(nc):
        p = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[rk], m[p] = m[p], m[rk]
        pv = m[rk][c]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]; m[i] = [x * pv - f * y for x, y in zip(m[i], m[rk])]
        rk += 1
    return nc - rk

agree = disagree = 0; pairs = Counter(); ex = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank); n = len(V)
    lev = defaultdict(list)
    for i, v in enumerate(V): lev[rank(v)].append(i)
    rep = sorted(r for r, L in lev.items() if len(L) >= 2)
    if not rep: continue
    r = rep[-1]; Lr = lev[r]
    total = nul(range(n), range(n), V)
    rows = [i for i in range(n) if rank(V[i]) < r]
    blk_def = nul(rows, Lr, V)          # nullity of the block rows(<r) x L_r
    pred = len(Lr) + blk_def
    if pred == total: agree += 1
    else:
        disagree += 1
        if len(ex) < 4: ex.append({"sizes": sorted(len(L) for L in lev.values()), "excess": total - len(Lr),
                                   "blk_def": blk_def, "pred": pred, "actual": total})
    pairs[(total - len(Lr), blk_def)] += 1
print(json.dumps({
    "C1_nullity_=_|Lr|_+_def(block)": {"agree": agree, "disagree": disagree, "examples": ex},
    "pairs_(excess,_block_def)": {str(k): v for k, v in sorted(pairs.items())},
    "excess_determined_by_block_def": all(len(v) == 1 for v in
        {k[1]: set() for k in pairs}.values()) or None,
}, indent=2))
