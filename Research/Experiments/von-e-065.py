#!/usr/bin/env python3
"""VON-E-065 -- why the truncation does not iterate, and what remains after peeling level r.

VON-E-064 refuted the "lowest repeated level" iteration. Diagnosis: the reduction keeps EVERY column of rank <= r, including the repeated
level r itself, so the minor's own highest repeated level is still r -- the reduction is a FIXED POINT, not a recursion.

What it does give: it discards exactly the rows of rank >= r (all levels above r, which are singletons). Measured here:
  (a) nullity(A) - nullity(A[rank < r, rank < r])  -- distribution, to see whether peeling the level-r columns too has a clean cost;
  (b) whether that difference is a function of |L_r| and the profile.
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

def nul_of(rows, cols, V):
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

diffs = Counter(); by_Lr = defaultdict(set); profiles = defaultdict(set)
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank); n = len(V)
    lev = defaultdict(list)
    for i, v in enumerate(V): lev[rank(v)].append(i)
    rep = sorted(r for r, L in lev.items() if len(L) >= 2)
    if not rep: continue
    r = rep[-1]
    nul = nul_of(range(n), range(n), V)
    inner_rows = [i for i in range(n) if rank(V[i]) < r]
    inner_cols = [i for i in range(n) if rank(V[i]) < r]
    inner = nul_of(inner_rows, inner_cols, V) if inner_rows else 0
    d = nul - inner
    diffs[d] += 1
    Lr = len(lev[r])
    by_Lr[(Lr,)].add(d)
    profiles[(tuple(sorted(len(L) for L in lev.values())), Lr)].add(d)
print(json.dumps({
    "note": "diff = nullity(A) - nullity(A[rank<r, rank<r])",
    "diff_distribution": {str(k): v for k, v in sorted(diffs.items())},
    "diff_determined_by_|L_r|": all(len(v) == 1 for v in by_Lr.values()),
    "diff_determined_by_(profile,|L_r|)": all(len(v) == 1 for v in profiles.values()),
    "ambiguous_profile_groups": {str(k): sorted(v) for k, v in profiles.items() if len(v) > 1},
}, indent=2))
