#!/usr/bin/env python3
"""VON-E-064 -- does the truncation iterate? Prediction: nullity = nullity(A[rank < r0, rank <= r0]) at the LOWEST repeated level r0.

VON-C-000176 reduces nullity(A) to the nullity of A[rank < r, rank <= r] at the highest repeated level r. If the reduction applies to that
minor in turn (its rows and columns are still membership-incidence rows and columns, and its weightlessness descent still has the rows it
needs), then iterating peels one repeated level at a time and lands at the LOWEST repeated level r0:

    nullity(A) = nullity( A[ rank < r0 , rank <= r0 ] ).

That is a strong claim -- it says the nullity is carried entirely by the bottom of the structure, and nothing above r0 matters. Tested on
all 65,536 sets, together with the iterated version (peel one step at a time and check every intermediate step).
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

low_ok = low_bad = 0; step_ok = step_bad = 0; ex = []; norep = 0
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank); n = len(V)
    lev = defaultdict(list)
    for i, v in enumerate(V): lev[rank(v)].append(i)
    rep = sorted(r for r, L in lev.items() if len(L) >= 2)
    nul = nul_of(range(n), range(n), V)
    if not rep:
        norep += 1
        continue
    r0, rtop = rep[0], rep[-1]
    pred_low = nul_of([i for i in range(n) if rank(V[i]) < r0], [i for i in range(n) if rank(V[i]) <= r0], V) if r0 > 0 else nul
    if pred_low == nul: low_ok += 1
    else:
        low_bad += 1
        if len(ex) < 4: ex.append({"sizes": sorted(len(L) for L in lev.values()), "r0": r0, "actual": nul, "pred_lowest": pred_low})
    # iterated: peel from the top one repeated level at a time, comparing each step
    rows, cols, cur = list(range(n)), list(range(n)), nul
    ok = True
    for r in reversed(rep):
        rows = [i for i in rows if rank(V[i]) < r]
        cols = [i for i in cols if rank(V[i]) <= r]
        nxt = nul_of(rows, cols, V) if rows else len(cols)
        if nxt != cur: ok = False
        cur = nxt
    if ok: step_ok += 1
    else: step_bad += 1
print(json.dumps({
    "lowest_repeated_level_rule": {"agree": low_ok, "disagree": low_bad, "examples": ex, "exact": low_bad == 0},
    "iterated_peeling_every_step_exact": {"agree": step_ok, "disagree": step_bad, "exact": step_bad == 0},
    "no_repeat_sets": norep,
}, indent=2))
