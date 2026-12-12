import json
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction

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

def rref_rank(rows):
    M = [[Fraction(v) for v in r] for r in rows]
    n = len(M[0]) if M else 0; rk = 0
    for c in range(n):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        pv = M[rk][c]
        M[rk] = [v / pv for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk

def analyse(x):
    V = sorted(tc(x), key=rank); n = len(V)
    A = [[1 if (V[i] in V[j]) else 0 for j in range(n)] for i in range(n)]
    lev = defaultdict(list)
    for i, v in enumerate(V): lev[rank(v)].append(i)
    rep = [r for r, L in lev.items() if len(L) >= 2]
    nul = n - rref_rank(A)
    if not rep: return {"n": n, "profile": sorted(len(L) for L in lev.values()), "r": None, "nullity": nul, "minor_nullity": nul, "rows": 0, "cols": 0, "minor_rank": 0, "support_ok": True}
    r = max(rep)
    rows = [i for i in range(n) if rank(V[i]) < r]
    cols = [i for i in range(n) if 2 <= rank(V[i]) <= r]
    minor = [[A[a][v] for v in cols] for a in rows]
    return {"n": n, "profile": sorted(len(L) for L in lev.values()), "r": r, "nullity": nul,
            "rows": len(rows), "cols": len(cols), "minor_rank": rref_rank(minor) if minor else 0,
            "minor_nullity": (len(cols) - rref_rank(minor)) if minor else 0,
            "support_ok": all(rank(V[i]) in [0] + list(range(2, r + 1)) for i in range(n))}

# find a disagreeing case
bad = None
for x in all_sets_below_rank(5):
    d = analyse(x)
    if d["r"] and d["nullity"] != d["minor_nullity"]:
        bad = d; break
print(json.dumps(bad or {"note": "no disagreement"}, indent=2))