#!/usr/bin/env python3
"""VON-E-059 -- which structural feature decides the nullity on profile (1,1,1,2,2)?

960 sets carry that profile: 768 have nullity 2, 192 have nullity 3. VON-E-058 excluded twins-below. Here a battery of candidate
invariants is tested for DETERMINISM: a feature decides the nullity iff no value of the feature is realised with two different nullities.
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

recs = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank)
    prof = tuple(sorted(Counter(rank(v) for v in V).values()))
    if prof != (1, 1, 1, 2, 2): continue
    n = len(V)
    A = [[1 if (V[i] in V[j]) else 0 for j in range(n)] for i in range(n)]
    nul = n - rankF2(A)
    L = defaultdict(list)
    for i, v in enumerate(V): L[rank(v)].append(i)
    x4, x5 = V[L[3][0]], V[L[3][1]]
    lower = set(V[:5])            # ranks 0..2
    lo4, lo5 = (x4 & lower), (x5 & lower)
    recs.append({
        "nullity": nul,
        "sizes": tuple(sorted((len(x4), len(x5)))),
        "cmp": "eq" if x4 == x5 else ("sub" if (x4 < x5 or x5 < x4) else "inc"),
        "lower_parts_equal": lo4 == lo5,
        "lower_parts_comparable": lo4 <= lo5 or lo5 <= lo4,
        "share_below": len(lo4 & lo5),
        "share_at_L2": len((x4 & set(V[2:4])) & (x5 & set(V[2:4]))),
        "union_size": len(x4 | x5),
        "inter_size": len(x4 & x5),
        "sym_diff": len(x4 ^ x5),
        "lo_sizes": tuple(sorted((len(lo4), len(lo5)))),
        "x4_has_empty": frozenset() in x4, "x5_has_empty": frozenset() in x5,
        "both_have_empty": (frozenset() in x4) == (frozenset() in x5),
    })

feats = [k for k in recs[0] if k != "nullity"]
report = {}
for f in feats:
    tab = defaultdict(set)
    for r in recs: tab[r[f]].add(r["nullity"])
    report[f] = {"determines": all(len(v) == 1 for v in tab.values()),
                 "n_values": len(tab),
                 "ambiguous_values": [str(k) for k, v in tab.items() if len(v) > 1][:4]}
det = [f for f in feats if report[f]["determines"]]
print(json.dumps({"count": len(recs), "nullity_distribution": dict(Counter(r["nullity"] for r in recs)),
                  "determining_features": det, "detail": report}, indent=2))
