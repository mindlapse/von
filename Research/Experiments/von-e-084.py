#!/usr/bin/env python3
"""VON-E-084 -- what distinguishes the sets where rank = max matching from where it fails?

VON-E-082 (n <= 6) found rank = term rank on 92/92 sets. VON-E-083 refuted it at n = 7: 17 of 200 sets have rank < matching -- so the identity is a
law of the small population only. This experiment asks which invariant separates them: nullity, rank profile, level sizes.
"""
import json, random
from itertools import combinations
from collections import Counter
from fractions import Fraction

random.seed(31)
def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s
_c = {}
def rank_(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank_(y) for y in x); _c[x] = r; return r
def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
def rank_mod(A, n):
    M = [[Fraction(v) for v in row] for row in A]; r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]; M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
def max_matching(A, n):
    match = [-1] * n
    def try_(u, seen):
        for v in range(n):
            if A[u][v] and not seen[v]:
                seen[v] = True
                if match[v] == -1 or try_(match[v], seen):
                    match[v] = u; return True
        return False
    return sum(1 for u in range(n) if try_(u, [False] * n))

by_size = {}
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    by_size.setdefault(len(V), []).append(V)
pool = random.sample(by_size[7], 100)

ok, bad = [], []
for V in pool:
    n = len(V)
    ranks = [rank_(v) for v in V]
    prof = [ranks.count(i) for i in range(max(ranks) + 1)]
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    rk, mm = rank_mod(A, n), max_matching(A, n)
    rec = {"n": n, "rank": rk, "matching": mm, "nullity": n - rk, "profile": prof,
           "max_level": max(prof), "n_repeated_levels": sum(1 for c in prof if c >= 2)}
    (ok if rk == mm else bad).append(rec)

def summarise(rs, label):
    return {label: {
        "count": len(rs),
        "nullity": dict(sorted(Counter(r["nullity"] for r in rs).items())),
        "max_level": dict(sorted(Counter(r["max_level"] for r in rs).items())),
        "n_repeated_levels": dict(sorted(Counter(r["n_repeated_levels"] for r in rs).items())),
    }}

out = {}
out.update(summarise(ok, "rank_equals_matching"))
out.update(summarise(bad, "rank_below_matching"))
out["nullity_one_implies_equality"] = all(r["rank"] == r["matching"] for r in ok + bad if r["nullity"] == 1)
out["nullity_gt_one_always_fails"] = all(r["rank"] != r["matching"] for r in ok + bad if r["nullity"] > 1)
out["mismatch_nullities"] = [r["nullity"] for r in bad]
out["mismatch_profiles"] = [r["profile"] for r in bad[:6]]
print(json.dumps(out, indent=2))
