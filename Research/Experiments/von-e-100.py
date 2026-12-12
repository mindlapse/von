#!/usr/bin/env python3
"""VON-E-100 -- is d_{0,b} always 0? And what are the coordinates of VON-C-000243's witness really?

Discipline: a computation that disagrees with a proved/obvious fact is evidence about the computation. d_{0,b} must be 0
for every b, because level 0 is {empty set} and the empty set is a member of every nonempty set. If the witness of
-000243 reports a 0..6 marginal for a coordinate involving level 0, that coordinate is mislabelled.
"""
import json
from itertools import combinations
from collections import defaultdict

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        prev = list(s)
        s = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return s
def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
_rc = {}
def rank(x):
    if x in _rc: return _rc[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _rc[x] = r; return r

zero_violations = 0
target = None
for x in all_sets_below_rank(5):
    A = list(tc(x)); lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    ks = sorted(lev)
    prof = tuple((k, len(lev[k])) for k in ks)
    coords = list(combinations(ks, 2))
    vec = tuple(sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u)) for a, b in coords)
    for (a, b), dv in zip(coords, vec):
        if a == 0 and dv != 0:
            zero_violations += 1
    if prof == ((0, 1), (1, 1), (2, 2), (3, 6), (4, 1)):
        if target is None: target = {"coords": coords, "vectors": set()}
        target["vectors"].add(vec)

out = {"d_zero_always_zero": zero_violations == 0, "violations": zero_violations}
if target:
    V = sorted(target["vectors"])
    marg = [sorted({v[i] for v in V}) for i in range(len(target["coords"]))]
    out["witness_profile"] = {
        "coords": [list(c) for c in target["coords"]],
        "marginals": marg,
        "n_vectors": len(V),
        "vectors_sample": [list(v) for v in V[:6]],
        "coords_with_range_gt0": [list(target["coords"][i]) for i, m in enumerate(marg) if len(m) > 1]
    }
print(json.dumps(out, indent=1)[:1400])
with open("Research/Experiments/von-e-100.json", "w") as f: json.dump(out, f, indent=1)
