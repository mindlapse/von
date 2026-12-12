#!/usr/bin/env python3
"""VON-E-101 -- why are (1,1),(1,5),(5,1),(5,5) unrealisable between level pairs (0,3) and (1,3)?

Levels 0 and 1 have one vertex each (empty set, and {empty}), so
    d_{0,3} = #{v in L3 : empty not in v},      d_{1,3} = #{v in L3 : {empty} not in v}.
This dumps, for the witness profile, each level-3 vertex with its two membership flags and the resulting pair.
"""
import json
from itertools import combinations
from collections import defaultdict, Counter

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

target = ((0, 1), (1, 1), (2, 2), (3, 6), (4, 1))
pairs = Counter(); flags = Counter(); sizes = Counter()
examples = defaultdict(list)
for x in all_sets_below_rank(5):
    A = list(tc(x)); lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    if tuple((k, len(lev[k])) for k in sorted(lev)) != target: continue
    L3 = lev[3]
    empt = frozenset(); one = frozenset({empt})
    d0 = sum(1 for v in L3 if empt not in v)
    d1 = sum(1 for v in L3 if one not in v)
    pairs[(d0, d1)] += 1
    # per-vertex flags: does v contain empty / {empty}
    sig = tuple(sorted((empt in v, one in v) for v in L3))
    flags[(empt in x, one in x)] += 1
    if len(examples[(d0, d1)]) < 2:
        examples[(d0, d1)].append({"has_empty": empt in x, "has_one": one in x,
                                   "v_contains_empty": sum(1 for v in L3 if empt in v),
                                   "v_contains_one": sum(1 for v in L3 if one in v)})
out = {"realised_pairs": sorted(pairs.items()), "n_sets": sum(pairs.values()),
       "missing_from_box": sorted({(a, b) for a in range(7) for b in range(7)} - set(pairs)),
       "examples": {f"{k[0]},{k[1]}": v for k, v in sorted(examples.items())[:8]}}
print(json.dumps(out, indent=1)[:1600])
with open("Research/Experiments/von-e-101.json", "w") as f: json.dump(out, f, indent=1)
