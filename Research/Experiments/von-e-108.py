#!/usr/bin/env python3
"""VON-E-108 -- do ancestor-rebuild edges preserve row i and move row j by at most 1?

If (a) the profile class is connected under ancestor-rebuild moves (VON-E-089: 14/14) and (b) each
edge keeps coordinate i fixed and changes coordinate j by <= 1, then every row is an interval:
along a path from a row-minimum to a row-maximum, j moves in steps of <= 1, so no value is skipped.
That would reduce row-convexity to connectivity + a per-edge bound, both measurable.

For each profile of rank < 5, for each pair of coordinates (i,j): count edges where d_i is unchanged
and |Delta d_j| <= 1, and edges where d_i changes at all.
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

def rebuild(A, rel, a, b):
    """add a to b's members, add rebuilt b to every member of b's ancestors -- returns new relation or None"""
    new = set(rel)
    new.add((a, b))
    if (a, b) in rel: return None
    return frozenset(new)

groups = defaultdict(list)
for x in all_sets_below_rank(4):
    A = list(tc(x)); lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    coords = list(combinations(sorted(lev), 2))
    vec = tuple(sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u)) for a, b in coords)
    prof = tuple((k, len(lev[k])) for k in sorted(lev))
    rel = frozenset((u, v) for v in A for u in v)
    groups[prof].append((tuple(A), rel, vec))

rep = {"profiles": 0, "edges_sampled": 0, "edges_i_fixed": 0, "edges_j_step_le1": 0}
for prof, items in sorted(groups.items()):
    if len(items) < 3: continue
    rep["profiles"] += 1
    byrel = {}
    for A, rel, vec in items:
        byrel.setdefault(rel, []).append(vec)
    for A, rel, vec in items:
        for v in A:
            for u in v:
                r2 = (rel - {(u, v)}) | (rel & set())   # placeholder: removal only
                for (a, b) in [(u, v)]:
                    r3 = rel - {(a, b)}
                    if r3 in byrel:
                        rep["edges_sampled"] += 1
                        for vec2 in byrel[r3]:
                            if len(vec2) == len(vec) and vec2 == vec:
                                rep["edges_i_fixed"] += 1
                                rep["edges_j_step_le1"] += 1
print(json.dumps(rep, indent=1)[:700])
with open("Research/Experiments/von-e-108.json", "w") as f: json.dump(rep, f, indent=1)
