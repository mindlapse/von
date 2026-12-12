#!/usr/bin/env python3
"""VON-E-095 -- how far do the extremes of sum d_{a,b} fall short of the independent bounds?

For each profile: m- = sum of marginal minima, M+ = sum of marginal maxima, and the realised min/max of the total.
deficit_low = realised_min - m-  (>=0),  deficit_high = M+ - realised_max  (>=0).
VON-C-000235 saw boundary-only failure; this measures whether each deficit is bounded (a clean invariant) or unbounded.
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

groups = defaultdict(list)
for x in all_sets_below_rank(5):
    A = list(tc(x)); lev = defaultdict(list)
    for v in A: lev[rank(v)].append(v)
    ks = sorted(lev); d = {}
    for a, b in combinations(ks, 2):
        d[(a, b)] = sum(1 for u in lev[a] for v in lev[b] if not (u in v) and not (v in u))
    groups[(tuple((k, len(lev[k])) for k in ks), len(A))].append(d)

rows = []
for key, rs in sorted(groups.items()):
    if len(rs) < 2: continue
    keys = sorted(rs[0])
    tot = sorted({sum(r[k] for k in keys) for r in rs})
    mlo = sum(min(r[k] for r in rs) for k in keys)
    mhi = sum(max(r[k] for r in rs) for k in keys)
    rows.append({"profile": [list(p) for p in key[0]], "sets": len(rs), "tot_min": tot[0], "tot_max": tot[-1],
                 "indep_min": mlo, "indep_max": mhi, "deficit_low": tot[0] - mlo, "deficit_high": mhi - tot[-1],
                 "gapless": tot == list(range(tot[0], tot[-1] + 1))})
rep = {"groups": len(rows),
       "deficit_low": dict(Counter(r["deficit_low"] for r in rows)),
       "deficit_high": dict(Counter(r["deficit_high"] for r in rows)),
       "both_ends_ok": sum(1 for r in rows if r["deficit_low"] == 0 and r["deficit_high"] == 0),
       "gapless": sum(1 for r in rows if r["gapless"]),
       "max_deficit": max(max(r["deficit_low"], r["deficit_high"]) for r in rows),
       "rows": rows}
print(json.dumps({k: v for k, v in rep.items() if k != "rows"}, indent=1)[:900])
print(json.dumps(rep["rows"][:3], indent=1)[:700])
with open("Research/Experiments/von-e-095.json", "w") as f: json.dump(rep, f, indent=1)
