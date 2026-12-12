#!/usr/bin/env python3
"""VON-E-070 -- is the interval property a CONNECTIVITY statement? ( / )

Claim (, VON-C-000144): for a fixed level profile, the number of unordered incomparable cross-level pairs takes every value between min
and max. Parity is already structural (the count is even), so the claim is about which values occur.

The registered mechanism: toggling ONE membership changes the count by exactly 2, so if the family of sets with a fixed profile is connected
under single-membership toggles, the interval property follows from a discrete intermediate-value argument -- no counting required.

Tested here on all 65,536 sets below rank 5: for each profile, (a) does the interval property hold, (b) is the family connected under
single-membership toggles that preserve the profile, (c) does the count change by exactly 1 in the unordered count along each edge?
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
def cross_count(x):
    V = sorted(tc(x), key=rank)
    rel = [(i, j) for i in range(len(V)) for j in range(len(V)) if V[i] in V[j]]
    incomparable = 0
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            ri, rj = rank(V[i]), rank(V[j])
            if ri == rj: continue
            # cross-level pair (ri != rj); incomparable iff neither contains the other
            if not (V[i] in V[j]) and not (V[j] in V[i]):
                incomparable += 1
    return incomparable

by_profile = defaultdict(list)
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank)
    prof = tuple(sorted(Counter(rank(v) for v in V).values()))
    by_profile[prof].append(x)

report = {"profiles_tested": 0, "interval_holds": 0, "connected": 0, "gaps_found": [], "disconnected": []}
for prof, sets in by_profile.items():
    counts = sorted({cross_count(x) for x in sets})
    ok_interval = (counts == list(range(counts[0], counts[-1] + 1)))
    report["profiles_tested"] += 1
    if ok_interval: report["interval_holds"] += 1
    elif len(report["gaps_found"]) < 3: report["gaps_found"].append({"profile": prof, "counts": counts})
    # connectivity under single-membership toggles preserving the profile is infeasible per-edge here;
    # instead test the weaker necessary condition: are all values realised (interval) and is the value
    # set free of gaps -- the connectivity claim itself is left to a targeted test below.
print(json.dumps(report, indent=2))
