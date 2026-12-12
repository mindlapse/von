"""VON-E-136 — do MEMBER SWAPS connect a fibre's E-levels?

`VON-C-000323` reduced contiguity of `c` in a fibre to contiguity of achievable `E`.  Toggles do not walk the fibre (`-000322`).  This tests
the natural alternative move: replace a member `u` of a node `v` by another node `u'` of the SAME rank (`u' ∉ v`), provided the profile is
preserved.  Because `rank u' = rank u` such a swap cannot change any level count, but it can orphan `u`, so the profile check is essential.

Reported: how many fibre E-extremes are joined by unit-E steps using (a) swaps only, (b) swaps + toggles.
"""
import json
from itertools import combinations
from collections import deque
from functools import lru_cache


@lru_cache(None)
def rank_of(t): return 0 if not t else max(rank_of(c) for c in t) + 1
@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t: acc |= closure(c)
    return frozenset(acc)


def profile(t):
    p = [0] * (rank_of(t) + 1)
    for x in closure(t): p[rank_of(x)] += 1
    return tuple(p)


def E_of(t): return sum(len(v) for v in closure(t))


def rebuild(a, b, t): return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


def swap(v, u, u2, t):
    """In tree t, replace member u of node v by u2 (same rank), recursively."""
    if t == v:
        return (t - {u}) | {u2}
    return frozenset(swap(v, u, u2, c) for c in t)


def nodes_by_rank(pool, r):
    pool = list(pool); out = []
    for k in range(1, len(pool) + 1):
        for ch in combinations(pool, k):
            s = frozenset(ch)
            if max(rank_of(x) for x in s) == r - 1: out.append(s)
    return out


def enumerate_profile(pc):
    out = []
    def rec(r, assigned, pool):
        if r == len(pc): out.append(list(assigned)); return
        if pc[r] == 0: rec(r + 1, assigned, pool); return
        for ch in combinations(nodes_by_rank(pool, r), pc[r]):
            rec(r + 1, assigned + list(ch), pool | frozenset(ch))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return out


def profiles(total):
    o = []
    def rec(parts, left, max_r):
        if left == 0:
            if len(parts) > 1: o.append(tuple(parts))
            return
        if len(parts) > max_r: return
        for x in range(0, left + 1): rec(parts + [x], left - x, max_r)
    for R in range(1, 6): rec([1], total - 1, R + 1)
    return [p for p in o if len(p) <= 6]


def reachable(lo, adj):
    seen, q = {lo}, deque([lo])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in seen: seen.add(w); q.append(w)
    return seen


swaps_only, both, fibres = 0, 0, 0
rows = []
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc: tops.add(x)
        if len(tops) < 2: continue
        fibres += 1
        E = {t: E_of(t) for t in tops}
        adjS = {t: set() for t in tops}
        adjB = {t: set() for t in tops}
        for t in tops:
            cl = list(closure(t))
            # swaps
            for v in cl:
                for u in list(v):
                    for u2 in cl:
                        if u2 in v or rank_of(u2) != rank_of(u): continue
                        r = swap(v, u, u2, t)
                        if r == t or r not in tops or profile(r) != pc: continue
                        if abs(E[r] - E[t]) == 1:
                            adjS[t].add(r); adjS[r].add(t)
                        adjB[t].add(r); adjB[r].add(t)
            # toggles (unit E only)
            for a in cl:
                for b in cl:
                    if a in b or not rank_of(a) < rank_of(b): continue
                    r = rebuild(a, b, t)
                    if r == t or r not in tops or profile(r) != pc: continue
                    if abs(E[r] - E[t]) == 1:
                        adjB[t].add(r); adjB[r].add(t)
        lo = min(tops, key=lambda t: E[t]); hi = max(tops, key=lambda t: E[t])
        if E[hi] > E[lo]:
            okS = hi in reachable(lo, adjS)
            okB = hi in reachable(lo, adjB)
            swaps_only += okS; both += okB
            rows.append({"profile": list(pc), "fibre": len(tops), "E_lo": E[lo], "E_hi": E[hi],
                         "swap_connects": okS, "swap_or_toggle_connects": okB})

out = {"experiment": "VON-E-136", "fibres_with_E_range": len(rows),
       "swap_unit_steps_connect_extremes": swaps_only,
       "swap_or_toggle_connects": both,
       "failures": [r for r in rows if not r["swap_or_toggle_connects"]][:5],
       "verdict": "if swap_or_toggle_connects == fibres_with_E_range, contiguity has a mechanism"}
print(json.dumps(out, indent=2)[:1200])
open("von-e-136.json", "w").write(json.dumps(out, indent=2))
