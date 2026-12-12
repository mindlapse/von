"""VON-E-134 — CORRECTED fibre test.  VON-E-131/-132 counted trees whose closure profile differs from the label.

The defect: enumerating a level assignment (c_0,...,c_R) yields candidate tops, but a node assigned at rank r need not be reachable from
the top, so `closure(top)` can be a strict subset.  Grouping by the LABEL therefore mixed different fibres.  Fix: keep only tops with
`profile(t) == pc` exactly.  Every count below is over true fibres.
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


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if rank_of(u) != rank_of(v) and u not in v and v not in u)


def profile(t):
    p = [0] * (rank_of(t) + 1)
    for x in closure(t): p[rank_of(x)] += 1
    return tuple(p)


def rebuild(a, b, t): return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


def nodes_by_rank(pool, r):
    pool = list(pool); out = []
    for k in range(1, len(pool) + 1):
        for c in combinations(pool, k):
            s = frozenset(c)
            if max(rank_of(x) for x in s) == r - 1: out.append(s)
    return out


def enumerate_profile(pc):
    results = []
    def rec(r, assigned, pool):
        if r == len(pc): results.append(list(assigned)); return
        if pc[r] == 0: rec(r + 1, assigned, pool); return
        for ch in combinations(nodes_by_rank(pool, r), pc[r]):
            rec(r + 1, assigned + list(ch), pool | frozenset(ch))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return results


def profiles(total):
    out = []
    def rec(parts, left, max_r):
        if left == 0:
            if len(parts) > 1: out.append(tuple(parts))
            return
        if len(parts) > max_r: return
        for x in range(0, left + 1): rec(parts + [x], left - x, max_r)
    for R in range(1, 6): rec([1], total - 1, R + 1)
    return [p for p in out if len(p) <= 6]


fibres, gap_fibres, jump, no_connect, tot_tog = 0, [], [], [], 0
sizes = []
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc:
                    tops.add(x)
        if not tops: continue
        fibres += 1
        sizes.append(len(tops))
        vals = {t: c_of(t) for t in tops}
        v = sorted(set(vals.values()))
        gaps = sorted(set(range(v[0], v[-1] + 1)) - set(v))
        if gaps: gap_fibres.append({"profile": list(pc), "gaps": gaps, "n": len(tops)})
        adj = {t: set() for t in tops}
        for t in tops:
            cl = list(closure(t))
            for a in cl:
                for b in cl:
                    if a in b or not rank_of(a) < rank_of(b): continue
                    r = rebuild(a, b, t)
                    if r == t or r not in tops or profile(r) != pc: continue
                    tot_tog += 1
                    d = vals[r] - vals[t]
                    if abs(d) > 1: jump.append({"profile": list(pc), "dc": d})
                    if d == 1: adj[t].add(r); adj[r].add(t)
        lo = min(tops, key=lambda t: vals[t]); hi = max(tops, key=lambda t: vals[t])
        if vals[hi] > vals[lo]:
            seen, q = {lo}, deque([lo])
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if w not in seen: seen.add(w); q.append(w)
            if hi not in seen: no_connect.append({"profile": list(pc), "lo": vals[lo], "hi": vals[hi], "reach": len(seen), "fibre": len(tops)})

out = {"experiment": "VON-E-134", "true_fibres": fibres, "structures": sum(sizes), "largest_fibre": max(sizes or [0]),
       "fibres_with_gaps": len(gap_fibres), "gap_examples": gap_fibres[:3],
       "fibre_preserving_toggles": tot_tog, "toggles_jumping_gt_1": len(jump), "jump_examples": jump[:3],
       "fibres_where_unit_steps_miss_max": len(no_connect), "disconnect_examples": no_connect[:2]}
print(json.dumps(out, indent=2)[:1500])
open("von-e-134.json", "w").write(json.dumps(out, indent=2))
