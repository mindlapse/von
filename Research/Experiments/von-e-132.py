"""VON-E-132 — restricted to fibre-preserving toggles, is the step still at most one?  And is the fibre connected by them?

`VON-C-000320` refuted (5.1b) for arbitrary lower-rank toggles.  But the paper's mechanism only ever uses toggles that STAY inside the
level profile (§11 already established that restriction is necessary).  Two questions, on every complete small fibre:

  Q1  among fibre-preserving toggles, does |Δc| ever exceed 1?
  Q2  is the fibre connected by fibre-preserving toggles, and if so, does `c` attain every intermediate value along unit steps?

If Q1 = no and Q2 = yes on every fibre, the mechanism is repaired in exactly the form the paper needs.
"""
import json
from itertools import combinations
from collections import deque
from functools import lru_cache


@lru_cache(None)
def rank_of(t):
    return 0 if not t else max(rank_of(c) for c in t) + 1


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


def rebuild(a, b, t):
    return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


def nodes_by_rank(pool, r):
    pool = list(pool); out = []
    for k in range(1, len(pool) + 1):
        for c in combinations(pool, k):
            s = frozenset(c)
            if max(rank_of(x) for x in s) == r - 1: out.append(s)
    return out


def enumerate_profile(profile_counts, limit=300000):
    results = []
    def rec(r, assigned, pool):
        if len(results) > limit: return
        if r == len(profile_counts):
            results.append(list(assigned)); return
        need = profile_counts[r]
        if need == 0: rec(r + 1, assigned, pool); return
        for choice in combinations(nodes_by_rank(pool, r), need):
            rec(r + 1, assigned + list(choice), pool | frozenset(choice))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return results


def profile_counts(total):
    out = []
    def rec(parts, left, max_r):
        if left == 0:
            if len(parts) > 1: out.append(tuple(parts))
            return
        if len(parts) > max_r: return
        for x in range(0, left + 1): rec(parts + [x], left - x, max_r)
    for R in range(1, 6): rec([1], total - 1, R + 1)
    return [p for p in out if len(p) <= 6]


worst_step, disconnected, checked_fibres, total_toggles, jumped = 0, [], 0, 0, []
for total in range(2, 8):
    for pc in profile_counts(total):
        trees = enumerate_profile(pc)
        tops = {x for res in trees for x in res if rank_of(x) == len(pc) - 1}
        if len(tops) < 2: continue
        checked_fibres += 1
        vals = {t: c_of(t) for t in tops}
        # fibre-preserving toggles among these tops
        adj = {t: set() for t in tops}
        for t in tops:
            cl = list(closure(t))
            for a in cl:
                for b in cl:
                    if a in b or not rank_of(a) < rank_of(b): continue
                    r = rebuild(a, b, t)
                    if r in tops and r != t:
                        total_toggles += 1
                        d = vals[r] - vals[t]
                        if abs(d) > 1: jumped.append({"profile": list(pc), "dc": d})
                        if d == 1: adj[t].add(r); adj[r].add(t)
        # connectivity by unit steps from a min-c tree to a max-c tree
        lo = min(tops, key=lambda t: vals[t]); hi = max(tops, key=lambda t: vals[t])
        seen, q = {lo}, deque([lo])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in seen: seen.add(v); q.append(v)
        if hi not in seen and vals[hi] > vals[lo]:
            disconnected.append({"profile": list(pc), "lo": vals[lo], "hi": vals[hi], "reach": len(seen), "fibre": len(tops)})

out = {"experiment": "VON-E-132", "fibres_checked": checked_fibres,
       "fibre_preserving_toggles": total_toggles,
       "toggles_with_jump_gt_1": len(jumped), "jump_examples": jumped[:3],
       "fibres_where_unit_steps_miss_the_max": len(disconnected), "disconnected_examples": disconnected[:3],
       "verdict": "Q1 answered by toggles_with_jump_gt_1; Q2 by fibres_where_unit_steps_miss_the_max"}
print(json.dumps(out, indent=2)[:1400])
open("von-e-132.json", "w").write(json.dumps(out, indent=2))
