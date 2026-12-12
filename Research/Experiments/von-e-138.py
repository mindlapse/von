"""VON-E-138 — can the range of c on a fibre be read off the closure size N alone?

If yes, fibres with equal N have equal ranges.  `VON-E-137` already refuted the two closed formulas; this tests the weaker statement, which is
what a formula in N would have to satisfy.
"""
import json
from itertools import combinations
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


byN = {}
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc: tops.add(x)
        if not tops: continue
        vals = sorted({c_of(t) for t in tops})
        byN.setdefault(sum(pc), []).append({"profile": list(pc), "c_lo": vals[0], "c_hi": vals[-1]})

splits = []
for N, rows in byN.items():
    lo = {r["c_lo"] for r in rows}; hi = {r["c_hi"] for r in rows}
    if len(lo) > 1 or len(hi) > 1:
        splits.append({"N": N, "ranges": [[r["profile"], r["c_lo"], r["c_hi"]] for r in rows]})

out = {"experiment": "VON-E-138", "groups": len(byN), "groups_with_nontrivial_spread": len(splits),
       "examples": splits[:3],
       "verdict": "a group with two different ranges refutes any formula for the range in N alone"}
print(json.dumps(out, indent=2)[:1300])
open("von-e-138.json", "w").write(json.dumps(out, indent=2))
