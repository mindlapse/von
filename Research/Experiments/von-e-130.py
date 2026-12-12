"""VON-E-130 — exhaustive enumeration of a level profile: is the interval property exact there?

`VON-E-129` sampled and found five profiles with gaps, but its groups were small.  This enumerates a profile **exhaustively**: a node of
rank r is exactly a set of nodes of rank < r containing at least one of rank r-1, so fixing the level counts fixes a finite search.

The pool of already-assigned nodes must be carried **per branch**; unioning it across branches over-generates wildly (first attempt).
"""
import json
import sys
from itertools import combinations
from functools import lru_cache


@lru_cache(None)
def rank_of(t):
    return 0 if not t else max(rank_of(c) for c in t) + 1


def nodes_by_rank(pool, r):
    pool = list(pool)
    out = []
    for k in range(1, len(pool) + 1):
        for c in combinations(pool, k):
            s = frozenset(c)
            if max(rank_of(x) for x in s) == r - 1:
                out.append(s)
    return out


def enumerate_profile(profile, limit=200000):
    results = []

    def rec(r, assigned, pool):
        if len(results) > limit:
            return
        if r == len(profile):
            results.append(list(assigned))
            return
        need = profile[r]
        if need == 0:
            rec(r + 1, assigned, pool)
            return
        for choice in combinations(nodes_by_rank(pool, r), need):
            rec(r + 1, assigned + list(choice), pool | frozenset(choice))

    rec(1, [frozenset()], frozenset([frozenset()]))
    return results


def closure(t):
    acc = {t}
    for c in t: acc |= closure(c)
    return frozenset(acc)


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if rank_of(u) != rank_of(v) and u not in v and v not in u)


report = {}
for prof in [(1, 1, 1, 1, 2, 1), (1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 2, 1)]:
    trees = enumerate_profile(prof)
    tops = {x for res in trees for x in res if rank_of(x) == len(prof) - 1}
    vals = sorted({c_of(t) for t in tops})
    gaps = sorted(set(range(min(vals), max(vals) + 1)) - set(vals)) if vals else []
    report[str(prof)] = {"structures": len(tops), "c_values": vals, "gaps": gaps}
    print(prof, len(tops), "gaps:", gaps, flush=True)

out = {"experiment": "VON-E-130", "profiles": report,
       "verdict": "empty gaps for an exhaustively enumerated profile confirm the interval property there; nonempty refutes it"}
open("von-e-130.json", "w").write(json.dumps(out, indent=2))
