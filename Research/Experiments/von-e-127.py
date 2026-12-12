"""VON-E-127 — does `Δc = −1` survive above rank 3?  Randomized sampling at ranks 4 and 5.

`VON-E-124` established `Δc = −1` on the COMPLETE population of rank ≤ 3 trees with branching ≤ 3 (205 rows).  That population
bound was recorded as a limitation.  Exhaustive enumeration above rank 3 is infeasible (the rank-4 layer is already millions of
trees), so this script SAMPLES: random trees of rank 4 and 5 with bounded branching, random lower-rank toggles within the closure.

A single row with Δc ≠ −1 refutes the conjecture; the absence of one raises the evidence but proves nothing.
"""
import json
import random
from functools import lru_cache

random.seed(20261210)


@lru_cache(None)
def height(t): return max([height(c) + 1 for c in t], default=0)
@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t: acc |= closure(c)
    return frozenset(acc)
@lru_cache(None)
def rebuild(a, b, t): return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if height(u) != height(v) and u not in v and v not in u)


def random_tree(rank, max_branch):
    """A random tree whose height is exactly `rank`, with at most `max_branch` children per node."""
    if rank == 0:
        return frozenset()
    k = random.randint(1, max_branch)
    return frozenset(random_tree(random.randint(0, rank - 1), max_branch) for _ in range(k))


rows = []
for rank in (4, 5):
    for _ in range(3000):
        t = random_tree(rank, 3)
        cl = sorted(closure(t), key=repr)
        if len(cl) < 3:
            continue
        for _ in range(4):
            a = random.choice(cl)
            b = random.choice(cl)
            if a in b or not height(a) < height(b):
                continue
            r = rebuild(a, b, t)
            rows.append({"rank": rank, "dc": c_of(r) - c_of(t), "nodes": len(cl)})

dist = {}
for r in rows:
    dist[str(r["dc"])] = dist.get(str(r["dc"]), 0) + 1
out = {
    "experiment": "VON-E-127",
    "sampling": "3000 random trees per rank (4, 5), branching <= 3, up to 4 random lower-rank toggles each",
    "rows": len(rows),
    "delta_c_distribution": dict(sorted(dist.items(), key=lambda kv: int(kv[0]))),
    "max_closure_size": max((r["nodes"] for r in rows), default=0),
    "verdict": "any key other than -1 in delta_c_distribution refutes the unit-step conjecture beyond rank 3",
}
print(json.dumps(out, indent=2)[:900])
open("von-e-127.json", "w").write(json.dumps(out, indent=2))
