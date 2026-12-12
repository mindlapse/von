"""VON-E-128 — smallest witness to the failure of the unit step, and whether merges explain it."""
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
    if rank == 0: return frozenset()
    k = random.randint(1, max_branch)
    return frozenset(random_tree(random.randint(0, rank - 1), max_branch) for _ in range(k))


def show(x):
    return "0" if not x else "{" + ",".join(show(c) for c in sorted(x, key=repr)) + "}"


found = []
for rank in (4, 5):
    for _ in range(4000):
        t = random_tree(rank, 3)
        cl = sorted(closure(t), key=repr)
        for _ in range(4):
            a, b = random.choice(cl), random.choice(cl)
            if a in b or not height(a) < height(b):
                continue
            r = rebuild(a, b, t)
            dc = c_of(r) - c_of(t)
            if dc != -1:
                found.append({"t": show(t), "a": show(a), "b": show(b), "rebuilt": show(r), "dc": dc,
                              "nodes_before": len(closure(t)), "nodes_after": len(closure(r))})
found.sort(key=lambda f: f["nodes_before"])
out = {
    "experiment": "VON-E-128",
    "counterexamples": len(found),
    "smallest_by_nodes": found[:3],
    "all_merges": all(f["nodes_after"] < f["nodes_before"] for f in found),
    "dc_values": sorted({f["dc"] for f in found}),
}
print(json.dumps(out, indent=2)[:1500])
open("von-e-128.json", "w").write(json.dumps(out, indent=2))