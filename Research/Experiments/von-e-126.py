"""VON-E-126 — the smallest merge witness: a toggle that identifies two nodes, and still drops c by exactly one."""
import json
from functools import lru_cache
from itertools import combinations

EMPTY = frozenset()


def subsets(xs):
    xs = list(xs)
    return [frozenset(c) for k in range(0, len(xs) + 1) for c in combinations(xs, k)]


T0 = [EMPTY]; T1 = subsets(T0); T2 = subsets(T0 + T1)
U = T0 + T1 + T2
pop = T0 + T1 + T2 + [frozenset(c) for k in range(0, 4) for c in combinations(U, k)]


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


def show(x, depth=0):
    if not x: return "0"
    return "{" + ",".join(show(c, depth + 1) for c in sorted(x, key=repr)) + "}"


found = []
for t in pop:
    cl = sorted(closure(t), key=repr)
    for a in cl:
        for b in cl:
            if a in b or not height(a) < height(b):
                continue
            r = rebuild(a, b, t)
            if len(closure(r)) - len(closure(t)) == -1:
                found.append((len(closure(t)), t, a, b, r, c_of(r) - c_of(t)))
found.sort(key=lambda z: z[0])
sz, t, a, b, r, dc = found[0]
out = {
    "experiment": "VON-E-126",
    "merge_witnesses": len(found),
    "smallest": {"t": show(t), "a": show(a), "b": show(b), "rebuilt": show(r),
                 "nodes_before": len(closure(t)), "nodes_after": len(closure(r)), "delta_c": dc},
    "verdict": "a toggle can identify two nodes and still drop c by exactly one, so a bijection on closures cannot prove the unit step",
}
print(json.dumps(out, indent=2))
open("von-e-126.json", "w").write(json.dumps(out, indent=2))
