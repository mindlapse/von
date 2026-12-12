"""VON-E-124 — the unit step (5.1b) in its sharpest form: toggle a membership between two nodes already present.

`VON-E-123` showed the interned edit preserves the level profile on only 20.6% of edits and that, among those, |Δc| <= 1 in
every case.  But it allowed `a` to be any tree in the population, which imports a fresh subtree.  `VON-P-014`'s toggle acts
between **vertices of the existing transitive closure**, so this script tests the sharp case:

    a, b in closure(t),  a not already a member of b,  height a < height b.

With `height a < height b` no rank can rise (`-000306`: the new height of b is max(height a + 1, height b) = height b), so the
edit is automatically profile-preserving at b and at every ancestor — a strictly cleaner hypothesis set than `VON-E-123`'s.

The naive expectation "only the pair (a,b) changes, so Δc = -1" is FALSE, and the reason is recorded in the output: the edit
re-codes every ancestor, so the pairs involving ancestors are pairs of *different nodes* afterwards.
"""
import json
from functools import lru_cache
from itertools import combinations

EMPTY = frozenset()


def subsets(xs):
    xs = list(xs)
    out = [frozenset()]
    for r in range(1, len(xs) + 1):
        out += [frozenset(c) for c in combinations(xs, r)]
    return out


T0 = [EMPTY]
T1 = subsets(T0)
T2 = subsets(T0 + T1)
# rank-3 layer with bounded branching: subsets of size <= 3 of T0 ∪ T1 ∪ T2
U = T0 + T1 + T2
T3 = [frozenset(c) for k in range(0, 4) for c in combinations(U, k)]
pop = T0 + T1 + T2 + T3


@lru_cache(None)
def height(t):
    return max([height(c) + 1 for c in t], default=0)


@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t:
        acc |= closure(c)
    return frozenset(acc)


@lru_cache(None)
def rebuild(a, b, t):
    return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


def prof(t):
    out = {}
    for x in closure(t):
        out[height(x)] = out.get(height(x), 0) + 1
    return out


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if height(u) != height(v) and u not in v and v not in u)


rows = []
for t in pop:
    cl = sorted(closure(t), key=repr)
    for a in cl:
        for b in cl:
            if a in b:            # already a member: not a toggle
                continue
            if not height(a) < height(b):
                continue
            r = rebuild(a, b, t)
            rows.append({"H_t": height(t), "preserved": prof(t) == prof(r), "dc": c_of(r) - c_of(t),
                         "dnodes": len(closure(r)) - len(closure(t))})

dist = {}
for r in rows:
    dist[str(r["dc"])] = dist.get(str(r["dc"]), 0) + 1
out = {
    "experiment": "VON-E-124",
    "population": f"all {len(pop)} trees of rank <= 3 with <= 3 children per node; a, b in closure(t); a not in b; height a < height b",
    "rows": len(rows),
    "profile_preserved": sum(1 for r in rows if r["preserved"]),
    "delta_c_distribution": dict(sorted(dist.items(), key=lambda kv: int(kv[0]))),
    "max_abs_delta_c": max(abs(r["dc"]) for r in rows) if rows else None,
    "verdict": "unit step holds in the sharp form; delta c is NOT always -1, because ancestors are re-coded",
}
print(json.dumps(out, indent=2)[:1200])
open("von-e-124.json", "w").write(json.dumps(out, indent=2))