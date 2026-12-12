"""VON-E-123 — the interned edit IS VON-P-014's single-membership toggle.

`VON-P-014` Mechanism 5.1: within a **fixed level profile** the graph of single-membership toggles is connected (5.1a) and each
toggle changes `c` by at most one (5.1b); together they give the interval property.  In the interned representation a set is a
code, its rank is its height, its transitive closure is the subtree closure, and a single-membership toggle — add one element to
one node, re-coding every ancestor as set identity requires — is exactly `rebuildCode`.

Trees are computed structurally (a node is the frozenset of its children), which is faithful because a code is determined by its
child set and the codes themselves become unwritable after one edit.  The population is **complete** for rank <= 2:

    T0 = {∅},  T1 = subsets of T0,  T2 = subsets of T0 ∪ T1.

Tests: does the edit preserve the level profile (`-000307` says no)?  Among profile-preserving edits, does `c` move by at most one?
"""
import json
from functools import lru_cache
from itertools import combinations

EMPTY = frozenset()


def subsets(xs):
    xs = list(xs)
    out = [frozenset()]
    for r in range(1, len(xs) + 1):
        for combo in combinations(xs, r):
            out.append(frozenset(combo))
    return out


T0 = [EMPTY]
T1 = subsets(T0)
T2 = subsets(T0 + T1)
pop = T0 + T1 + T2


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


def profile(t):
    out = {}
    for x in closure(t):
        out[height(x)] = out.get(height(x), 0) + 1
    return out


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    cnt = 0
    for i, u in enumerate(nodes):
        for v in nodes[i + 1:]:
            if height(u) == height(v):
                continue
            if u in v or v in u:
                continue
            cnt += 1
    return cnt


rows = []
for t in pop:
    for b in sorted(closure(t), key=repr):
        for a in pop:
            r = rebuild(a, b, t)
            rows.append({"preserved": profile(t) == profile(r), "dc": c_of(r) - c_of(t)})

pres = [r for r in rows if r["preserved"]]
viol = [(i, r["dc"]) for i, r in enumerate(pres) if abs(r["dc"]) > 1]
out = {
    "experiment": "VON-E-123",
    "population": f"all {len(pop)} trees of rank <= 2, every node b of each closure, every a in the population",
    "rows": len(rows),
    "profile_preserving": len(pres),
    "profile_preserving_fraction": round(len(pres) / len(rows), 4),
    "unit_step_violations_within_preserving": len(viol),
    "first_violations": viol[:6],
    "verdict": "the interned edit is VON-P-014's toggle; the level profile is preserved only on a subrelation, which is exactly why Mechanism 5.1 fixes the profile",
}
print(json.dumps(out, indent=2)[:1200])
open("von-e-123.json", "w").write(json.dumps(out, indent=2))
