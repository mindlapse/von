"""VON-E-155 — a targeted construction for the det-2 pattern on a CLOSURE.

Reasoning that narrows the search (from VON-E-154): with rows r1,r2,r3 and containers c1 contains {r1,r2}, c2 contains {r2,r3}, c3 contains {r1,r3},
transitivity forces members(r_i) into every container holding r_i.  The pattern's three required zeros therefore hold iff the three rows are
PAIRWISE INCOMPARABLE and their member sets avoid each other.  So build exactly that:

    r1, r2, r3  pairwise incomparable, distinct member sets
    c1 = {r1, r2} u members(r1) u members(r2)
    c2 = {r2, r3} u members(r2) u members(r3)
    c3 = {r1, r3} u members(r1) u members(r3)

then check the minor.  All sets are hereditarily finite frozensets, so extensionality is automatic; the only question is whether the c's stay
distinct and whether transitivity adds a forbidden membership.
"""
import json
from itertools import combinations, chain


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


def all_sets_upto(r, universe=None):
    """All hereditarily finite sets of rank <= r, built level by level."""
    levels = {0: [frozenset()]}
    for k in range(1, r + 1):
        below = [s for j in range(k) for s in levels[j]]
        cur = []
        for m in range(0, 4):
            for combo in combinations(below, m):
                s = frozenset(combo)
                if rank(s) == k:
                    cur.append(s)
        levels[k] = cur
    return list(chain(*levels.values()))


def close(members):
    """Transitive closure of a membership dict {node: frozenset members}."""
    changed = True
    m = {k: set(v) for k, v in members.items()}
    while changed:
        changed = False
        for u in list(m):
            for v in list(m[u]):
                if v in m:
                    for w in m[v]:
                        if w not in m[u]:
                            m[u].add(w); changed = True
    return {k: frozenset(v) for k, v in m.items()}


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def show(s):
    if not s: return "0"
    return "{" + ",".join(sorted(show(x) for x in s)) + "}"


nodes = all_sets_upto(3)
print("sets of rank <= 3:", len(nodes))
best = None
tried = 0
for r1, r2, r3 in combinations(nodes, 3):
    if r1 in r2 or r2 in r1 or r1 in r3 or r3 in r1 or r2 in r3 or r3 in r2:
        continue
    tried += 1
    c1 = frozenset({r1, r2} | members_of(r1) if False else {r1, r2}) | r1 | r2
    c2 = frozenset({r2, r3}) | r2 | r3
    c3 = frozenset({r1, r3}) | r1 | r3
    if len({c1, c2, c3}) != 3: continue
    idx = {s: i for i, s in enumerate([r1, r2, r3, c1, c2, c3])}
    # full closure over all nodes reachable
    universe = set()
    frontier = [r1, r2, r3, c1, c2, c3]
    while frontier:
        s = frontier.pop()
        if s in universe: continue
        universe.add(s)
        frontier.extend(s)
    universe = sorted(universe, key=lambda s: (rank(s), show(s)))
    pos = {s: i for i, s in enumerate(universe)}
    M = [[0]*len(universe) for _ in universe]
    for v in universe:
        for u in v:
            M[pos[u]][pos[v]] = 1
    sub = [[M[pos[r]][pos[c]] for c in (c1, c2, c3)] for r in (r1, r2, r3)]
    d = det(sub)
    if abs(d) >= 2 and best is None:
        best = {"r1": show(r1), "r2": show(r2), "r3": show(r3),
                "c1": show(c1), "c2": show(c2), "c3": show(c3),
                "minor": sub, "det": d, "universe": [show(s) for s in universe]}
        break

out = {"experiment": "VON-E-155", "triples_tried": tried, "witness": best,
       "verdict": "a witness refutes total unimodularity for closures" if best else "no witness among these triples"}
print(json.dumps(out, indent=2)[:1500])
open("von-e-155.json", "w").write(json.dumps(out, indent=2))
