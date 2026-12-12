"""VON-E-157 — targeted search for the det-2 pattern, WITH a transitivity check on every candidate.

`VON-E-155` accepted a candidate without verifying that the resulting membership table is transitively closed; `VON-E-156` showed that candidate is
not transitive, and the violation is exactly the predicted one (a container holding `{0}` must hold `0`).  This version:

  * requires the three rows to be nonempty and pairwise incomparable;
  * builds each container as the union of its two rows with ALL their members, then closes transitively;
  * rejects any candidate whose table is not transitively closed, or whose containers are not pairwise distinct;
  * reports the smallest witness found.
"""
import json
from itertools import combinations


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


def show(s):
    if not s: return "0"
    return "{" + ",".join(sorted(show(x) for x in s)) + "}"


def all_sets_upto(r):
    levels = {0: [frozenset()]}
    for k in range(1, r + 1):
        below = [s for j in range(k) for s in levels[j]]
        cur = []
        for m in range(0, 4):
            for combo in combinations(below, m):
                s = frozenset(combo)
                if rank(s) == k: cur.append(s)
        levels[k] = cur
    return [s for k in sorted(levels) for s in levels[k]]


def close_table(nodes):
    """Full transitive closure of the membership table over `nodes` (all hereditarily finite sets)."""
    m = {v: set(v) for v in nodes}
    changed = True
    while changed:
        changed = False
        for u in nodes:
            for v in list(m[u]):
                for w in m.get(v, ()):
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


nodes = all_sets_upto(3)
witness, tried, rejected = None, 0, 0
for r1, r2, r3 in combinations(nodes, 3):
    if not (r1 and r2 and r3): continue                       # rows must be nonempty
    if r1 in r2 or r2 in r1 or r1 in r3 or r3 in r1 or r2 in r3 or r3 in r2: continue
    tried += 1
    c1 = frozenset({r1, r2}) | r1 | r2
    c2 = frozenset({r2, r3}) | r2 | r3
    c3 = frozenset({r1, r3}) | r1 | r3
    if len({c1, c2, c3}) != 3: rejected += 1; continue
    universe = set()
    frontier = [r1, r2, r3, c1, c2, c3]
    while frontier:
        s = frontier.pop()
        if s in universe: continue
        universe.add(s); frontier.extend(s)
    universe = sorted(universe, key=lambda s: (rank(s), show(s)))
    pos = {s: i for i, s in enumerate(universe)}
    M = [[0]*len(universe) for _ in universe]
    for v in universe:
        for u in v: M[pos[u]][pos[v]] = 1
    # the table must be exactly the closure of membership (i.e. closed under transitivity)
    viol = any(M[i][j] and M[j][k] and not M[i][k]
               for i in range(len(universe)) for j in range(len(universe)) for k in range(len(universe)))
    if viol: rejected += 1; continue
    sub = [[M[pos[r]][pos[c]] for c in (c1, c2, c3)] for r in (r1, r2, r3)]
    d = det(sub)
    if abs(d) >= 2:
        witness = {"r1": show(r1), "r2": show(r2), "r3": show(r3),
                   "c1": show(c1), "c2": show(c2), "c3": show(c3),
                   "minor": sub, "det": d, "n_nodes": len(universe),
                   "universe": [show(s) for s in universe]}
        break

out = {"experiment": "VON-E-157", "triples_tried": tried, "rejected": rejected, "witness": witness,
       "verdict": "a transitively-closed witness refutes TU for closures; none means the constraints really do forbid it at this radius"}
print(json.dumps(out, indent=2)[:1200])
open("von-e-157.json", "w").write(json.dumps(out, indent=2))
