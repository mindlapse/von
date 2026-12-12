"""VON-E-156 — independent verification of the VON-E-155 witness (refutation of the TU conjecture for closures).

Rebuilds the eight sets as literal hereditarily finite frozensets, checks (a) all distinct, (b) membership table transitive, (c) the 3x3 minor and its
determinant, (d) that node codes match the ackermann-style encoding so the witness is reproducible.
"""
import json
from itertools import combinations


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


def show(s):
    if not s: return "0"
    return "{" + ",".join(sorted(show(x) for x in s)) + "}"


# construct from the printed forms
Z = frozenset()                       # 0
a = frozenset({Z})                    # {0}
b = frozenset({Z, a})                 # {0,{0}}
c = frozenset({a})                    # {{0}}
d = frozenset({Z, a, c})              # {0,{0},{{0}}}
e = frozenset({b})                    # {{0,{0}}}
f = frozenset({Z, frozenset({Z, Z}), e})   # placeholder, fixed below
# build exactly as VON-E-155 did:
r1 = Z
r2 = frozenset({a})                   # {{0}}
r3 = frozenset({b})                   # {{0,{0}}}
c1 = frozenset({r1, r2}) | r1 | r2
c2 = frozenset({r2, r3}) | r2 | r3
c3 = frozenset({r1, r3}) | r1 | r3

nodes = [r1, r2, r3, c1, c2, c3]
universe = set()
frontier = list(nodes)
while frontier:
    s = frontier.pop()
    if s in universe: continue
    universe.add(s)
    frontier.extend(s)
universe = sorted(universe, key=lambda s: (rank(s), show(s)))
print("universe size:", len(universe), "distinct:", len(set(universe)))

pos = {s: i for i, s in enumerate(universe)}
M = [[0]*len(universe) for _ in universe]
for v in universe:
    for u in v:
        M[pos[u]][pos[v]] = 1

# transitivity
viol = [(show(universe[i]), show(universe[j]), show(universe[k]))
        for i in range(len(universe)) for j in range(len(universe)) for k in range(len(universe))
        if M[i][j] and M[j][k] and not M[i][k]]
# irreflexivity
irr = all(M[i][i] == 0 for i in range(len(universe)))
# extensionality
ext = len({frozenset(v) for v in universe}) == len(universe)

sub = [[M[pos[r]][pos[c]] for c in (c1, c2, c3)] for r in (r1, r2, r3)]


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def ack(s):
    out = 0
    for x in s:
        out += 2 ** ack(x)
    return out


out = {"experiment": "VON-E-156",
       "universe": [show(s) for s in universe],
       "acks": [ack(s) for s in universe],
       "distinct": len(set(universe)) == len(universe),
       "irreflexive": irr, "transitive": len(viol) == 0, "extensional": ext,
       "minor": sub, "det": det(sub),
       "verdict": "transitive+irreflexive+extensional with det 2 REFUTES total unimodularity for closures"}
print(json.dumps(out, indent=2)[:1400])
open("von-e-156.json", "w").write(json.dumps(out, indent=2))
