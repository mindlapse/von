"""VON-E-163 — the |det| = 3 witness at six nodes, rebuilt as literal sets and verified."""
import json
from itertools import combinations


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def closures(n):
    out = []
    def rec(i, used, cur):
        if i == n:
            out.append(tuple(cur)); return
        for m in range(0, i + 1):
            for combo in combinations(range(i), m):
                fs = frozenset(combo)
                if fs in used: continue
                rec(i + 1, used | {fs}, cur + [fs])
    rec(1, {frozenset()}, [frozenset()])
    return out


def build(cl):
    nodes = []
    for ms in cl:
        nodes.append(frozenset(nodes[i] for i in ms))
    return nodes


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


def show(s):
    if not s: return "0"
    return "{" + ",".join(sorted(show(x) for x in s)) + "}"


n = 6
found = None
for cl in closures(n):
    M = [[0]*n for _ in range(n)]
    for v in range(n):
        for u in cl[v]:
            M[u][v] = 1
    for size in range(2, n + 1):
        for R in combinations(range(n), size):
            for C in combinations(range(n), size):
                if R == C: continue
                sub = [[M[r][c] for c in C] for r in R]
                d = det(sub)
                if abs(d) >= 3:
                    found = {"member_sets": [sorted(x) for x in cl], "size": size,
                             "rows": list(R), "cols": list(C), "minor": sub, "det": d}
                    break
            if found: break
        if found: break
    if found: break

nodes = build(found["member_sets"])
checks = {
    "distinct": len(set(nodes)) == n,
    "irreflexive": all(nodes[u] not in nodes[u] for u in range(n)),
    "rank_strict": all(rank(nodes[u]) < rank(nodes[v]) for v in range(n) for u in range(n) if nodes[u] in nodes[v]),
    "closed_under_members": all(nodes[u] in nodes for v in range(n) for u in range(n) if nodes[u] in nodes[v]),
}
out = {"experiment": "VON-E-163", "member_sets": found["member_sets"],
       "nodes": [show(s) for s in nodes], "rows": [show(nodes[i]) for i in found["rows"]],
       "cols": [show(nodes[i]) for i in found["cols"]],
       "minor": found["minor"], "det": found["det"], "checks": checks,
       "verdict": "|det| = 3 on a valid closure refutes the ceiling |det| <= 2"}
print(json.dumps(out, indent=2)[:1500])
open("von-e-163.json", "w").write(json.dumps(out, indent=2))
