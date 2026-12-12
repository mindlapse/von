"""VON-E-172 — the node cost of a membership pattern (complete for closure size <= 6).

A hereditarily finite set IS a nested frozenset, so nesting is already canonical and extensionality is exact equality: no isomorphism
reduction is needed.  We build the family in layers of closure size: a set's closure is itself together with the closures of its members,
so a set of closure size n is a frozenset of already-built sets whose combined closure (union with itself) has exactly n nodes.

Complete up to closure size 6; beyond that the subset enumeration is too large, and the report says so.
"""
import json
from itertools import combinations

NMAX = 6


def cl(s):
    seen, stack = set(), [s]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


by_size = {1: [frozenset()]}
known = [frozenset()]
for n in range(2, NMAX + 1):
    out = []
    for m in range(1, n):                       # a set of closure size n has at most n-1 members
        for combo in combinations(known, m):
            S = frozenset(combo)
            if len(cl(S)) == n:
                out.append(S)
    ded = list(dict.fromkeys(out))
    by_size[n] = ded
    known.extend(ded)
    print(f"closure size {n}: {len(ded)} sets   (pool now {len(known)})", flush=True)


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    A = [[float(x) for x in row] for row in m]
    d = 1.0
    for i in range(k):
        piv = max(range(i, k), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-9: return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]; d = -d
        d *= A[i][i]
        for r in range(i+1, k):
            f = A[r][i] / A[i][i]
            A[r] = [x - f*y for x, y in zip(A[r], A[i])]
    return int(round(d))


min_nodes, maxdet = {}, {}
for n in range(1, NMAX + 1):
    for S in by_size.get(n, []):
        nodes = sorted(cl(S), key=repr)
        assert len(nodes) == n
        M = [[1 if nodes[i] in nodes[j] else 0 for j in range(n)] for i in range(n)]
        for k in range(2, min(5, n) + 1):
            for R in combinations(range(n), k):
                for C in combinations(range(n), k):
                    sub = tuple(tuple(M[r][c] for c in C) for r in R)
                    if sub not in min_nodes:
                        min_nodes[sub] = n
                    d = abs(det([list(row) for row in sub]))
                    maxdet[k] = max(maxdet.get(k, 0), d)

dist = {}
for pat, n in min_nodes.items():
    dist.setdefault(len(pat), {})
    dist[len(pat)][n] = dist[len(pat)].get(n, 0) + 1

report = {
    "sets_per_closure_size": {str(n): len(v) for n, v in sorted(by_size.items())},
    "complete_up_to_closure_size": NMAX,
    "patterns_realisable": {str(k): sum(v.values()) for k, v in sorted(dist.items())},
    "min_size_distribution": {str(k): {str(n): c for n, c in sorted(v.items())} for k, v in sorted(dist.items())},
    "worst_case_min_nodes": {str(k): max(v) for k, v in sorted(dist.items())},
    "max_abs_det_by_k": {str(k): d for k, d in sorted(maxdet.items())},
    "fraction_of_all_patterns": {str(k): f"{sum(v.values())}/2^{k*k}" for k, v in sorted(dist.items())},
}
print(json.dumps(report, indent=2)[:1800])
open("von-e-172.json", "w").write(json.dumps(report, indent=2))
