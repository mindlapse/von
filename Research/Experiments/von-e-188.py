"""VON-E-188 — does the cost see anything beyond the number of distinct rows and columns?

Realisation transports along row/column permutations (permute f and g), so the cost is an invariant of the pattern up to relabelling: it cannot see
WHICH rows are which, only the multiset of rows and the multiset of columns.  The coarse question is whether it sees even less — whether
(#distinct rows, #distinct columns) determines it.

Complete for k = 2, 3 (closure size <= 6).
"""
import json
from itertools import combinations, combinations_with_replacement


def cl(s):
    seen, stack = set(), [s]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


NMAX = 6
by_size = {1: [frozenset()]}
known = [frozenset()]
for n in range(2, NMAX + 1):
    out = []
    for m in range(1, n):
        for combo in combinations(known, m):
            S = frozenset(combo)
            if len(cl(S)) == n:
                out.append(S)
    ded = list(dict.fromkeys(out))
    by_size[n] = ded
    known.extend(ded)

min_bare = {}
for n in range(1, NMAX + 1):
    for S in by_size.get(n, []):
        nodes = sorted(cl(S), key=repr)
        N = [[1 if nodes[i] in nodes[j] else 0 for j in range(n)] for i in range(n)]
        for k in range(2, min(5, n) + 1):
            for R in combinations_with_replacement(range(n), k):
                for C in combinations_with_replacement(range(n), k):
                    pat = tuple(tuple(N[r][c] for c in C) for r in R)
                    if pat not in min_bare:
                        min_bare[pat] = n

report = {}
for k in (2, 3):
    pats = {p: n for p, n in min_bare.items() if len(p) == k}
    groups = {}
    for p, n in pats.items():
        dr = len(set(p))
        dc = len(set(tuple(p[i][j] for i in range(k)) for j in range(k)))
        groups.setdefault((dr, dc), {})
        groups[(dr, dc)][n] = groups[(dr, dc)].get(n, 0) + 1
    mixed = {key: v for key, v in groups.items() if len(v) > 1}
    report[k] = {
        "groups": {f"{a},{b}": dict(sorted(v.items())) for (a, b), v in sorted(groups.items())},
        "groups_with_mixed_cost": len(mixed),
        "total_groups": len(groups),
    }
    print(f"k={k}: {len(groups)} (dr,dc) groups, {len(mixed)} have mixed cost", flush=True)
    for key, v in sorted(groups.items()):
        print("   ", key, dict(sorted(v.items())), flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-188.json", "w"), indent=2, default=str)
