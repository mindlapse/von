"""VON-E-193 — the height floor at k = 4.

The height CEILING needs closures of size up to 2k-1, out of reach at k=4.  The FLOOR is cheap: it is the least height over the 8 four-node closures.
`VON-C-000362` predicts k-1 = 3.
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


def height(s):
    return 0 if not s else 1 + max(height(x) for x in s)


def closures_of(n):
    by_size = {1: [frozenset()]}
    known = [frozenset()]
    for m in range(2, n + 1):
        out = []
        for q in range(1, m):
            for combo in combinations(known, q):
                S = frozenset(combo)
                if len(cl(S)) == m:
                    out.append(S)
        ded = list(dict.fromkeys(out))
        by_size[m] = ded
        known.extend(ded)
    return by_size.get(n, [])


k = 4
best = {}
heights = {}
for S in closures_of(k):
    h = height(S)
    heights[h] = heights.get(h, 0) + 1
    nodes = sorted(cl(S), key=repr)
    for R in combinations_with_replacement(range(k), k):
        for C in combinations_with_replacement(range(k), k):
            pat = tuple(tuple(1 if nodes[r] in nodes[c] else 0 for c in C) for r in R)
            if pat not in best:
                best[pat] = (h, k)
dist = {}
for p, (h, n) in best.items():
    dist[h] = dist.get(h, 0) + 1
report = {"k": k, "closures_by_height": dict(sorted(heights.items())),
          "patterns": len(best), "min_height_distribution": dict(sorted(dist.items())),
          "predicted_floor": k - 1}
print(json.dumps(report, indent=2))
json.dump(report, open("von-e-193.json", "w"), indent=2)
