"""VON-E-182 — how large is the transpose asymmetry of the cost?

`VON-C-000357`: transposing a membership matrix reverses the relation, and reversal is not free, so `m(A)` and `m(A^T)` can differ.  This measures the
size of the gap: the distribution of `m(A) - m(A^T)`, its maximum, and whether the cheap patterns are exactly those whose transpose is not cheaper.

Complete for `k <= 3` (closure size <= 6).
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
    diffs, gaps = {}, []
    for p, n in pats.items():
        t = tuple(tuple(p[j][i] for j in range(k)) for i in range(k))
        nt = pats.get(t)
        if nt is None:
            continue
        d = n - nt
        diffs[d] = diffs.get(d, 0) + 1
        gaps.append(abs(d))
    floor_pats = [p for p, n in pats.items() if n == k]
    floor_asym = 0
    for p in floor_pats:
        t = tuple(tuple(p[j][i] for j in range(k)) for i in range(k))
        if pats.get(t, k) != k:
            floor_asym += 1
    report[k] = {
        "patterns": len(pats),
        "difference_distribution": dict(sorted(diffs.items())),
        "max_abs_difference": max(gaps) if gaps else None,
        "patterns_at_floor": len(floor_pats),
        "floor_patterns_whose_transpose_is_dearer": floor_asym,
    }
    print(f"k={k}: diffs {dict(sorted(diffs.items()))} max|diff|={max(gaps)} "
          f"floor {len(floor_pats)} of which transpose dearer {floor_asym}", flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-182.json", "w"), indent=2, default=str)
