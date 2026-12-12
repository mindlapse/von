"""VON-E-183 — the transpose gap of the CONSTRUCTED cost at k = 4, 5.

Exhaustive enumeration of the true minimum `m(A)` needs closure sizes up to 2k+1, which is out of reach past k = 3.  But the construction of
`VON-C-000352` (chain rows, columns = prescribed row-subsets) is exact and computable for every pattern at any k, so its transpose gap can be measured
at k = 4 and 5.  This bounds nothing rigorously, but it tests whether the `k-1` shape of `VON-C-000358` survives at larger k for a cost that agrees
with `m` at the floor and the ceiling.
"""
import json
from itertools import product


def chain(k):
    rows = [frozenset()]
    for _ in range(k - 1):
        rows.append(frozenset({rows[-1]}))
    return rows


def cl(sets):
    seen, stack = set(), list(sets)
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


def cost(A, k, rows):
    cols = [frozenset({rows[i] for i in range(k) if A[i][j]}) for j in range(k)]
    return len(cl(rows + cols))


report = {}
for k in (3, 4, 5):
    rows = chain(k)
    diffs, gaps = {}, []
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        MT = [[M[j][i] for j in range(k)] for i in range(k)]
        d = cost(M, k, rows) - cost(MT, k, rows)
        diffs[d] = diffs.get(d, 0) + 1
        gaps.append(abs(d))
    report[k] = {"difference_distribution": dict(sorted(diffs.items())),
                 "max_abs": max(gaps), "k_minus_1": k - 1}
    print(f"k={k}: diffs {dict(sorted(diffs.items()))}  max|gap|={max(gaps)}  k-1={k-1}", flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-183.json", "w"), indent=2)
