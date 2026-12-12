"""VON-E-184 — what are the extremal patterns of the transpose gap?

`VON-E-183`: only 4, 6, 24 patterns attain the maximal gap `k-1` at k = 3, 4, 5.  If the bound `|m(A) - m(A^T)| <= k-1` is to be proved, these are
the only witnesses that must be understood.  This lists them and tests structural properties: permutation matrix, symmetric, row/column weights.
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


def cost(M, k, rows):
    cols = [frozenset({rows[i] for i in range(k) if M[i][j]}) for j in range(k)]
    return len(cl(rows + cols))


def props(M, k):
    rowsum = [sum(M[i]) for i in range(k)]
    colsum = [sum(M[i][j] for i in range(k)) for j in range(k)]
    return {
        "rowsums": rowsum, "colsums": colsum,
        "permutation": sorted(rowsum) == [1] * k and sorted(colsum) == [1] * k,
        "symmetric": all(M[i][j] == M[j][i] for i in range(k) for j in range(k)),
        "dense": sum(rowsum) == k * k,
    }


report = {}
for k in (3, 4):
    rows = chain(k)
    ext = []
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        MT = [[M[j][i] for j in range(k)] for i in range(k)]
        d = cost(M, k, rows) - cost(MT, k, rows)
        if abs(d) == k - 1:
            ext.append({"M": M, "transpose": MT, "gap": d,
                        "cost": cost(M, k, rows), "costT": cost(MT, k, rows),
                        "props": props(M, k)})
    report[k] = {"count": len(ext), "witnesses": ext}
    print(f"k={k}: {len(ext)} extremal", flush=True)
    for w in ext[:4]:
        print("   ", w["M"], "gap", w["gap"], "costs", w["cost"], w["costT"], w["props"], flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-184.json", "w"), indent=2, default=str)
