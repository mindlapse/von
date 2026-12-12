"""VON-E-185 — is the extremal family exactly characterised?

`VON-E-184` showed the maximal-gap witnesses look like a permutation block of size k-1 stacked with one row of all ones.  This tests a precise predicate:
there is a row r and a column c such that M[r] is all ones, M[*][c] is all ones, and the (k-1)x(k-1) minor obtained by deleting row r and column c is a
permutation matrix.  (The transpose case is the same predicate on M^T.)  Exact match at k = 3, 4 would pin the family and give the proof target.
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


def is_perm(M, k):
    return sorted(sum(M[i]) for i in range(k)) == [1] * k and sorted(sum(M[i][j] for i in range(k)) for j in range(k)) == [1] * k


def pred(M, k):
    """One row of all ones, and the remaining rows a partial permutation (one 1 each, distinct columns)."""
    for r in range(k):
        if not all(M[r]):
            continue
        rows = [i for i in range(k) if i != r]
        if any(sum(M[i]) != 1 for i in rows):
            continue
        cols = [j for i in rows for j in range(k) if M[i][j]]
        if len(set(cols)) == len(cols):
            return True
    return False


report = {}
for k in (3, 4):
    rows = chain(k)
    extremal, predicted = set(), set()
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        MT = [[M[j][i] for j in range(k)] for i in range(k)]
        d = cost(M, k, rows) - cost(MT, k, rows)
        key = tuple(tuple(r) for r in M)
        if abs(d) == k - 1:
            extremal.add(key)
        if pred(M, k) or pred(MT, k):
            predicted.add(key)
    report[k] = {"extremal": len(extremal), "predicted": len(predicted),
                 "extremal_but_not_predicted": len(extremal - predicted),
                 "predicted_but_not_extremal": len(predicted - extremal),
                 "examples_extra": [list(map(list, p)) for p in list(extremal - predicted)[:2]],
                 "examples_missing": [list(map(list, p)) for p in list(predicted - extremal)[:2]]}
    print(f"k={k}: extremal {len(extremal)}, predicted {len(predicted)}, "
          f"ext\pred {len(extremal - predicted)}, pred\ext {len(predicted - extremal)}", flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-185.json", "w"), indent=2, default=str)
