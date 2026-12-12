"""VON-E-176 — close the residual failures of the 2k construction.

`VON-C-000350`: rows = k-chain, columns linked c_1 ∋ c_0, ...  Only the link SOURCE lacks a link, so the only collision is a singleton source column
(a singleton column {a_m} IS the row a_{m+1}).  Two fixes, both free:

  (A) SOURCE CHOICE — order the columns so the source is a column of weight >= 2, if one exists.
  (B) TRANSPOSE FALLBACK — a realisation of A^T is a realisation of A with the roles of rows and columns swapped, so if the direct attempt fails on
      A, attempt A^T.

Cost is 2k in every successful case, so the only question is coverage.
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


def attempt(A, k):
    """Returns node count if this construction succeeds on A, else None."""
    rows = chain(k)
    weight = [sum(A[i][j] for i in range(k)) for j in range(k)]
    # source first: a column of weight >= 2 if one exists, else the first
    heavy = [j for j in range(k) if weight[j] >= 2]
    order = (heavy[:1] + [j for j in range(k) if j not in heavy[:1]]) if heavy else list(range(k))
    cols = [None] * k
    prev = None
    for j in order:
        base = {rows[i] for i in range(k) if A[i][j]}
        if prev is not None:
            base = base | {prev}
        cols[j] = frozenset(base)
        prev = cols[j]
    if len(set(cols)) != k or (set(cols) & set(rows)):
        return None
    return len(cl(list(rows) + cols))


def transpose(A, k):
    return [[A[j][i] for j in range(k)] for i in range(k)]


out = {}
for k in (2, 3, 4, 5):
    direct_ok = via_T = fail = 0
    costs = set()
    fails_examples = []
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        n = attempt(M, k)
        if n is not None:
            direct_ok += 1
            costs.add(n)
            continue
        n2 = attempt(transpose(M, k), k)
        if n2 is not None:
            via_T += 1
            costs.add(n2)
        else:
            fail += 1
            if len(fails_examples) < 3:
                fails_examples.append(M)
    out[k] = {"direct": direct_ok, "via_transpose": via_T, "failures": fail,
              "costs_observed": sorted(costs), "bound_2k": 2 * k, "examples": fails_examples}
    print(f"k={k}: direct={direct_ok} via_T={via_T} fail={fail} costs={sorted(costs)} 2k={2*k}", flush=True)
json.dump({str(k): v for k, v in out.items()}, open("von-e-176.json", "w"), indent=2)
