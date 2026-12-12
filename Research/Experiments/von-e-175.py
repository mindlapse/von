"""VON-E-175 — delete the marker pool: columns link to each other.

`VON-C-000348` found the overshoot in my shallow constructions was entirely the marker pool, needed only to make equal-pattern columns distinct.
But columns may contain OTHER COLUMNS as elements: that does not touch any row-membership, and a link chain c_1 ∋ c_0, c_2 ∋ c_1, ... is acyclic and
costs no extra nodes.  Total = k rows + k columns = 2k.

Residual risk: a column with a single element could equal a chain row (both are singletons), and the column with no link (the chain's source) is
exposed.  This measures what actually happens.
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


def build(A, k):
    rows = chain(k)
    cols = []
    for j in range(k):
        base = {rows[i] for i in range(k) if A[i][j]}
        if cols:
            base = base | {cols[-1]}          # link to the previous column: no new nodes
        cols.append(frozenset(base))
    nodes = cl(list(rows) + cols)
    ok = len(set(cols)) == k and not (set(cols) & set(rows))
    return (len(nodes) if ok else None), ok


out = {}
for k in (2, 3, 4, 5):
    dist, bad = {}, 0
    seen_pats = []
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        n, ok = build(M, k)
        if not ok:
            bad += 1
            if len(seen_pats) < 4:
                seen_pats.append(M)
            continue
        dist[n] = dist.get(n, 0) + 1
    out[k] = {"cost_distribution": dict(sorted(dist.items())), "max": max(dist) if dist else None,
              "collisions_or_dupes": bad, "bound_2k": 2 * k, "examples_failed": seen_pats}
    print(f"k={k}: max={out[k]['max']} 2k={2*k} bad={bad} dist={out[k]['cost_distribution']}", flush=True)
json.dump({str(k): v for k, v in out.items()}, open("von-e-175.json", "w"), indent=2)
