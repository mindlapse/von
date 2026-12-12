"""VON-E-178 — drop the distinctness check, and the residue vanishes.

`VON-C-000348` established that a minor is indexed by POSITIONS: identical columns may be the same node.  Yet `-000175`/`-000176` still rejected
constructions with duplicate columns, and that check — not the set structure — produced the whole residue (which is exactly the functional patterns,
where duplicates are unavoidable: several columns with the same single 1 must coincide).

Without the check: rows = chain a_0..a_{k-1}, columns = the prescribed row-subsets.  Cost <= 2k, and for functional patterns <= k+1 because the
singleton columns are chain elements a_{m+1}.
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
    cols = [frozenset({rows[i] for i in range(k) if A[i][j]}) for j in range(k)]
    nodes = cl(rows + cols)
    # verify the pattern is realised exactly
    ok = all((rows[i] in cols[j]) == bool(A[i][j]) for i in range(k) for j in range(k))
    return len(nodes), ok


out = {}
for k in (2, 3, 4, 5):
    dist, bad = {}, 0
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        n, ok = build(M, k)
        if not ok:
            bad += 1
            continue
        dist[n] = dist.get(n, 0) + 1
    out[k] = {"cost_distribution": dict(sorted(dist.items())), "max": max(dist),
              "pattern_failures": bad, "bound_2k": 2 * k, "rows_only": k}
    print(f"k={k}: max cost {max(dist)} (2k={2*k}, k={k}) failures={bad} dist={dict(sorted(dist.items()))}", flush=True)
json.dump({str(k): v for k, v in out.items()}, open("von-e-178.json", "w"), indent=2)
