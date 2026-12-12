"""VON-E-177 — characterise the residue of the 2k construction, and find how a permutation is realised at 2k.

Part 1: classify the failures of `VON-E-176` (all columns weight <= 1? duplicate columns? both the pattern and its transpose functional?).
Part 2: brute force every closure with <= 4 nodes and find the 4-node realisations of the 2x2 anti-identity, to expose the trick.
"""
import json
from itertools import combinations, combinations_with_replacement, product

# ---------- part 1 ----------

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
    rows = chain(k)
    weight = [sum(A[i][j] for i in range(k)) for j in range(k)]
    heavy = [j for j in range(k) if weight[j] >= 2]
    order = (heavy[:1] + [j for j in range(k) if j != heavy[0]]) if heavy else list(range(k))
    cols, prev = [None] * k, None
    for j in order:
        base = {rows[i] for i in range(k) if A[i][j]}
        if prev is not None:
            base = base | {prev}
        cols[j] = frozenset(base)
        prev = cols[j]
    if len(set(cols)) != k or (set(cols) & set(rows)):
        return None
    return len(cl(list(rows) + cols))


def T(A, k):
    return [[A[j][i] for j in range(k)] for i in range(k)]


def classify(M, k):
    colw = [sum(M[i][j] for i in range(k)) for j in range(k)]
    roww = [sum(M[i]) for i in range(k)]
    cols_t = [tuple(M[i][j] for i in range(k)) for j in range(k)]
    return {
        "all_cols_le1": all(w <= 1 for w in colw),
        "all_rows_le1": all(w <= 1 for w in roww),
        "dup_cols": len(set(cols_t)) < k,
        "functional_both": all(w <= 1 for w in colw) and all(w <= 1 for w in roww),
        "all_zero_cols_present": any(w == 0 for w in colw),
    }


residue = {}
for k in (2, 3, 4):
    fails = []
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        if attempt(M, k) is None and attempt(T(M, k), k) is None:
            fails.append((M, classify(M, k)))
    stats = {}
    for M, c in fails:
        for key, val in c.items():
            stats.setdefault(key, 0)
            stats[key] += 1
    residue[k] = {"failures": len(fails), "classification_counts": stats,
                  "all_functional_both": sum(1 for _, c in fails if c["functional_both"]),
                  "all_dup": sum(1 for _, c in fails if c["dup_cols"]),
                  "examples": [M for M, _ in fails[:2]]}
    print(f"k={k}: failures={len(fails)} stats={stats}", flush=True)

# ---------- part 2 ----------

def closures_upto(N):
    by_size = {1: [frozenset()]}
    known = [frozenset()]
    for n in range(2, N + 1):
        out = []
        for m in range(1, n):
            for combo in combinations(known, m):
                S = frozenset(combo)
                if len(cl(S)) == n:
                    out.append(S)
        ded = list(dict.fromkeys(out))
        by_size[n] = ded
        known.extend(ded)
    return by_size


target = ((0, 1), (1, 0))
found = []
for n, sets in closures_upto(4).items():
    for S in sets:
        nodes = sorted(cl(S), key=repr)
        for R in combinations_with_replacement(range(len(nodes)), 2):
            for C in combinations_with_replacement(range(len(nodes)), 2):
                pat = tuple(tuple(1 if nodes[r] in nodes[c] else 0 for c in C) for r in R)
                if pat == target:
                    found.append({"n": n, "rows": [repr(nodes[r]) for r in R],
                                  "cols": [repr(nodes[c]) for c in C],
                                  "nodes": [repr(x) for x in nodes]})
print(json.dumps({"residue": {str(k): v for k, v in residue.items()},
                  "anti_identity_realisations_min_n": found[:3],
                  "min_n": min((f["n"] for f in found), default=None)}, indent=2)[:1500])
json.dump({"residue": {str(k): v for k, v in residue.items()}, "anti_id": found[:5]},
          open("von-e-177.json", "w"), indent=2, default=str)
