"""VON-E-187 — inside the diagonal-hole family, what sets the gap?

`VON-E-186`: at k=4, |gap| = k-1 requires the hole on the diagonal; 48 patterns have it and 12 reach +-3, the rest sit at +-1.  Candidate: the cycle
type of the partial permutation on the k-1 remaining rows decides it.  This cross-tabulates cycle type against gap.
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


def diag_hole(M, k):
    """(r, perm) if M has a full row r whose own index is the unused column; else None."""
    for r in range(k):
        if not all(M[r]):
            continue
        rows = [i for i in range(k) if i != r]
        if any(sum(M[i]) != 1 for i in rows):
            continue
        cols = [j for i in rows for j in range(k) if M[i][j]]
        if len(set(cols)) == len(cols) and sorted(cols) == sorted([j for j in range(k) if j != r]):
            perm = {i: [j for j in range(k) if M[i][j]][0] for i in rows}
            return r, perm
    return None


def cycle_type(perm):
    seen, cyc = set(), []
    for start in perm:
        if start in seen:
            continue
        n, cur = 0, start
        while cur not in seen:
            seen.add(cur)
            cur = perm[cur] if perm[cur] in perm else cur
            n += 1
            if cur not in perm:
                break
        cyc.append(n)
    return tuple(sorted(cyc))


k = 4
rows = chain(k)
table = {}
examples = {}
for A in product([0, 1], repeat=k * k):
    M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
    MT = [[M[j][i] for j in range(k)] for i in range(k)]
    d = cost(M, k, rows) - cost(MT, k, rows)
    dh = diag_hole(M, k) or diag_hole(MT, k)
    if dh is None:
        continue
    r, perm = dh
    ct = cycle_type(perm)
    table.setdefault(str(ct), {})
    table[str(ct)][str(d)] = table[str(ct)].get(str(d), 0) + 1
    examples.setdefault((str(ct), str(d)), M)

print("cycle type -> gap distribution:", flush=True)
for ct in sorted(table):
    print("   ", ct, dict(sorted(table[ct].items(), key=lambda kv: int(kv[0]))), flush=True)
json.dump({"table": table}, open("von-e-187.json", "w"), indent=2, default=str)
