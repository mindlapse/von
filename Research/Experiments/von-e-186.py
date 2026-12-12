"""VON-E-186 — what separates the 12 extremal members of the 192-pattern family?

`VON-E-185`: every extremal pattern at k=4 has one row of all ones and the other rows a partial permutation, but only 12 of the 192 such patterns are
extremal.  Candidate refinement: the permutation avoids exactly the full row's OWN index (the "diagonal hole").  This tests that, and reports the gap
distribution inside the family.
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


def family_info(M, k):
    """If M is in the family, return (full row index, missing column index); else None."""
    for r in range(k):
        if not all(M[r]):
            continue
        rows = [i for i in range(k) if i != r]
        if any(sum(M[i]) != 1 for i in rows):
            continue
        cols = [j for i in rows for j in range(k) if M[i][j]]
        if len(set(cols)) == len(cols):
            missing = [j for j in range(k) if j not in cols]
            if len(missing) == 1:
                return (r, missing[0])
    return None


k = 4
rows = chain(k)
stats = {}
extremal_info = []
for A in product([0, 1], repeat=k * k):
    M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
    MT = [[M[j][i] for j in range(k)] for i in range(k)]
    d = cost(M, k, rows) - cost(MT, k, rows)
    info = family_info(M, k) or family_info(MT, k)
    if info is None:
        continue
    r, miss = info
    key = ("hole_on_diagonal" if r == miss else "hole_off_diagonal", d)
    stats[key] = stats.get(key, 0) + 1
    if abs(d) == k - 1:
        extremal_info.append({"M": M, "gap": d, "full_row": r, "missing_col": miss,
                              "hole_on_diagonal": r == miss})

print("family gap distribution (hole on/off diagonal, gap):", flush=True)
for key in sorted(stats):
    print("   ", key, stats[key], flush=True)
print("extremal members:", len(extremal_info), flush=True)
for e in extremal_info[:6]:
    print("   ", e["M"], "gap", e["gap"], "full_row", e["full_row"], "miss", e["missing_col"],
          "diag" if e["hole_on_diagonal"] else "off", flush=True)
print("all extremal have the hole on the diagonal:", all(e["hole_on_diagonal"] for e in extremal_info), flush=True)
json.dump({"stats": {f"{a}|{b}": c for (a, b), c in stats.items()},
           "extremal": extremal_info}, open("von-e-186.json", "w"), indent=2, default=str)
