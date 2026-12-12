"""VON-E-181 — sanity check on VON-C-000357(a).

Realisability is transpose-SYMMETRIC by construction: if (f, g) realises A then (g, f) realises A^T on the same closure.  So m(A) = m(A^T) MUST hold
for the true minimum, and the 6/16 and 220/512 asymmetry of `-000180` must be a defect of that script.  This re-measures carefully and reports both.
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
    asym = []
    for p, n in pats.items():
        t = tuple(tuple(p[j][i] for j in range(k)) for i in range(k))
        nt = pats.get(t)
        if nt is None:
            asym.append((p, n, "TRANSPOSE MISSING"))
        elif nt != n:
            asym.append((p, n, nt))
    report[k] = {"patterns": len(pats), "asymmetric": len(asym), "examples": asym[:3]}
    print(f"k={k}: patterns {len(pats)}, asymmetric {len(asym)}", asym[:2], flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-181.json", "w"), indent=2, default=str)
