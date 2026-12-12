"""VON-E-192 — the height cost, a second coordinate on representation complexity.

Every earlier measure in this arc was the SIZE of a minimal closure.  This measures the HEIGHT — the depth of the realising tree — which is the natural
second coordinate (§9: many levels at which a relation can be quantified).  Complete for k <= 3 (closure size <= 6).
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


def height(s):
    return 0 if not s else 1 + max(height(x) for x in s)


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

best = {}
for n in range(1, NMAX + 1):
    for S in by_size.get(n, []):
        nodes = sorted(cl(S), key=repr)
        h = height(S)
        M = [[1 if nodes[i] in nodes[j] else 0 for j in range(n)] for i in range(n)]
        for k in range(2, min(5, n) + 1):
            for R in combinations_with_replacement(range(n), k):
                for C in combinations_with_replacement(range(n), k):
                    pat = tuple(tuple(M[r][c] for c in C) for r in R)
                    cur = best.get(pat)
                    if cur is None or (h, n) < cur:
                        best[pat] = (h, n)

report = {}
for k in (2, 3):
    pats = {p: v for p, v in best.items() if len(p) == k}
    byh, joint = {}, {}
    for p, (h, n) in pats.items():
        byh[h] = byh.get(h, 0) + 1
        joint[(h, n)] = joint.get((h, n), 0) + 1
    report[k] = {"height_distribution": dict(sorted(byh.items())),
                 "joint_height_size": {f"h{a}s{b}": c for (a, b), c in sorted(joint.items())},
                 "max_height": max(byh), "k": k}
    print(f"k={k}: height distribution {dict(sorted(byh.items()))} (k={k})", flush=True)
    print(f"    joint (height,size): {dict(sorted(joint.items()))}", flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-192.json", "w"), indent=2, default=str)
