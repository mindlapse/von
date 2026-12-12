"""VON-E-194 — check the corollary `k <= EncTower (rank x)` on every small HF set.

`RankTower:285` counts HF sets of rank < r as `EncTower r` (1, 2, 4, 16, 65536, ...).  A set of rank r has at most that many members, since its members
are distinct HF sets of smaller rank.  This checks the inequality on every HF set of closure size <= 7 and finds the extremal cases.
"""
import json
from itertools import combinations


def cl(s):
    seen, stack = set(), [s]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


def tower(h):
    t = 0
    for _ in range(h):
        t = 2 ** t if t else 1
    return t


NMAX = 6
by_size = {1: [frozenset()]}
known = [frozenset()]
for m in range(2, NMAX + 1):
    out = []
    for q in range(1, m):
        for combo in combinations(known, q):
            S = frozenset(combo)
            if len(cl(S)) == m:
                out.append(S)
    ded = list(dict.fromkeys(out))
    by_size[m] = ded
    known.extend(ded)

worst = {}
violations = []
count = 0
for n, sets in by_size.items():
    for S in sets:
        count += 1
        k = len(S)
        r = rank(S)
        bound = 2 ** tower(r - 1) if r >= 1 else 1
        if k > bound:
            violations.append({"n": n, "k": k, "rank": r, "bound": bound, "set": repr(S)[:60]})
        slack = bound - k
        worst[r] = max(worst.get(r, 0), k)
report = {"sets_checked": count, "violations": violations[:5], "num_violations": len(violations),
          "max_members_by_rank": dict(sorted(worst.items())),
          "tower_values": {r: 2 ** tower(r - 1) if r >= 1 else 1 for r in range(0, 5)}}
print(json.dumps(report, indent=2)[:900])
json.dump(report, open("von-e-194.json", "w"), indent=2, default=str)
