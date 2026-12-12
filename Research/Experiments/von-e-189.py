"""VON-E-189 — is the floor stronger than singular?  Does it kill every perfect matching?

`VON-C-000356` proved `m(A) = k => det A = 0` via acyclicity.  But the library also has `permanent_eq_zero_of_acyclic`, which is strictly stronger:
vanishing permanent means NO perfect matching (Hall fails), whereas det only cancels signs.  If every floor pattern lacks a perfect matching, the
floor is a combinatorial obstruction, not a linear-algebraic accident.

Complete for k = 2, 3 (closure size <= 6).
"""
import json
from itertools import combinations, combinations_with_replacement, permutations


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


def has_perfect_matching(M, k):
    return any(all(M[i][p[i]] for i in range(k)) for p in permutations(range(k)))


def permanent(M, k):
    return sum(1 for p in permutations(range(k)) if all(M[i][p[i]] for i in range(k)))


report = {}
for k in (2, 3):
    pats = {p: n for p, n in min_bare.items() if len(p) == k}
    floor = [p for p, n in pats.items() if n == k]
    with_pm = [p for p in floor if has_perfect_matching([list(r) for r in p], k)]
    # also: at k+1
    nextlayer = [p for p, n in pats.items() if n == k + 1]
    np_with_pm = [p for p in nextlayer if has_perfect_matching([list(r) for r in p], k)]
    report[k] = {"floor": len(floor), "floor_with_perfect_matching": len(with_pm),
                 "examples": [list(map(list, p)) for p in with_pm[:3]],
                 "layer_k_plus_1": len(nextlayer), "with_perfect_matching": len(np_with_pm)}
    print(f"k={k}: floor {len(floor)}, floor with PM {len(with_pm)}; "
          f"cost k+1 {len(nextlayer)}, with PM {len(np_with_pm)}", flush=True)
    if with_pm:
        print("   counterexamples:", report[k]["examples"], flush=True)
json.dump({str(k): v for k, v in report.items()}, open("von-e-189.json", "w"), indent=2, default=str)
