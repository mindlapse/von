"""VON-E-191 — the exact floor at k = 4, by closure.

The floor at k is the set of patterns realisable on a closure of at most k nodes.  There are 8 closures of size 4, so the floor at k=4 is computable
exactly, with no sampling.  This reports each closure's family size, the union, and the part of it that is NEW (not already realisable on <= 3 nodes).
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


def closures_by_size(NMAX):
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
    return by_size


def family(S, k):
    nodes = sorted(cl(S), key=repr)
    assert len(nodes) == k
    pats = set()
    for R in combinations_with_replacement(range(k), k):
        for C in combinations_with_replacement(range(k), k):
            pats.add(tuple(tuple(1 if nodes[r] in nodes[c] else 0 for c in C) for r in R))
    return pats


by_size = closures_by_size(4)
report = {"closures": {n: len(v) for n, v in by_size.items() if n <= 4}}
cum = set()
for n in (1, 2, 3, 4):
    fams = [family(S, n) for S in by_size[n]]
    u = set().union(*fams)
    new = u - cum
    report[f"k={n}"] = {"closures": len(fams), "per_closure": [len(f) for f in fams],
                        "union": len(u), "new_at_this_k": len(new),
                        "cumulative_floor": len(cum | u)}
    print(f"k={n}: {len(fams)} closures, per-closure {[len(f) for f in fams]}, "
          f"union {len(u)}, new {len(new)}, cumulative {len(cum | u)}", flush=True)
    cum |= u
print(json.dumps(report, indent=2))
json.dump(report, open("von-e-191.json", "w"), indent=2)
