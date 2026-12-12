"""VON-E-190 — decompose the floor at k=3 by closure.

At cost k the pattern is realised on a closure of exactly k nodes, and there are few such closures (1 at k=1, 1 at k=2, 2 at k=3, 8 at k=4).  So the floor
is a finite union of families, one per closure isomorphism type.  This decomposes the 55 floor patterns at k=3 by which closure realises them.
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


def closures_of(n):
    by_size = {1: [frozenset()]}
    known = [frozenset()]
    for m in range(2, n + 1):
        out = []
        for q in range(1, m):
            for combo in combinations(known, q):
                S = frozenset(combo)
                if len(cl(S)) == m:
                    out.append(S)
        ded = list(dict.fromkeys(out))
        by_size[m] = ded
        known.extend(ded)
    return by_size.get(n, [])


k = 3
fams = {}
for idx, S in enumerate(closures_of(k)):
    nodes = sorted(cl(S), key=repr)
    assert len(nodes) == k
    pats = set()
    for R in combinations_with_replacement(range(k), k):
        for C in combinations_with_replacement(range(k), k):
            pats.add(tuple(tuple(1 if nodes[r] in nodes[c] else 0 for c in C) for r in R))
    fams[idx] = {"closure": [repr(x) for x in nodes], "patterns": pats}

union = set().union(*[f["patterns"] for f in fams.values()])
report = {"k": k, "closures": {str(i): {"closure": f["closure"], "count": len(f["patterns"])}
                               for i, f in fams.items()},
          "union": len(union)}
if len(fams) >= 2:
    inter = fams[0]["patterns"] & fams[1]["patterns"]
    report["intersection"] = len(inter)
    report["only_first"] = len(fams[0]["patterns"] - fams[1]["patterns"])
    report["only_second"] = len(fams[1]["patterns"] - fams[0]["patterns"])
print(json.dumps(report, indent=2))
json.dump(report, open("von-e-190.json", "w"), indent=2)
