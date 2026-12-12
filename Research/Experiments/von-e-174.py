"""VON-E-174 — the BARE cost: rows and columns may repeat.

`VON-C-000348` showed a minor is indexed by positions, so identical columns may be the same node; the zero matrix needs one node.  This measures
the bare minimum m_bare(A) — repetitions allowed — by enumerating every closure with at most 6 nodes and every pair of k-multisets of its nodes.

Complete to closure size 6.  Compare with the distinct version (`VON-E-172`: k=2 max 4, k=3 max 6).
"""
import json
from itertools import combinations, combinations_with_replacement

NMAX = 6


def cl(s):
    seen, stack = set(), [s]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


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

min_bare, min_distinct = {}, {}
for n in range(1, NMAX + 1):
    for S in by_size.get(n, []):
        nodes = sorted(cl(S), key=repr)
        assert len(nodes) == n
        M = [[1 if nodes[i] in nodes[j] else 0 for j in range(n)] for i in range(n)]
        for k in range(2, min(5, n) + 1):
            for R in combinations_with_replacement(range(n), k):
                for C in combinations_with_replacement(range(n), k):
                    pat = tuple(tuple(M[r][c] for c in C) for r in R)
                    if pat not in min_bare:
                        min_bare[pat] = n
            for R in combinations(range(n), k):
                for C in combinations(range(n), k):
                    pat = tuple(tuple(M[r][c] for c in C) for r in R)
                    if pat not in min_distinct:
                        min_distinct[pat] = n

def dist(d):
    out = {}
    for pat, n in d.items():
        out.setdefault(len(pat), {})
        out[len(pat)][n] = out[len(pat)].get(n, 0) + 1
    return {str(k): {str(n): c for n, c in sorted(v.items())} for k, v in sorted(out.items())}

report = {
    "complete_up_to_closure_size": NMAX,
    "bare_min_distribution": dist(min_bare),
    "distinct_min_distribution": dist(min_distinct),
    "bare_patterns_realisable": {str(k): sum(v.values()) for k, v in
                                 ((k, dict((n, c) for nn, c in []) ) for k in []) } if False else
                                {str(k): sum(v.values()) for k, v in dist(min_bare).items()},
    "bare_worst": {k: max(v) for k, v in dist(min_bare).items()},
}
for k in ("2", "3", "4"):
    tot = 2 ** (int(k) * int(k))
    seen = sum(dist(min_bare).get(k, {}).values())
    report[f"k{k}_bare_seen"] = f"{seen}/{tot}"
print(json.dumps(report, indent=2)[:1600])
open("von-e-174.json", "w").write(json.dumps(report, indent=2))
