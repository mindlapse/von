#!/usr/bin/env python3
"""VON-E-114 -- chains in the Boolean lattice: #(chains of length m) = (m+1)^N.

A chain x_1 subseteq x_2 subseteq ... subseteq x_m subseteq U corresponds to assigning each element of U to one of m+1 slots
(below x_1, x_1..x_2, ..., above x_m), so the count should be (m+1)^N.  This is the m-fold companion of
VON-C-000276 (m = 1 is the pair count, 3^N) and of Von.card_subset_pairs / Von.sum_pow_card_powerset.

Brute force over all chains in the Boolean lattice of an N-element set, for N = 1..4 and m = 1..3.
"""
import json
from itertools import combinations, product

def subsets(N):
    U = list(range(N))
    out = []
    for k in range(N + 1):
        for c in combinations(U, k):
            out.append(frozenset(c))
    return out

def count_chains(N, m):
    S = subsets(N)
    n = 0
    for ch in product(S, repeat=m):
        ok = all(ch[i] <= ch[i+1] for i in range(m - 1))
        if ok:
            n += 1
    return n

rows = []
for N in range(1, 5):
    for m in range(1, 4):
        got = count_chains(N, m)
        pred = (m + 1) ** N
        rows.append({"N": N, "m": m, "chains": got, "predicted": pred, "match": got == pred})
out = {"rows": rows, "all_match": all(r["match"] for r in rows)}
print(json.dumps(out, indent=1)[:1200])
with open("Research/Experiments/von-e-114.json", "w") as f: json.dump(out, f, indent=1)
