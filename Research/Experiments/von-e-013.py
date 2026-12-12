#!/usr/bin/env python3
"""VON-E-013: transitive hereditarily finite sets of size n, by construction rather than by codes.

The code enumeration (VON-E-010) cannot see sets of rank >= 6: a rank-6 set needs a rank-5 member, and V_5 already
has bit length 65536.  This generator avoids codes entirely.

**Construction.**  In a transitive set the membership relation is acyclic, so its elements admit a linear extension
(a topological order).  Labelling the elements 0..n-1 in such an order, the element at position j has all its
members among 0..j-1.  Conversely, any choice of sets M_j subset of {0..j-1} builds a transitive set by
s_j = {s_i : i in M_j}, x = {s_0, ..., s_{n-1}}, and this is transitive by construction because only earlier nodes
are referenced.  Requiring the s_j to be pairwise distinct (extensionality) makes |x| = n.

So the transitive sets of size n are exactly the images of these sequences, and the search space is
2^(0+1+...+(n-1)) = 2^(n(n-1)/2) — 32768 at n = 6 rather than 2^65536.
"""
import json
from itertools import product

def trans_sets_of_size(n):
    """All transitive HF sets with exactly n elements, as frozensets of frozensets."""
    if n == 0:
        return {frozenset()}
    # choices[j] = subset of {0..j-1} for j = 0..n-1 ; j=0 forced empty
    ranges = [list(range(j)) for j in range(n)]
    subsets = [[frozenset(c) for r in range(len(rng) + 1) for c in __import__("itertools").combinations(rng, r)]
               for rng in ranges]
    out = set()
    for choice in product(*subsets):
        s = []
        for j in range(n):
            s.append(frozenset(s[i] for i in choice[j]))
        if len(set(s)) != n:
            continue
        out.add(frozenset(s))
    return out

def main():
    table = []
    for n in range(0, 8):
        sets = trans_sets_of_size(n)
        table.append({"size": n, "count": len(sets)})
        print(json.dumps(table[-1]))
    with open("Research/Experiments/von-e-013.json", "w") as f:
        json.dump(table, f, indent=1)
    return table

if __name__ == "__main__":
    main()
