#!/usr/bin/env python3
"""VON-E-016: does cardinality determine the membership matrix up to permutation?

 proposed that a bijection `S ≃ T` of hereditarily finite sets induces a similarity of their membership
matrices.  The naive reading is false whenever two sets of the same size have non-isomorphic membership graphs, and
this script measures how often that happens: it canonicalises the membership graph of every set below the rank
window up to relabelling of vertices and counts the distinct canonical forms at each cardinality.

If any cardinality admits more than one canonical form, then a bare bijection of underlying sets cannot imply a
similarity, and the correct hypothesis is an isomorphism of the membership graphs (a rooted digraph isomorphism),
not a bijection of the sets.
"""
import json
from itertools import product

def dec(n):
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

_r = {}
def rank(n):
    if n in _r:
        return _r[n]
    _r[n] = 0 if n == 0 else 1 + max(rank(e) for e in dec(n))
    return _r[n]

def closure_vertices(x):
    """The vertex set of the membership graph: x and everything reachable from it."""
    seen, stack = {x}, [x]
    while stack:
        for e in dec(stack.pop()):
            if e not in seen:
                seen.add(e)
                stack.append(e)
    return sorted(seen)

def adjacency(x):
    vs = closure_vertices(x)
    idx = {v: i for i, v in enumerate(vs)}
    m = [[0] * len(vs) for _ in vs]
    for v in vs:
        for e in dec(v):
            m[idx[v]][idx[e]] = 1
    return vs, m

def canonical(verts):
    """Canonical form of the adjacency matrix up to relabelling (brute force; sizes here are tiny)."""
    vs, m = adjacency(verts)
    n = len(vs)
    best = None
    for perm in product(range(n), repeat=n) if n <= 4 else ():
        if len(set(perm)) != n:
            continue
        cand = tuple(tuple(m[perm[i]][perm[j]] for j in range(n)) for i in range(n))
        if best is None or cand < best:
            best = cand
    return best if best is not None else tuple(tuple(r) for r in m)

def main():
    by_size = {}
    for x in range(200000):
        if rank(x) >= 5:
            continue
        n = len(closure_vertices(x))
        if n > 4:
            continue
        by_size.setdefault(n, set()).add(canonical(x))
    report = {
        "vertices": n,
        "distinct_graphs": {str(k): len(v) for k, v in sorted(by_size.items())},
        "note": "counts are of membership graphs (rooted, up to relabelling) induced by sets of that closure size",
    }
    print(json.dumps(report, indent=1))
    return report

if __name__ == "__main__":
    r = main()
    with open("Research/Experiments/von-e-016.json", "w") as f:
        json.dump(r, f, indent=1)
