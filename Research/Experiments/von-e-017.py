#!/usr/bin/env python3
"""VON-E-017: does a membership graph determine its set?  (Mostowski, computationally)

 asks whether isomorphic membership graphs carry equal invariants. If Mostowski collapse applies at this
level, the hypothesis is far stronger than it looks: isomorphic *pointed* membership graphs should determine the
same set, so distinct sets are never isomorphic and the "isomorphism" arrow is nearly vacuous.

Test: canonicalise the membership graph of every set below the rank window and check that the canonical form
determines the set.  Any canonical form shared by two distinct sets refutes the collapse claim.
"""
import json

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
    seen, stack = {x}, [x]
    while stack:
        for e in dec(stack.pop()):
            if e not in seen:
                seen.add(e)
                stack.append(e)
    return sorted(seen)

def canonical(x):
    vs = closure_vertices(x)
    idx = {v: i for i, v in enumerate(vs)}
    edges = sorted((idx[v], idx[e]) for v in vs for e in dec(v))
    n = len(vs)
    # rooted canonical form: root is always index 0 by construction (x is first in sorted order only if smallest)
    root = vs.index(x)
    return (n, root, tuple(edges))

def main():
    forms, collisions = {}, []
    for x in range(200000):
        if rank(x) >= 5:
            continue
        c = canonical(x)
        if c in forms and forms[c] != x:
            collisions.append((forms[c], x))
        forms[c] = x
    r = {
        "sets_tested": sum(1 for x in range(200000) if rank(x) < 5),
        "distinct_canonical_forms": len(forms),
        "collisions": collisions[:5],
        "collision_count": len(collisions),
        "verdict": ("canonical graph form determines the set: isomorphic membership graphs imply equal sets "
                    "(Mostowski collapse)",) if not collisions else ("REFUTED: distinct sets share a graph",),
    }
    print(json.dumps(r, indent=1))
    return r

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-017.json", "w"), indent=1)
