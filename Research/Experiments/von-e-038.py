#!/usr/bin/env python3
"""VON-E-038 -- the realisation generates the two numerals.

`build adj i = { build adj j : j < i, adj j i }` computed for the two canonical relations:
  * adj k i := k < i        should reproduce the von Neumann numerals
  * adj k i := k + 1 == i   should reproduce the Zermelo numerals (chains of singletons)

Codes are reported for the von Neumann side only: the Zermelo codes are towers `2^(2^(2^…))` and are not representable.
"""
import json

def build_all(adj, n):
    out = []
    for i in range(n):
        out.append(frozenset(out[k] for k in range(i) if adj(k, i)))
    return out

def enc(x):
    return sum(1 << enc(y) for y in x)

def vnum_all(n):
    out = []
    for i in range(n):
        out.append(frozenset(out[:i]))
    return out

def chain_all(n):
    out = []
    for i in range(n):
        out.append(frozenset() if i == 0 else frozenset({out[i - 1]}))
    return out

N = 5
von = build_all(lambda k, i: k < i, N)
zer = build_all(lambda k, i: k + 1 == i, N)

result = {
    "n": N,
    "von_neumann_matches": von == vnum_all(N),
    "zermelo_matches": zer == chain_all(N),
    "von_neumann_codes": [enc(x) for x in von],
    "zermelo_encodings": "towers of twos; not materialised",
    "note": "consistent with VON-C-000116: clique and path are the two images of one construction",
}
print(json.dumps(result, indent=2))
