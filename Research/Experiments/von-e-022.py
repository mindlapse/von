#!/usr/bin/env python3
"""VON-E-022: is `d = 4*gap` a law, or an artefact of one construction?

`VON-E-021` compared a chain with a chain padded at the top and got `d = 4*gap` in all seven rows.  Here the sets are
built explicitly, with the shape of the level structure as the only deliberate variable, all at closure width 8:

    A  chain of 8                     rank 7
    B  chain padded twice             rank 5
    C  wide-top: 4 pads of rank 3     rank 4
    D  narrow-top: 2 high pads        rank 6

If `d` depends only on the rank gap, A-C and A-D must agree with the values `VON-E-021` predicted; if `d` varies with
shape, the ratio is an artefact and the additive bound is the best simple truth.
"""
import json
from itertools import permutations

EMPTY = frozenset()
def chain(n):
    s = EMPTY
    for _ in range(n - 1):
        s = frozenset([s])
    return s

c = [EMPTY]
for _ in range(9):
    c.append(frozenset([c[-1]]))          # c[i] = chain of rank i, width i+1

# rank-3 pads whose closure sits inside the chain prefix
p3a = frozenset({c[0], c[1], c[2]})
p3b = frozenset({c[0], c[2]})
p3c = frozenset({c[1], c[2]})
p2a = frozenset({c[0], c[1]})
p2b = frozenset({c[0], c[3]})

A = c[7]                                   # rank 7, width 8
B = frozenset({c[5], p2a, p2b})            # rank 6, width 6+2 = 8
C = frozenset({c[3], p3a, p3b, p3c, p2a})  # rank 4, width 4+4 = 8
D = frozenset({c[6], p2a})                 # rank 7, width 7+1 = 8

def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)
def tc(s):
    seen, stack = set(), [s]
    while stack:
        cur = stack.pop()
        if cur in seen: continue
        seen.add(cur); stack.extend(cur)
    return seen
def width(s): return len(tc(s))
def graph(s):
    vs = sorted(tc(s), key=lambda z: (rank(z), len(tc(z)), repr(z)))
    idx = {v: i for i, v in enumerate(vs)}
    return vs, frozenset((idx[v], idx[u]) for v in vs for u in v)
def distortion(g1, g2):
    (v1, e1), (v2, e2) = g1, g2
    if len(v1) != len(v2): return None
    best = None
    for perm in permutations(range(len(v1))):
        d = len(frozenset((perm[a], perm[b]) for (a, b) in e1) ^ e2)
        if best is None or d < best:
            best = d
            if best == 0: break
    return best

def main():
    fam = {"A": A, "B": B, "C": C, "D": D}
    info = {k: {"rank": rank(v), "width": width(v)} for k, v in fam.items()}
    rows = []
    keys = sorted(fam)
    for i in range(len(keys)):
        for j in range(i + 1, len(keys)):
            k1, k2 = keys[i], keys[j]
            d = distortion(graph(fam[k1]), graph(fam[k2]))
            gap = abs(info[k1]["rank"] - info[k2]["rank"])
            rows.append({"pair": f"{k1}-{k2}", "gap": gap, "delta": d,
                         "ratio": None if d is None or gap == 0 else round(d / gap, 3)})
    out = {"sets": info, "pairs": rows,
           "ratios": sorted({r["ratio"] for r in rows if r["ratio"] is not None})}
    print(json.dumps(out, indent=1))
    return out

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-022.json", "w"), indent=1)
