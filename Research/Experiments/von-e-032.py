"""VON-E-032: the two classical families -- Zermelo numerals (paths) and von Neumann numerals (cliques).

VON-E-031 showed the only TREE-shaped membership graphs are the Zermelo numerals (chains).  The other classical
encoding of the naturals is the von Neumann one, n = {0, ..., n-1}.  Claim: its membership graph is the
COMPLETE graph on n+1 vertices (a clique), so the two classical numerals are exactly the two classical
extremal set graphs -- paths and cliques.  Checked here directly, plus the edge count against C(n+1, 2).
"""
import json
from math import comb

def zermelo(n):        # n+1 = {n}
    s = frozenset()
    for _ in range(n):
        s = frozenset([s])
    return s

def neumann(n):        # n = {0, ..., n-1}
    acc, out = frozenset(), []
    for i in range(n):
        out.append(acc)
        acc = frozenset(out)
    return acc

def graph(root):
    verts, stack = set(), [root]
    while stack:
        v = stack.pop()
        if v in verts: continue
        verts.add(v); stack.extend(v)
    E = sum(len(v) for v in verts)
    pairs = comb(len(verts), 2)
    return len(verts), E, pairs

rows = []
for n in range(0, 6):
    zV, zE, _ = graph(zermelo(n))
    nV, nE, nP = graph(neumann(n))
    rows.append({"n": n, "zermelo": {"V": zV, "E": zE}, "neumann": {"V": nV, "E": nE, "clique_E": nP}})
    print(f"n={n}: Zermelo V={zV} E={zE} (path: E=V-1={zV-1})   "
          f"von Neumann V={nV} E={nE} (clique: E=C(V,2)={nP})")
print("Zermelo always a path:", all(r["zermelo"]["E"] == r["zermelo"]["V"] - 1 for r in rows))
print("von Neumann always a clique:", all(r["neumann"]["E"] == r["neumann"]["clique_E"] for r in rows))
json.dump(rows, open("Research/Experiments/von-e-032.json", "w"), indent=1)
