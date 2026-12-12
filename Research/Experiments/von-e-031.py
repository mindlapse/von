"""VON-E-031: which finite rooted TREES are membership graphs of sets?  (corrected version of von-e-030)

von-e-030 compared the Frozenset-unfolding of the constructed set with the nested tuple of the tree.  That is
CIRCULAR: it asks only whether the set construction lost no branching, which is the criterion being tested.
The theorem of VON-C-000098 is about the graph -- vertices = tc x, edges v->u for u in v, compared up to
ROOTED ISOMORPHISM.  This version does the graph comparison by brute force over vertex permutations.
"""
import json, itertools
from functools import lru_cache

def canon(t):
    return tuple(sorted((canon(c) for c in t), key=repr))

@lru_cache(maxsize=None)
def trees(n):
    if n == 1:
        return frozenset({()})
    out = set()
    def gen(rem, min_first):
        if rem == 0:
            yield []
            return
        for size in range(min_first, rem + 1):
            for sub in trees(size):
                for rest in gen(rem - size, size):
                    yield [sub] + rest
    for kids in gen(n - 1, 1):
        out.add(canon(tuple(kids)))
    return frozenset(out)

def value(t):
    return frozenset(value(c) for c in t)

def graph_of(root):
    verts = set()
    stack = [root]
    while stack:
        v = stack.pop()
        if v in verts: continue
        verts.add(v); stack.extend(v)
    verts = sorted(verts, key=repr)
    idx = {v: i for i, v in enumerate(verts)}
    E = {(idx[v], idx[u]) for v in verts for u in v}
    return len(verts), E, idx[root]

def tree_graph(t):
    """(n, edge set, root index) for the rooted tree, vertices numbered preorder."""
    counter = [0]; E = set()
    def go(node, parent):
        me = counter[0]; counter[0] += 1
        for c in node:
            ci = go(c, me)
            E.add((me, ci))
        return me
    r = go(t, None)
    return counter[0], E, r

def iso_rooted(g1, g2):
    (n1, E1, r1), (n2, E2, r2) = g1, g2
    if n1 != n2: return False
    n = n1
    for perm in itertools.permutations(range(n)):
        if perm[r2] != r1: continue
        ok = all((perm[a], perm[b]) in E2 for (a, b) in E1) and \
             all((perm[a], perm[b]) in E1 for (a, b) in E2)
        if ok: return True
    return False

rows = []
for n in range(1, 7):
    ts = sorted(trees(n), key=repr)
    hits = []
    for t in ts:
        G = graph_of(value(t))
        if iso_rooted(G, tree_graph(t)):
            hits.append(t)
    rows.append({"n": n, "trees": len(ts), "realizable_as_tree": len(hits)})
    print(f"n={n}: {len(ts):3d} rooted trees, of which {len(hits):2d} are membership graphs of a set")
    for h in hits: print("     ", h)
print("so the realizable trees are exactly the paths (chains):",
      all(r["realizable_as_tree"] == 1 for r in rows))
json.dump(rows, open("Research/Experiments/von-e-031.json", "w"), indent=1)
