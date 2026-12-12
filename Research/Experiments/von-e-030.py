"""VON-E-030: ***SUPERSEDED BY VON-E-031 -- THIS EXPERIMENT IS CIRCULAR AND ITS NUMBERS ARE MEANINGLESS.***
It compared the Frozenset-unfolding of the constructed set with the nested tuple of the tree, which asks only whether
the set construction lost no branching -- i.e. it tests the criterion against itself, not the graph.  See VON-E-031
for the vertex-level (graph isomorphism) version, which contradicts these numbers.

Original (invalid) docstring follows.

VON-E-030: which finite rooted trees are membership graphs of sets?

A set x's membership graph has vertices tc x and edges v -> u for u in v.  Its underlying undirected graph
("set graph", Omodeo-Policriti-Tomescu 2017) is what the sets-graphs programme studies.  A basic question:
given a finite rooted tree, is it the membership graph of some hereditarily finite set?

Candidate criterion (from Mostowski/extensionality): a node's value is {values of children}, so two siblings
with ISOMORPHIC subtrees would get the SAME value, and the set would then have fewer elements than the tree has
children -- the tree collapses.  Conversely, if no two siblings have isomorphic subtrees, the construction
node -> frozenset(children) realises the tree exactly.

We test the criterion by construction: build the set, then compare the canonical form of its membership graph
with the canonical form of the tree.
"""
import json, itertools
from functools import lru_cache

# trees as nested tuples of children, canonical order by (hash, then repr)
def canon(t):
    return tuple(sorted((canon(c) for c in t), key=repr))

@lru_cache(maxsize=None)
def trees(n):
    """All rooted trees with n nodes, up to isomorphism (canonical nested tuples)."""
    if n == 1:
        return frozenset({()})
    out = set()
    # partitions of n-1 into child subtree sizes, children sorted canonically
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
    """The set built from the tree: frozenset of children's values."""
    return frozenset(value(c) for c in t)

def membership_graph(root_value):
    seen, stack = {}, [root_value]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen[v] = frozenset(v)
        stack.extend(v)
    return seen

def graph_canon(root_value):
    """Canonical form of the rooted membership graph (up to iso)."""
    seen = {}
    def go(v):
        if v in seen:
            return seen[v]
        r = canon(tuple(sorted((go(c) for c in v), key=repr)))
        seen[v] = r
        return r
    return go(root_value)

def no_iso_siblings(t):
    if len({canon(c) for c in t}) != len(t):
        return False
    return all(no_iso_siblings(c) for c in t)

rows = []
for n in range(1, 8):
    ts = sorted(trees(n), key=repr)
    real, pred, mism = 0, 0, []
    for t in ts:
        g = graph_canon(value(t))
        realizable = (g == canon(t))
        p = no_iso_siblings(t)
        real += realizable
        pred += p
        if realizable != p:
            mism.append((t, realizable, p))
    rows.append({"n": n, "trees": len(ts), "realizable": real,
                 "criterion_says": pred, "mismatches": len(mism)})
    print(f"n={n}: {len(ts):3d} trees, realizable {real:3d}, criterion {pred:3d}, mismatches {len(mism)}")
    if mism:
        for t, r, p in mism[:3]:
            print("   counterexample:", t, "realizable", r, "criterion", p)
print("criterion holds for all n<=7:", all(r["mismatches"] == 0 for r in rows))
json.dump(rows, open("Research/Experiments/von-e-030.json", "w"), indent=1)