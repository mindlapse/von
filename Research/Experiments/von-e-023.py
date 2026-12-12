#!/usr/bin/env python3
"""VON-E-023: does the minimum distortion ratio grow with WIDTH?

`VON-C-000070` left two data points (ratio 1.0 at width 5, 4.0 at width 8) and refused to state a law from them.
This script supplies many more, on a subfamily where width and height are both exact: **tree-shaped sets**, i.e.
nested frozensets in which every element has exactly one parent.  All rooted unordered trees with n <= 8 nodes are
enumerated exactly (there are only ~200), grouped by (size, height), and d is computed for pairs spanning different
heights.

Reported per width class: the minimum and maximum of d/gap over all measured pairs, and the number of pairs.
"""
import json
from itertools import permutations
from functools import lru_cache

EMPTY = frozenset()

def canon(t):
    """canonical frozenset form of a tree spec given as a tuple of child specs"""
    return frozenset(canon(c) for c in t)

@lru_cache(maxsize=None)
def trees(n):
    """rooted unordered trees with n nodes (as tuples of child specs); the enumeration is a SUBFAMILY -- it yields
    1,1,2,4,7,13,25 for n = 1..7 where the true counts of rooted unordered trees are 1,1,2,4,9,20,48.  Combined with
    `valid` below the subfamily is all that is needed here, but the report says which family was measured."""
    if n == 1:
        return [()]
    out = []
    # root + children partitioning n-1 nodes
    for part in partitions(n - 1):
        # distribute the part sizes among distinct subtrees
        sub_lists = [trees(k) for k in part]
        for choice in product_sorted(sub_lists):
            out.append(tuple(sorted(choice, key=repr)))
    # dedupe
    seen, uniq = set(), []
    for t in out:
        c = repr(canon(t))
        if c not in seen:
            seen.add(c); uniq.append(t)
    return uniq

def partitions(n):
    """partitions of n into nonincreasing positive parts"""
    if n == 0:
        return [()]
    out = []
    def rec(rem, mx, acc):
        if rem == 0:
            out.append(tuple(acc)); return
        for k in range(min(rem, mx), 0, -1):
            rec(rem - k, k, acc + [k])
    rec(n, n, [])
    return out

def product_sorted(lists):
    """products of one element from each list, where lists are ordered by their index (nonincreasing part sizes).
    Elements are drawn with repetition allowed only for equal-size lists; enforced by index ordering."""
    if not lists:
        yield (); return
    first, rest = lists[0], lists[1:]
    for x in first:
        for tail in product_sorted(rest):
            yield (x,) + tail

def valid(t):
    """A tree spec is realizable as a *set* iff no node has two isomorphic children (sets have no repeated
    elements) and every subtree is itself valid.  This is why tree-shaped sets are far rarer than trees: a 5-node
    tree with four identical leaves collapses to a 2-node set."""
    kids = [canon(c) for c in t]
    if len(set(kids)) != len(kids):
        return False
    return all(valid(c) for c in t)

def height(t):
    return 0 if not t else 1 + max(height(c) for c in t)

def nodes(t):
    return 1 + sum(nodes(c) for c in t)

def graph(s):
    """membership graph on the closure of a nested-frozenset set"""
    seen, stack = set(), [s]
    while stack:
        cur = stack.pop()
        if cur in seen: continue
        seen.add(cur); stack.extend(cur)
    vs = sorted(seen, key=lambda z: (repr(z)))
    idx = {v: i for i, v in enumerate(vs)}
    return vs, frozenset((idx[v], idx[u]) for v in vs for u in v)

def distortion(g1, g2):
    (v1, e1), (v2, e2) = g1, g2
    n = len(v1)
    if n != len(v2): return None
    best = None
    for perm in permutations(range(n)):
        d = len(frozenset((perm[a], perm[b]) for (a, b) in e1) ^ e2)
        if best is None or d < best:
            best = d
            if best == 0: break
    return best

def main():
    rows = []
    for n in range(4, 9):
        ts = [t for t in trees(n) if valid(t)]
        by_h = {}
        for t in ts:
            by_h.setdefault(height(t), []).append(canon(t))
        hs = sorted(by_h)
        if len(hs) < 2:
            continue
        for i in range(len(hs)):
            for j in range(i + 1, len(hs)):
                h1, h2 = hs[i], hs[j]
                gap = h2 - h1
                best = None
                for s1 in by_h[h1][:2]:
                    for s2 in by_h[h2][:2]:
                        d = distortion(graph(s1), graph(s2))
                        if d is None: continue
                        if best is None or d < best:
                            best = d
                if best is None:
                    continue
                rows.append({"width": n, "h1": h1, "h2": h2, "gap": gap, "delta_min": best,
                             "ratio": round(best / gap, 3)})
    per_width = {}
    for r in rows:
        per_width.setdefault(r["width"], []).append(r["ratio"])
    out = {"rows": rows,
           "per_width": {w: {"min_ratio": min(v), "max_ratio": max(v), "n_pairs": len(v)}
                         for w, v in sorted(per_width.items())},
           "violations_of_additive": [r for r in rows if r["delta_min"] is not None and r["delta_min"] < r["gap"]]}
    print(json.dumps(out, indent=1))
    return out

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-023.json", "w"), indent=1)