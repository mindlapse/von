#!/usr/bin/env python3
"""VON-E-027: at fixed (rank, width), does the interior determine the edge count or transitivity?

`VON-C-000081` showed the interior is free but bounded, and invisible to the spectrum.  This script asks what it *does*
determine, by enumerating **every** set at a few small `(rank, width)` pairs, grouping by interior profile, and
reporting the edge count `Σ_v |v|` and transitivity for each.

If all sets sharing an interior agree on both, the interior is the right level of description.  If they disagree, the
interior is provably not enough — which would be the sharper negative result.
"""
import json
from itertools import combinations

EMPTY = frozenset()

def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)

def tc(s):
    seen, stack = set(), [s]
    while stack:
        c = stack.pop()
        if c in seen: continue
        seen.add(c); stack.extend(c)
    return seen

def profile(s):
    from collections import Counter
    cnt = Counter(rank(v) for v in tc(s))
    return tuple(cnt[i] for i in range(max(cnt) + 1))

def edges(s):
    return sum(len(v) for v in tc(s))

def is_transitive(s):
    return all(all(u in s for u in v) for v in s)

def candidates(levels, i):
    lower = [x for j in range(i) for x in levels[j]]
    out = []
    for size in range(1, len(lower) + 1):
        for combo in combinations(lower, size):
            t = frozenset(combo)
            if rank(t) == i:
                out.append(t)
    return out

def enumerate_sets(r, counts):
    """All sets with the prescribed level counts (up to the natural canonical form)."""
    results = set()

    def rec(i, levels):
        if i == r:
            top = frozenset(levels[r - 1])
            if rank(top) == r and len(tc(top)) == sum(counts):
                results.add(top)
            return
        cands = candidates(levels, i)
        for combo in combinations(cands, counts[i]):
            nl = dict(levels)
            nl[i] = list(combo)
            rec(i + 1, nl)

    rec(2, {0: [EMPTY], 1: [frozenset([EMPTY])]})
    return results

def main():
    rows = []
    for r, w in [(4, 6), (4, 7), (4, 8), (5, 7), (5, 8)]:
        # enumerate interior compositions
        parts = r - 2
        def comps(total, k):
            if k == 1:
                yield (total,); return
            for f in range(1, total - k + 2):
                for rest in comps(total - f, k - 1):
                    yield (f,) + rest
        for c in comps(w - 3, parts):
            counts = [1, 1] + list(c) + [1]
            if sum(counts) != w: continue
            sets = enumerate_sets(r, counts)
            if not sets: continue
            ec = sorted({edges(s) for s in sets})
            tr = {is_transitive(s) for s in sets}
            rows.append({"rank": r, "width": w, "interior": list(c), "sets": len(sets),
                         "edge_counts": ec, "transitive_values": sorted(tr)})
    out = {"rows": rows}
    print(json.dumps(rows, indent=1))
    return out

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-027.json", "w"), indent=1)
