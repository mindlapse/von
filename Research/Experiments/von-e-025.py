#!/usr/bin/env python3
"""VON-E-025: a direct (width, rank) construction — the missing two-knob instrument.

`VON-C-000078` found the level-count profile survey degenerate on `V₅` because rank ≤ 4 there while width reaches 17, and
`VON-C-000069` lost three distortion experiments to the same problem.  This script builds sets **directly from a target
`(rank, width)`**, so the two knobs are chosen independently wherever the pair is feasible.

Construction.  Level `i` = the elements of `tc x` of rank `i`.  Every node of rank `i` is a subset of the nodes of rank
`< i` whose maximum member rank is `i-1`.  Fix:
  * level 0 = `{∅}` (always, uniquely);
  * level 1 = `{{∅}}` (always, uniquely — no other rank-1 set exists);
  * levels 2..r-1 : a chain prefix plus as many extra nodes as the closure budget allows;
  * level r : a **single** top containing every node of rank r-1 (uniqueness is forced: a second rank-r node would be
    unreachable from the top, so it would not lie in the closure).

The script reports the feasible region as a table, which is itself the mathematical content: rank and width bound each
other, so the knobs are independent only inside that region.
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

def gen_nodes(levels, i, limit):
    """Up to `limit` sets of rank exactly `i`, built lazily (early stop avoids the 2^n blowup)."""
    lower = [x for j in range(i) for x in levels[j]]
    out = []
    for size in range(1, len(lower) + 1):
        for combo in combinations(lower, size):
            s = frozenset(combo)
            if rank(s) == i:
                out.append(s)
                if len(out) >= limit:
                    return out
    return out


def realise(r, w):
    """A set of rank exactly r and width exactly w, or None if the pair is infeasible."""
    if r < 0 or w < r + 1:
        return None
    if r == 0:
        return EMPTY if w == 1 else None
    levels = {0: [EMPTY], 1: [frozenset([EMPTY])]}
    if r == 1:
        return levels[1][0] if w == 2 else None
    # budget the nodes: one per rank 2..r-2, the remainder at rank r-1
    remainder = w - 1 - 1 - (r - 2) - 1          # minus level 0, level 1, chain prefix, top
    if remainder < 0:
        return None
    need = {i: 1 for i in range(2, r - 1)}
    need[r - 1] = remainder + 1
    for i in range(2, r):
        nodes = gen_nodes(levels, i, need[i])
        if len(nodes) < need[i]:
            return None
        levels[i] = nodes[:need[i]]
    top = frozenset(levels[r - 1])
    if rank(top) != r or len(tc(top)) != w:
        return None
    return top


def main():
    rows = []
    for r in range(0, 7):
        widths = []
        for w in range(1, 26):
            s = realise(r, w)
            if s is not None and rank(s) == r and len(tc(s)) == w:
                widths.append(w)
        rows.append({"rank": r, "feasible_widths": widths,
                     "min": min(widths) if widths else None,
                     "max": max(widths) if widths else None})
    out = {"rows": rows,
           "note": "feasible (rank, width) region by direct construction; width >= rank+1 is necessary"}
    print(json.dumps(out, indent=1))
    return out

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-025.json", "w"), indent=1)