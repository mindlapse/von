#!/usr/bin/env python3
"""VON-E-021: test the additive distortion bound with SYMBOLIC sets (no Ackermann codes).

The flaw VON-E-020 exposed: enumerating `x < N` by code restricts to tiny *rank*, because the code of a rank-r chain
is a tower of twos (2^65536 already at rank 5).  So E-018/E-019/E-020 only ever tested gap <= 1 at widths <= 8 --
the bound was never tested where it could plausibly fail.

Here sets are built symbolically as nested frozensets, so width and rank are independent knobs.  We construct sets
of identical width but ranks differing by as much as possible, and compute d exactly.
"""
import json
from itertools import permutations

EMPTY = frozenset()

def chain(n):
    """rank n-1, width n"""
    s = EMPTY
    for _ in range(n - 1):
        s = frozenset([s])
    return s

def tc(s):
    seen, stack = set(), [s]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        stack.extend(cur)
    return seen

def width(s):
    return len(tc(s))

def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)

def graph(s):
    vs = sorted(tc(s), key=lambda z: (rank(z), len(tc(z)), repr(z)))
    idx = {v: i for i, v in enumerate(vs)}
    edges = frozenset((idx[v], idx[u]) for v in vs for u in v)
    return vs, edges

def distortion(g1, g2):
    (v1, e1), (v2, e2) = g1, g2
    n = len(v1)
    if n != len(v2):
        return None
    best = None
    for perm in permutations(range(n)):
        d = len(frozenset((perm[a], perm[b]) for (a, b) in e1) ^ e2)
        if best is None or d < best:
            best = d
            if best == 0:
                break
    return best

def levels_of_rank(r, counts):
    """Build a set with prescribed rank r and per-level counts (level 0 = {empty})."""
    levels = [[EMPTY]]
    for i in range(1, r + 1):
        prev = [x for lv in levels for x in lv]
        need = counts[i] if i < len(counts) else 1
        made = []
        from itertools import combinations
        for size in range(1, len(prev) + 1):
            for combo in combinations(prev, size):
                cand = frozenset(combo)
                if rank(cand) == i and cand not in made:
                    made.append(cand)
                if len(made) >= need:
                    break
            if len(made) >= need:
                break
        levels.append(made[:need])
    top = frozenset(levels[r][:1])
    return top

def build(w, r):
    """A set of width exactly w and rank exactly r (w >= r+1 >= 3).

    Start from the chain c_0 = empty, c_{i+1} = {c_i} (rank r, width r+1), then add members to the top whose rank is
    at most r-1, so the rank stays r while each new member contributes exactly one new node.
    """
    from itertools import combinations
    nodes = [EMPTY]
    for _ in range(r):
        nodes.append(frozenset([nodes[-1]]))       # c_0 .. c_r
    top = set(nodes[r])
    assert rank(frozenset(top)) == r and width(frozenset(top)) == r + 1
    need = w - (r + 1)
    if need == 0:
        return frozenset(top)
    lower = nodes[:r - 1]                          # c_0 .. c_{r-2}: rank <= r-2, so {..} has rank <= r-1
    for size in range(1, len(lower) + 1):
        for combo in combinations(lower, size):
            if need <= 0:
                return frozenset(top)
            pad = frozenset(combo)
            if pad in top or rank(pad) > r - 1:
                continue
            cand = frozenset(top | {pad})
            if rank(cand) == r and width(cand) == width(frozenset(top)) + 1:
                top = set(cand)
                need -= 1
    return frozenset(top) if need <= 0 else None


def main():
    rows, violations = [], []
    for w in (5, 6, 7, 8):
        x = chain(w)                               # rank w-1, width w
        for r in range(2, w - 1):
            y = build(w, r)
            if y is None or width(y) != w or rank(y) != r:
                continue
            d = distortion(graph(x), graph(y))
            gap = abs(rank(x) - rank(y))
            rows.append({"width": w, "rank_x": rank(x), "rank_y": rank(y), "gap": gap,
                         "delta": d, "slack": None if d is None else d - gap})
            if d is not None and d < gap:
                violations.append(rows[-1])
    out = {"rows": rows, "violations": violations, "violation_count": len(violations)}
    print(json.dumps(out, indent=1))
    return out


if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-021.json", "w"), indent=1)