#!/usr/bin/env python3
"""VON-E-026: which interior profiles are realisable at a fixed (rank, width)?

`VON-C-000080` pinned a profile's endpoints (`a_0 = a_1 = a_r = 1`), so the only free data is the interior
`(a_2, …, a_{r-1})`.  This script asks how free it is at fixed `(rank, width)`.

Realisation rule (from `VON-C-000079`): level `i` consists of pairwise **distinct** subsets of the levels below whose
maximum member rank is `i-1`; the top is the single set collecting every node of level `r-1` (uniqueness is forced).
A count vector is realisable iff such nodes can be found level by level.
"""
import json
from itertools import combinations

EMPTY = frozenset()

def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)

def gen_level(levels, i, limit):
    """Up to `limit` distinct sets of rank exactly i from the levels below (early stop)."""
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

def realisable(counts):
    """Try to realise the level counts; return the set or None."""
    r = len(counts) - 1
    levels = {0: [EMPTY]}
    for i in range(1, r + 1):
        nodes = gen_level(levels, i, counts[i])
        if len(nodes) < counts[i]:
            return None
        levels[i] = nodes[:counts[i]]
    top = levels[r][0]
    return top if len(levels[r]) == 1 else None

def compositions(total, parts, lo=1):
    """compositions of `total` into `parts` positive integers"""
    if parts == 1:
        if total >= lo:
            yield (total,)
        return
    for first in range(lo, total - lo * (parts - 1) + 1):
        for rest in compositions(total - first, parts - 1, lo):
            yield (first,) + rest

def main():
    rows = []
    for r in range(3, 6):
        for w in range(r + 1, r + 8):
            interior_len = r - 2                     # a_2 .. a_{r-1}
            if interior_len < 1:
                continue
            ok = []
            for comp in compositions(w - 3, interior_len):
                counts = [1, 1] + list(comp) + [1]
                if sum(counts) != w:
                    continue
                if realisable(counts) is not None:
                    ok.append(list(comp))
            if ok:
                rows.append({"rank": r, "width": w, "interiors": ok, "count": len(ok)})
    out = {"rows": rows,
           "summary": [{"rank": x["rank"], "width": x["width"], "count": x["count"]} for x in rows]}
    print(json.dumps(out["summary"], indent=None))
    json.dump(out, open("Research/Experiments/von-e-026.json", "w"), indent=1)
    return out

if __name__ == "__main__":
    main()
