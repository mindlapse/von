"""VON-E-195 — rank-bounded enumeration: a better instrument than size-bounded.

Every enumeration in this arc enumerated HF sets by CLOSURE SIZE by taking subsets of a pool, which is doubly exponential and walls at size 6.  But the
natural stratification of HF sets is by RANK, and it is exactly cheap: the sets of rank <= h+1 are the subsets of the sets of rank <= h, so their count is
`2^(count at h)` = 1, 2, 4, 16, 65536, ...  Rank <= 4 is 65536 sets — computable — and it contains sets with 16 members, which is where the
`k <= 2↑↑(rank-1)` corollary becomes TIGHT.

This builds the rank strata and checks the corollary at rank 4, which the size-bounded enumeration could never reach.
"""
import json
from itertools import combinations

N_STRATA = 4


def build_strata(n):
    """strata[h] = all HF sets of rank exactly h (as nested frozensets)."""
    strata = {0: [frozenset()]}
    lower = [frozenset()]                      # all sets of rank < h
    counts = {0: 1}
    for h in range(1, n + 1):
        out = []
        for size in range(0, len(lower) + 1):
            for combo in combinations(lower, size):
                out.append(frozenset(combo))
        strata[h] = out
        counts[h] = len(out)
        lower = lower + out                    # sets of rank < h+1
        if len(out) > 200000:
            break
    return strata, counts


def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)


strata, counts = build_strata(N_STRATA)
report = {"counts_by_rank": counts,
          "cumulative": {h: sum(counts[i] for i in range(h + 1)) for h in counts}}
# max members by rank, and the tower bound
maxmem = {}
for h, ss in strata.items():
    if not ss:
        continue
    maxmem[h] = max(len(s) for s in ss)


def tower(h):
    t = 0
    for _ in range(h):
        t = 2 ** t if t else 1
    return t


report["max_members_by_rank"] = maxmem
report["tower_bound_2_up_up"] = {h: 2 ** tower(h - 1) if h >= 1 else 1 for h in maxmem}
report["tight_at_every_rank"] = all(maxmem[h] == (2 ** tower(h - 1) if h >= 1 else 1) for h in maxmem)
print(json.dumps(report, indent=2)[:900])
json.dump(report, open("von-e-195.json", "w"), indent=2)
