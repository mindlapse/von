#!/usr/bin/env python3
"""VON-E-005: the closure-overlap defect, and how width is bounded by rank.

defect x := sum_{y in x} |tc y| - |union_{y in x} tc y|

`|tc x| = 1 + |union_{y in x} tc y|` is immediate from tc x = {x} u U, so the defect measures how much the
element closures overlap.  Questions:
  (1) is |tc x| <= T(rank x + 1)?   (the bound via tc x subset V_{rank x + 1})
  (2) is defect determined by (rank, card, |tc|)?
  (3) smallest sets attaining |tc x| = T(rank x + 1)?
"""
import json
from functools import lru_cache

BOUND = 1 << 16

def tower(n):
    t = [0]
    for _ in range(n):
        t.append(2 ** t[-1])
    return t

T = tower(5)   # 0,1,2,4,16,65536

def bits(n):
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

@lru_cache(maxsize=None)
def rank(n):
    e = bits(n)
    return 0 if not e else 1 + max(rank(i) for i in e)

@lru_cache(maxsize=None)
def closure(n):
    seen, stack = set(), [n]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(bits(x))
    return frozenset(seen)

def defect(n):
    e = bits(n)
    union = set()
    total = 0
    for y in e:
        c = closure(y)
        union |= c
        total += len(c)
    return total - len(union)

rows = []
for n in range(BOUND):
    cl = closure(n)
    rows.append({"code": n, "rank": rank(n), "card": len(bits(n)),
                 "width": len(cl), "defect": defect(n)})

# (1) width <= T(rank+1)
violations = [r for r in rows if r["rank"] + 1 < len(T) and r["width"] > T[r["rank"] + 1]]
tight = [r for r in rows if r["rank"] + 1 < len(T) and r["width"] == T[r["rank"] + 1]]

# (2) defect determined by (rank, card, width)?
groups = {}
for r in rows:
    groups.setdefault((r["rank"], r["card"], r["width"]), set()).add(r["defect"])
collisions = [{"key": list(k), "defects": sorted(v)} for k, v in sorted(groups.items()) if len(v) > 1]

# (3) smallest tight sets per rank
smallest_tight = []
for k in sorted({r["rank"] for r in tight}):
    cand = [r for r in tight if r["rank"] == k]
    smallest_tight.append({"rank": k, "bound": T[k + 1], "smallest_code": cand[0]["code"],
                           "count": len(cand)})

# defect distribution at the smallest collision
first = None
if collisions:
    key = tuple(collisions[0]["key"])
    first = {"key": collisions[0]["key"],
             "witnesses": [{"code": r["code"], "defect": r["defect"]}
                           for r in rows if (r["rank"], r["card"], r["width"]) == key][:6]}

out = {
    "experiment": "VON-E-005",
    "bound": BOUND,
    "tower": T,
    "width_le_tower_rank_plus_1": len(violations) == 0,
    "num_violations": len(violations),
    "tight_sets_by_rank": smallest_tight,
    "defect_determined_by_rank_card_width": not collisions,
    "num_defect_collisions": len(collisions),
    "first_defect_collisions": collisions[:5],
    "first_collision_witnesses": first,
}
print(json.dumps(out, indent=2))
with open("Research/Experiments/von-e-005.json", "w") as f:
    json.dump(out, f, indent=2)
