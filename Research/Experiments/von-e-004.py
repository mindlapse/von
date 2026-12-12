#!/usr/bin/env python3
"""VON-E-004: level sizes, and whether the width |tc x| is determined by (rank x, card x).

Invariant: the Ackermann code determines the set, so every question about HF sets below a bound is a
question about `Nat` below that bound.  Decoding uses `dec n = {dec i | i in bitIndices n}` with memoisation.

Two questions, one pass:
  (1) cross-check `Von.card_hfRankEq`: |{rank = k}| should equal T(k+1) - T(k);
  (2) is |tc x| a function of (rank x, card x)?  Report the smallest collision.
"""
import json, sys
from functools import lru_cache

BOUND = 1 << 16            # all sets with rank < 5  (T(5) = 65536)

def tower(n):
    t = [0]
    for _ in range(n):
        t.append(2 ** t[-1])
    return t

T = tower(5)               # T[0..5] = 0, 1, 2, 4, 16, 65536  (T[6] = 2^65536, not materialised)

def bits(n):
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

@lru_cache(maxsize=None)
def elements(n):
    """The element codes of the set coded by `n`: `dec n = {dec i | i in bitIndices n}`, so the elements
    are exactly the bit indices.  No recursion needed — that is the point of the encoding."""
    return tuple(bits(n))

@lru_cache(maxsize=None)
def rank(n):
    e = elements(n)
    if not e:
        return 0
    r = 0
    for c in e:
        r = max(r, rank(c) + 1)
    return r

@lru_cache(maxsize=None)
def width(n):
    """|tc {n}|: the number of distinct sets reachable by descending membership, including n itself."""
    seen, stack = set(), [n]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(elements(x))
    return len(seen)

rows = []
for n in range(BOUND):
    rows.append((rank(n), len(elements(n)), width(n), n))

# (1) level sizes
levels = {}
for r, _, _, _ in rows:
    levels[r] = levels.get(r, 0) + 1
level_check = []
for k in sorted(levels):
    predicted = (T[k + 1] - T[k]) if k + 1 < len(T) else None
    level_check.append({"rank": k, "counted": levels[k], "T(k+1)-T(k)": predicted,
                        "ok": predicted == levels[k]})

# (2) width determined by (rank, card)?
groups = {}
for r, c, w, n in rows:
    groups.setdefault((r, c), set()).add(w)
collisions = [{"rank": r, "card": c, "widths": sorted(ws)}
              for (r, c), ws in sorted(groups.items()) if len(ws) > 1]
# smallest witnesses for the first collision
first = None
if collisions:
    r0, c0 = collisions[0]["rank"], collisions[0]["card"]
    wit = {}
    for r, c, w, n in rows:
        if r == r0 and c == c0 and w not in wit:
            wit[w] = n
    first = {"rank": r0, "card": c0, "witnesses": {str(w): n for w, n in sorted(wit.items())}}

out = {
    "experiment": "VON-E-004",
    "bound": BOUND,
    "tower": T,
    "level_sizes_match_theorem": all(x["ok"] for x in level_check),
    "level_table": level_check,
    "width_determined_by_rank_and_card": not collisions,
    "num_collisions": len(collisions),
    "first_collisions": collisions[:5],
    "smallest_witness": first,
}
print(json.dumps(out, indent=2))
with open("Research/Experiments/von-e-004.json", "w") as f:
    json.dump(out, f, indent=2)