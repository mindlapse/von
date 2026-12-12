#!/usr/bin/env python3
"""VON-E-007: the height of (V_r, subset) — longest subset-chains inside a level.

`rank` does NOT bound chain length (`{{∅}}` and `{{∅},∅}` are comparable with equal rank), so the height is
not obvious.  Prediction: a chain of sets of rank < r has all its members inside `V_{r-1}` once you exclude
the top-set option, so the height is `T(r-1) + 1`.

Uses `VON-C-000046`: on a chain, code order = inclusion order, and `⊆` on codes is bitwise containment, so the
whole poset is the submask order on naturals.  Longest chain ending at `n` is a DP over submasks.
"""
import json
from functools import lru_cache

BOUND = 1 << 16          # codes < 65536 = all sets of rank < 5
DP_BOUND = 1 << 16

def tower(n):
    t = [0]
    for _ in range(n):
        t.append(2 ** t[-1])
    return t

T = tower(5)             # 0,1,2,4,16,65536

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

# longest ⊆-chain ending at n, over proper submasks
@lru_cache(maxsize=None)
def chain_end(n):
    """Longest ⊆-chain ending at `n`.  The submask loop MUST include 0: every chain may start at `∅`, and
    omitting it undercounts every such chain by one (the bug this comment replaces)."""
    if n == 0:
        return 1
    best = 0
    sub = (n - 1) & n
    while True:
        best = max(best, chain_end(sub))
        if sub == 0:
            break
        sub = (sub - 1) & n
    return best + 1

# height of V_r = max chain_end(n) over rank(n) < r  (codes < T(r) available up to T(5))
table = []
for r in range(1, 6):
    if r >= len(T):
        break
    lim = T[r]
    if lim > DP_BOUND:
        table.append({"r": r, "skipped": f"T({r}) = {lim} exceeds DP bound {DP_BOUND}"})
        continue
    best = 0
    arg = None
    for n in range(lim):
        c = chain_end(n)
        if c > best:
            best, arg = c, n
    table.append({
        "r": r,
        "height": best,
        "T(r-1)+1": T[r - 1] + 1,
        "agrees": best == T[r - 1] + 1,
        "argmax_code": arg,
    })

out = {
    "experiment": "VON-E-007",
    "bound": DP_BOUND,
    "tower": T,
    "table": table,
}
print(json.dumps(out, indent=2))
with open("Research/Experiments/von-e-007.json", "w") as f:
    json.dump(out, f, indent=2)
