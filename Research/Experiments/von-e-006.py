#!/usr/bin/env python3
"""VON-E-006: the maximum width at fixed rank.

Conjecture (from the argument `tc x = {x} u U_{y in x} tc y` with every `tc y` inside `V_r`):

    M(r) := max { |tc x| : rank x = r }  =  1 + T r

which is enormously smaller than the `T (r+1)` bound of VON-C-000040.  Candidate extremal set: `V_r` itself
(the set of all sets of rank < r, code `2^(T r) - 1`), which is transitive so `tc (V_r) = V_r` and
`|tc| = T r`; adding the set itself gives `1 + T r`.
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
def width(n):
    seen, stack = set(), [n]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(bits(x))
    return len(seen)

best = {}
for n in range(BOUND):
    r = rank(n)
    w = width(n)
    if r not in best or w > best[r][1]:
        best[r] = (n, w)

table = []
for r in sorted(best):
    code, w = best[r]
    predicted = 1 + T[r]
    v_r = (2 ** T[r]) - 1 if r < 5 else None
    table.append({
        "rank": r,
        "max_width": w,
        "1 + T(r)": predicted,
        "agrees": w == predicted,
        "argmax_code": code,
        "V_r_code": v_r,
        "argmax_is_V_r": v_r is not None and code == v_r,
        "T(r+1)_bound": T[r + 1] if r + 1 < len(T) else None,
    })

out = {
    "experiment": "VON-E-006",
    "bound": BOUND,
    "tower": T,
    "max_width_equals_one_plus_tower": all(x["agrees"] for x in table),
    "table": table,
}
print(json.dumps(out, indent=2))
with open("Research/Experiments/von-e-006.json", "w") as f:
    json.dump(out, f, indent=2)
