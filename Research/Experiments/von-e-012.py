#!/usr/bin/env python3
"""VON-E-012: which transitive sets satisfy rank x = |x|?

The chain 0 = V_0 has |V_0| = 0 = rank, V_1 = {∅} has 1 = 1, V_2 = {∅,{∅}} has 2 = 2 — but V_3 = P(V_2) has
FOUR elements and rank 3, so the full levels stop attaining equality at r = 3.  The extremal sets must be
something else: the "towers" whose elements are exactly the earlier ones.  This script enumerates every
transitive set of rank < 6 with rank = size and reports them, checking whether the tower hypothesis holds.
"""
import json

def dec(n):
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

_rank = {}
def rank(n):
    if n in _rank:
        return _rank[n]
    _rank[n] = 0 if n == 0 else 1 + max(rank(e) for e in dec(n))
    return _rank[n]

def is_transitive(n):
    ms = dec(n)
    return {z for m in ms for z in dec(m)} <= set(ms)

def tower(r):
    """{V_0, ..., V_{r-1}} as a code."""
    vs, cur = [], 0
    for _ in range(r):
        vs.append(cur)
        cur = sum(1 << e for e in vs)
    # after the loop, cur = code of {V_0..V_{r-1}}
    return cur

def tower_list(r):
    vs, cur = [], 0
    for _ in range(r):
        vs.append(cur)
        cur = sum(1 << e for e in vs)
    return cur

def main():
    hits = []
    for n in range(200000):
        if rank(n) >= 6:
            continue
        if is_transitive(n) and rank(n) == len(dec(n)):
            hits.append((n, rank(n), len(dec(n))))
    towers = {tower_list(r): r for r in range(0, 6)}
    rows = [{"code": c, "rank": r, "size": s, "is_tower": c in towers, "tower_of": towers.get(c)}
            for (c, r, s) in hits]
    print(json.dumps({"count": len(rows), "hits": rows[:12],
                      "all_are_towers": all(x["is_tower"] for x in rows),
                      "tower_codes": sorted(towers.items())}, indent=1))
    return rows

if __name__ == "__main__":
    rows = main()
    with open("Research/Experiments/von-e-012.json", "w") as f:
        json.dump(rows, f, indent=1)
