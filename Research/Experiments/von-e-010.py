#!/usr/bin/env python3
"""VON-E-010: how many transitive hereditarily finite sets are there of each size?

A transitive set satisfies x ⊆ P(x), so there are only finitely many transitive sets of each size (unlike
arbitrary sets, where size-4 sets have unbounded rank).  This enumerates every HF set of rank < 6 — the full
level, 65536 + ... codes — filters by transitivity and buckets by cardinality.

The point is a possible correspondence: the number of topologies on an n-point set is 1, 1, 4, 29, 355, 6942, ...
If the transitive-set counts match, we have a representation bridge between finite topologies and material sets.
This script computes the counts and prints the comparison; it does not claim the correspondence is new or even
true — that is what the comparison is for.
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

def rank(n):
    return 0 if n == 0 else 1 + max(rank(e) for e in dec(n))

def is_transitive(n):
    ms = dec(n)
    return {z for m in ms for z in dec(m)} <= set(ms)

TOPOLOGIES = [1, 1, 4, 29, 355, 6942, 209527]   # topologies on n labelled points

def main():
    counts = {}
    trans_by_rank = {}
    for n in range(200000):
        if rank(n) >= 6:
            continue
        t = is_transitive(n)
        trans_by_rank[rank(n)] = trans_by_rank.get(rank(n), 0) + (1 if t else 0)
        if t:
            counts[len(dec(n))] = counts.get(len(dec(n)), 0) + 1
    sizes = sorted(counts)
    table = [{"size": s, "transitive_sets": counts[s],
              "topologies": TOPOLOGIES[s] if s < len(TOPOLOGIES) else None,
              "match": s < len(TOPOLOGIES) and counts[s] == TOPOLOGIES[s]} for s in sizes]
    print(json.dumps({"by_size": table, "by_rank": trans_by_rank}, indent=1))
    return table, trans_by_rank

if __name__ == "__main__":
    table, by_rank = main()
    with open("Research/Experiments/von-e-010.json", "w") as f:
        json.dump({"by_size": table, "by_rank": by_rank}, f, indent=1)
