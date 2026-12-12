#!/usr/bin/env python3
"""VON-E-011: is the enumeration of transitive sets complete, i.e. is rank x <= |x| for transitive x?

The level enumeration of VON-E-010 can only see sets of bounded rank, but a set of size n could in principle have
unbounded rank.  If rank x <= |x| for transitive x, then "transitive sets of size n" are exactly "transitive sets of
size n and rank <= n", and the per-size counts become provable rather than provisional.

This script computes, for every transitive set of rank < 6, the maximum rank observed at each size, and checks
whether rank ever exceeds size.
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

def main():
    max_rank = {}
    violations = []
    for n in range(200000):
        if rank(n) >= 6:
            continue
        if is_transitive(n):
            s, r = len(dec(n)), rank(n)
            max_rank[s] = max(max_rank.get(s, 0), r)
            if r > s:
                violations.append((n, s, r))
    by_size = [{"size": s, "max_rank": max_rank[s], "rank_le_size": max_rank[s] <= s}
               for s in sorted(max_rank)]
    print(json.dumps({"by_size": by_size, "violations": violations[:5],
                      "count_violations": len(violations)}, indent=1))
    return by_size, violations

if __name__ == "__main__":
    by_size, violations = main()
    with open("Research/Experiments/von-e-011.json", "w") as f:
        json.dump({"by_size": by_size, "violations": violations[:5]}, f, indent=1)
