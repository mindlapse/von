#!/usr/bin/env python3
"""VON-E-008: rank cost of the root-free closure.

For every hereditarily finite set of rank < 5, compute
  * its rank,
  * the rank of its root-free closure (transitive closure minus the set itself),
and check the Lean bound `rank (transClos x) <= rank x` (Von.rank_transClos_le) against the data, plus record
where it is tight.  Equality is expected exactly on the transitive sets, where the closure is the set itself.
"""
import json

def enc_from_elems(elems):
    return sum(1 << e for e in elems)

def dec(n):
    """The element codes of n are exactly its bit indices."""
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

def rank(n):
    if n == 0:
        return 0
    return 1 + max(rank(e) for e in dec(n))

def reach(x):
    """All codes reachable from x by membership steps (including x)."""
    seen, stack = {x}, [x]
    while stack:
        for e in dec(stack.pop()):
            if e not in seen:
                seen.add(e)
                stack.append(e)
    return seen

def transclos_rank(x):
    """rank of tc(x) minus {x}: the closure of the members."""
    members = reach(x) - {x}
    if not members:
        return 0
    # transClos x = the set whose elements are the members of tc(x) other than x
    return rank(enc_from_elems(sorted(members)))

def codes_below_rank(r, limit=200000):
    return [n for n in range(limit) if rank(n) < r]

def main():
    results, tight, violations = {}, [], []
    for r in range(0, 6):
        cs = codes_below_rank(r)
        pairs = [(c, rank(c), transclos_rank(c)) for c in cs]
        bad = [(c, rk, cl) for (c, rk, cl) in pairs if cl > rk]      # sharp bound: cl <= rk
        tight_r = [(c, rk, cl) for (c, rk, cl) in pairs if cl == rk]  # equality: the closed sets
        results[str(r)] = {"count": len(cs), "violations": len(bad), "tight": len(tight_r)}
        tight += [(r, c, rk, cl) for (c, rk, cl) in tight_r]
        violations += [(r, c, rk, cl) for (c, rk, cl) in bad]
    print(json.dumps({"per_rank": results, "violations": violations[:10],
                      "tight_examples": tight[:10], "tight_total": len(tight)}, indent=1))
    return results, tight, violations

if __name__ == "__main__":
    results, tight, violations = main()
    with open("Research/Experiments/von-e-008.json", "w") as f:
        json.dump({"per_rank": results, "tight_total": len(tight),
                   "violations": violations[:10],
                   "tight_examples": tight[:10]}, f, indent=1)
