#!/usr/bin/env python3
"""VON-E-014: does the initial-segment property characterise transitivity?

`Von.exists_mem_rank_eq_of_transitive` proves: a transitive set of rank r has a member of every rank 0..r-1 — its
member-ranks form an *initial segment*.  This script asks the converse: if the member-ranks of x are exactly
{0, 1, ..., rank x - 1}, must x be transitive?

Searches all HF sets of rank < 5 for non-transitive sets whose member-ranks are an initial segment, and reports the
smallest.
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

_r = {}
def rank(n):
    if n in _r:
        return _r[n]
    _r[n] = 0 if n == 0 else 1 + max(rank(e) for e in dec(n))
    return _r[n]

def is_transitive(n):
    ms = dec(n)
    return {z for m in ms for z in dec(m)} <= set(ms)

def initial_segment(n):
    """member-ranks of n form exactly {0,...,rank n - 1}."""
    ms = dec(n)
    if rank(n) == 0:
        return True
    return {rank(m) for m in ms} == set(range(rank(n)))

def main():
    tot = 0
    bad = []
    for n in range(200000):
        if rank(n) >= 5:
            continue
        tot += 1
        if initial_segment(n) and not is_transitive(n):
            bad.append((n, rank(n), sorted(rank(m) for m in dec(n))))
    print(json.dumps({"sets": tot, "nontransitive_with_initial_segment": len(bad),
                      "smallest": bad[0] if bad else None,
                      "first_five": bad[:5]}, indent=1))
    return bad

if __name__ == "__main__":
    bad = main()
    with open("Research/Experiments/von-e-014.json", "w") as f:
        json.dump({"count": len(bad), "first": bad[:5]}, f, indent=1)
