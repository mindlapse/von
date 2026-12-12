#!/usr/bin/env python3
"""VON-E-015: how much does the spectrum of the membership matrix know?

`Von.memMatrixTC_charpoly_eq_X_pow` and `Von.minpoly_eq_X_pow_of_memChain` say the characteristic and minimal
polynomials of the membership matrix are exactly `X ^ |tc x|` and `X ^ (rank x + 1)`.  So the *pair of spectra*
carries exactly the pair `(width, rank)` — nothing more, nothing less.

This asks the converse question: what does `(width, rank)` fail to determine?  Specifically, does it determine the
cardinality?  If some `(rank, width)` pair is shared by sets of different sizes, then the spectrum of the
membership matrix cannot recover even how many elements the set has.
"""
import json
from collections import defaultdict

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

def reach(x):
    seen, stack = {x}, [x]
    while stack:
        for e in dec(stack.pop()):
            if e not in seen:
                seen.add(e)
                stack.append(e)
    return seen

def is_transitive(n):
    ms = dec(n)
    return {z for m in ms for z in dec(m)} <= set(ms)

def main():
    by_pair = defaultdict(set)      # (rank, width) -> set of cardinalities
    examples = {}
    total = 0
    for n in range(200000):
        if rank(n) >= 6:
            continue
        total += 1
        r, w, c = rank(n), len(reach(n)), len(dec(n))
        by_pair[(r, w)].add(c)
        if len(by_pair[(r, w)]) > 1 and (r, w) not in examples:
            examples[(r, w)] = n
    ambiguous = {k: sorted(v) for k, v in by_pair.items() if len(v) > 1}
    report = {
        "sets": total,
        "distinct_spectra": len(by_pair),
        "spectra_with_multiple_cards": len(ambiguous),
        "worst": sorted(ambiguous.items(), key=lambda kv: -len(kv[1]))[:5],
        "smallest_witness": min(examples.values()) if examples else None,
        "smallest_witness_pair": min(examples.items(), key=lambda kv: kv[1]) if examples else None,
    }
    print(json.dumps(report, indent=1, default=str))
    return report

if __name__ == "__main__":
    r = main()
    with open("Research/Experiments/von-e-015.json", "w") as f:
        json.dump(r, f, indent=1, default=str)
