#!/usr/bin/env python3
"""VON-E-115 -- transfer the chain count to arithmetic: chains of DIVISORS number (m+1)^omega(n).

Von.chainCount m s = (m+1)^|s| counts weak chains in the subset lattice of an N-element set.  The divisor lattice of n
is the same lattice: a divisor is a sub-multiset of prime exponents, so the lattice is isomorphic to the SUBSET lattice
of the distinct primes of n, of size omega(n).  Hence the number of chains

    d_1 | d_2 | ... | d_m | n

should be exactly (m+1)^omega(n).  Verified exhaustively for n <= 2000, m in {1,2,3}.
"""

def factorint(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def divisors(n):
    ds = [1]
    for p, e in factorint(n).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return sorted(ds)

def omega(n):
    return len(factorint(n))

def count_chains(n, m):
    ds = divisors(n)
    cur = {d: 1 for d in ds}
    for _ in range(m - 1):
        nxt = {}
        for d in ds:
            nxt[d] = sum(cur[e] for e in ds if d % e == 0)
        cur = nxt
    return sum(cur.values())

import json
bad = []
cases = 0
for n in range(1, 2001):
    for m in (1, 2, 3):
        cases += 1
        got, pred = count_chains(n, m), (m + 1) ** omega(n)
        if got != pred:
            bad.append({"n": n, "m": m, "got": got, "pred": pred})
out = {"ns_tested": 2000, "ms": [1, 2, 3], "cases": cases, "mismatches": len(bad), "first_bad": bad[:3],
       "sample": [{"n": n, "omega": omega(n), "chains_m2": count_chains(n, 2), "pred": 3 ** omega(n)}
                  for n in (1, 6, 12, 30, 210, 1024, 1980)]}
print(json.dumps(out, indent=1)[:1200])
with open("Research/Experiments/von-e-115.json", "w") as f: json.dump(out, f, indent=1)
