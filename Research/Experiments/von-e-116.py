#!/usr/bin/env python3
"""VON-E-116 -- the divisor-chain count, corrected.

VON-E-115 refuted the naive transfer (chains of divisors = (m+1)^omega(n)): 2355 of 6000 cases fail, first at n = 4.
The error: divisors of n correspond to sub-multisets of prime exponents, so the divisor lattice is a PRODUCT OF CHAINS
(one of length e_i + 1 per prime), not a Boolean lattice -- which is the case e_i = 1 for all i.

Corrected claim.  Monotone maps from the m-chain into a product poset factor over the components, and into a chain of
length e+1 they are the non-decreasing sequences, of which there are C(e + m, m).  So

    #{ d_1 | d_2 | ... | d_m | n }  =  prod over p^e || n of  C(e + m, m),

which reduces to (m+1)^omega(n) exactly when n is squarefree (all e = 1, since C(1+m,m) = m+1).
"""
import json
from math import comb

def factorint(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def divisors(n):
    ds = [1]
    for p, e in factorint(n).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return sorted(ds)

def count_chains(n, m):
    ds = divisors(n)
    cur = {d: 1 for d in ds}
    for _ in range(m - 1):
        cur = {d: sum(cur[e] for e in ds if d % e == 0) for d in ds}
    return sum(cur.values())

def predict(n, m):
    out = 1
    for p, e in factorint(n).items():
        out *= comb(e + m, m)
    return out

bad, cases = [], 0
for n in range(1, 2001):
    for m in (1, 2, 3, 4):
        cases += 1
        if count_chains(n, m) != predict(n, m):
            bad.append({"n": n, "m": m, "got": count_chains(n, m), "pred": predict(n, m)})
sqfree_ok = all(predict(n, 2) == 3 ** len(factorint(n)) for n in range(1, 500) if all(e == 1 for e in factorint(n).values()))
out = {"cases": cases, "mismatches": len(bad), "first_bad": bad[:3], "squarefree_specialises": sqfree_ok,
       "sample": [{"n": n, "factor": factorint(n), "m2": count_chains(n, 2), "pred": predict(n, 2)}
                  for n in (4, 12, 1024, 1980, 210)]}
print(json.dumps(out, indent=1)[:1100])
with open("Research/Experiments/von-e-116.json", "w") as f: json.dump(out, f, indent=1)
