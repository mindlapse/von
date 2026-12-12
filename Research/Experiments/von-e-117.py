#!/usr/bin/env python3
"""VON-E-117 -- the divisor-chain count as a polynomial in m.

VON-E-116:  #{d1|...|dm|n} = prod_{p^e||n} C(e+m, m).

Each factor is a polynomial in m of degree e with leading coefficient 1/e!, so the count should be a polynomial in m of
degree Omega(n) (total prime factors WITH multiplicity) with leading coefficient 1 / prod e_i!.  Consequences:
  m = 0 -> 1   (empty chain)
  m = 1 -> prod (e+1) = d(n), the divisor function.
For squarefree n the degree is omega(n) = Omega(n), matching the Boolean-lattice degree N.

NOTE (bug fixed): the first version returned d(n) at m = 0, which is wrong (an empty chain has one element, the constant
1), and the corrupted value at m = 0 made every interpolated polynomial come out of degree 23.  The m = 0 case is now
handled explicitly; that bug is why the run is repeated.
"""
import json
from fractions import Fraction
from math import factorial
from functools import reduce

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
    if m == 0:
        return 1
    ds = divisors(n)
    cur = {d: 1 for d in ds}
    for _ in range(m - 1):
        cur = {d: sum(cur[e] for e in ds if d % e == 0) for d in ds}
    return sum(cur.values())

def poly_coeffs(values):
    diffs = [Fraction(v) for v in values]
    cbin = []
    while diffs:
        cbin.append(diffs[0])
        diffs = [diffs[i+1] - diffs[i] for i in range(len(diffs)-1)]
    mono = [Fraction(0)] * len(cbin)
    for k, c in enumerate(cbin):
        if c == 0: continue
        poly = [Fraction(1)]
        for j in range(k):
            new = [Fraction(0)] * (len(poly) + 1)
            for i, a in enumerate(poly):
                new[i+1] += a
                new[i] -= a * j
            poly = new
        for i, a in enumerate(poly):
            mono[i] += c * a / factorial(k)
    while len(mono) > 1 and mono[-1] == 0: mono.pop()
    return mono

rows = []
for n in (1, 4, 12, 16, 36, 210, 1980, 1024):
    K = 14
    vals = [count_chains(n, m) for m in range(0, K + 1)]
    mono = poly_coeffs(vals)
    f = factorint(n)
    Om = sum(f.values())
    lead = mono[-1]
    prod_fact = reduce(lambda a, e: a * factorial(e), f.values(), 1)
    rows.append({"n": n, "factorisation": {str(p): e for p, e in f.items()}, "Omega": Om,
                 "degree": len(mono) - 1, "leading": str(lead), "lead_x_prod_e!": str(lead * prod_fact),
                 "m0": count_chains(n, 0), "m1": count_chains(n, 1), "divisor_count": len(divisors(n))})
out = {"rows": rows,
       "all_degree_eq_Omega": all(r["degree"] == r["Omega"] for r in rows),
       "all_leading_ok": all(r["lead_x_prod_e!"] == "1" for r in rows),
       "all_m0_one": all(r["m0"] == 1 for r in rows),
       "all_m1_divcount": all(r["m1"] == r["divisor_count"] for r in rows)}
print(json.dumps(out, indent=1)[:1600])
with open("Research/Experiments/von-e-117.json", "w") as f: json.dump(out, f, indent=1)
