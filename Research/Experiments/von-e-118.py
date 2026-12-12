#!/usr/bin/env python3
"""VON-E-118 -- extremal: which n <= X maximises the divisor-chain count, and how does the answer move with m?

VON-C-000283: f_m(n) = prod_{p^e||n} C(e+m, m).  For m = 1 this is d(n) (so the m=1 extremiser is a record-divisor number);
for larger m the factor C(e+m,m) grows like e^m/m!, i.e. ever more superlinearly in e, which should push the extremiser toward
CONCENTRATED exponents on the smallest primes (few primes, high powers) rather than spread ones.

Measured for X = 10^6 and m = 1..6: the argmax and its exponent vector (primes 2,3,5,7,11,13,...).
"""
import json
from math import comb

X = 10 ** 6

# smallest prime factor sieve
spf = list(range(X + 1))
i = 2
while i * i <= X:
    if spf[i] == i:
        for j in range(i * i, X + 1, i):
            if spf[j] == j:
                spf[j] = i
    i += 1

def factorize(n):
    f = {}
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        f[p] = e
    return f

facs = [None] * (X + 1)
def fval(n, m):
    if facs[n] is None:
        facs[n] = factorize(n)
    v = 1
    for p, e in facs[n].items():
        v *= comb(e + m, m)
    return v

rows = []
for m in range(1, 7):
    best_n, best_v = 0, -1
    for n in range(1, X + 1):
        v = fval(n, m)
        if v > best_v:
            best_n, best_v = n, v
    rows.append({"m": m, "argmax": best_n, "value": best_v,
                 "exponents": {str(p): e for p, e in sorted(facs[best_n].items())},
                 "n_primes": len(facs[best_n]), "Omega": sum(facs[best_n].values())})

out = {"X": X, "rows": rows,
       "same_argmax_all_m": len({r["argmax"] for r in rows}) == 1,
       "ns": [r["argmax"] for r in rows]}
print(json.dumps(out, indent=1)[:1400])
with open("Research/Experiments/von-e-118.json", "w") as f: json.dump(out, f, indent=1)
