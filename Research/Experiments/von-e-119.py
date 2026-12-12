#!/usr/bin/env python3
"""VON-E-119 -- robustness of VON-E-118 at a larger bound (X = 10^7).

Does the extremiser of f_m(n) = prod_{p^e||n} C(e+m,m) keep changing with m at a larger X, or was the shift an artefact of X = 10^6?
"""
import json
from math import comb

X = 10 ** 7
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
        p = spf[n]; e = 0
        while n % p == 0:
            n //= p; e += 1
        f[p] = e
    return f

facs = [None] * (X + 1)
rows = []
for m in (1, 2, 3, 4):
    best_n, best_v = 0, -1
    for n in range(1, X + 1):
        if facs[n] is None:
            facs[n] = factorize(n)
        v = 1
        for p, e in facs[n].items():
            v *= comb(e + m, m)
        if v > best_v:
            best_n, best_v = n, v
    rows.append({"m": m, "argmax": best_n, "value": best_v,
                 "exponents": {str(p): e for p, e in sorted(facs[best_n].items())},
                 "n_primes": len(facs[best_n]), "Omega": sum(facs[best_n].values())})
out = {"X": X, "rows": rows, "argmaxes": [r["argmax"] for r in rows]}
print(json.dumps(out, indent=1)[:1200])
with open("Research/Experiments/von-e-119.json", "w") as f: json.dump(out, f, indent=1)
