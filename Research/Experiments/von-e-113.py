#!/usr/bin/env python3
"""VON-E-113 -- how much of the code order is inclusion?

Claim (bijective): for a finite universe U of sets, the number of ordered pairs (x,y) with x subset y, both subsets of U,
equals 3^|U| -- each element of U has three states: in x, in y only, in neither.  So in the population of all sets of
rank <= r (which is exactly the power set of the rank <= r-1 level), the number of comparable pairs is 3^{N_{r-1}} out
of N_r^2 = 4^{N_{r-1}}: a fraction of exactly (3/4)^{N_{r-1}}.

Verifies the identity by brute force where the population is small, and matches it to VON-E-112's measured 65 + 16 = 81.
"""
import json
from itertools import combinations
from fractions import Fraction

def sets_below(n):
    s=[frozenset()]
    for _ in range(n-1):
        p=list(s); s=[frozenset(c) for k in range(len(p)+1) for c in combinations(p,k)]
    return s

# brute force at rank <= 3 (16 sets)
S = sorted(sets_below(4), key=lambda t: (len(t), sorted(map(len,t))))
N = len(S)
brute = sum(1 for x in S for y in S if x <= y)
three_pow = 3 ** 4          # N_2 = |rank <= 2| = 4  =>  3^4
identity = {}
for r in range(2, 6):
    # N_{r-1} = rank <= r-1 population size
    Nprev = 2 if r == 2 else (4 if r == 3 else (16 if r == 4 else 65536))
    Nr = 2 ** Nprev
    identity[f"r={r}"] = {"N_prev": str(Nprev), "N_r": str(Nr) if Nr < 10**7 else f"2^{Nprev}",
                          "comparable_pairs": f"3^{Nprev}",
                          "total_pairs": f"4^{Nprev}",
                          "fraction": f"(3/4)^{Nprev}",
                          "fraction_float": None if Nprev > 40 else float(Fraction(3,4) ** Nprev)}
out = {"population_rank_le_3": N, "brute_comparable": brute, "formula_3^4": three_pow,
       "diagonal_16": N, "strict_pairs": brute - N, "matches_E112_65": (brute - N) == 65,
       "identity_table": identity}
print(json.dumps(out, indent=1))
with open("Research/Experiments/von-e-113.json", "w") as f: json.dump(out, f, indent=1)
