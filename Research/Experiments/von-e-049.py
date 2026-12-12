#!/usr/bin/env python3
"""VON-E-049 -- is the kernel of the membership matrix spanned by *Boolean* relations?

VON-C-000150: the matrix rank is a new invariant. VON-C-000153: the rank is field-independent, which is surprising because the
relations are not. VON-E-046 H1's hard half needs a mechanism for dependence when two vertices share a rank.

Hypothesis (from the smallest non-sharp example, x = {{{∅}}, {∅,{∅}}}, where `r_{∅,{∅}} = r_{∅} + r_{{∅}}`):
    every dependence has a basis of kernel vectors whose coefficients lie in {-1, 0, 1},
i.e. dependencies come from member sets that are (signed) disjoint unions of other member sets, never from coefficients of
magnitude >= 2. If true, the relations are integral in the strongest sense and survive reduction modulo any prime -- which would
*explain* the measured field-independence.

Test: compute an exact kernel basis over Q (fraction-free Gaussian elimination on A^T), and record the maximum absolute
coefficient appearing in any reduced basis vector.
"""
import json
from itertools import combinations
from fractions import Fraction

def all_sets_below_rank(n):
    all_sets = [frozenset()]
    for _ in range(n - 1):
        prev = list(all_sets)
        all_sets = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return all_sets

def tc(x):
    seen, stack = {x}, [x]
    while stack:
        a = stack.pop()
        for y in a:
            if y not in seen:
                seen.add(y); stack.append(y)
    return seen

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _c[x] = r
    return r

def kernel(rows, n):
    """Exact basis of {c : rows . c = 0} over Q, read off from the RREF of `rows` alone."""
    m = [[Fraction(v) for v in r] for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]; m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]; m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c); r += 1
        if r == len(m): break
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][f]
        out.append(v)
    return out


sets = all_sets_below_rank(5)
maxcoef_all = 0
nonsharp = 0
nonboolean_sets = []
kerdims = {}
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    rows = [[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)]
    basis = kernel(rows, n)
    kd = len(basis)
    kerdims[kd] = kerdims.get(kd, 0) + 1
    if kd > 1:
        nonsharp += 1
    ints = []
    for b in basis:
        import math
        den = 1
        for v in b:
            den = den * v.denominator // math.gcd(den, v.denominator)
        arr = [int(v * den) for v in b]
        g = 0
        for v in arr:
            g = math.gcd(g, abs(v))
        if g > 1:
            arr = [v // g for v in arr]
        ints.append(arr)
    basis = ints
    mc = max((max(abs(v) for v in b) for b in basis), default=0)
    maxcoef_all = max(maxcoef_all, mc)
    if mc > 1 and len(nonboolean_sets) < 4:
        nonboolean_sets.append({"width": n, "kerdim": kd, "maxcoef": mc,
                                "basis": basis[:2]})

print(json.dumps({
    "population": len(sets),
    "kernel_dimension_distribution": {str(k): v for k, v in sorted(kerdims.items())},
    "sets_with_nontrivial_kernel_beyond_root": nonsharp,
    "max_abs_coefficient_in_kernel_basis": maxcoef_all,
    "hypothesis_boolean_relations_holds": maxcoef_all <= 1,
    "counterexamples": nonboolean_sets,
}, indent=2))