#!/usr/bin/env python3
"""VON-E-053 -- what is actually in the kernel?  The empty set's column, not the root's row.

`A u v = [u in v]`. Column `w` has entries `[u in w]`, i.e. it is the indicator of the MEMBER set of `w`. Hence:

  * the column of the EMPTY SET is identically zero (no members), so `e_∅ ∈ ker A` ALWAYS;
  * the ROW of the root is zero (nothing contains the root, `VON-C-000151`), which is a statement about `ker Aᵀ`, not `ker A`.

`VON-C-000158` narrated "" as "when does the root's vanishing row account for the whole kernel" -- wrong on both counts.
This experiment measures the correct statement: for every set below rank 5, is `ker A = span{e_∅}` exactly when `nullity = 1`,
and is `e_∅ ∈ ker A` always?  It also tabulates a kernel basis for the smallest non-sharp example.
"""
import json
from itertools import combinations
from fractions import Fraction

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s)
        s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen:
                seen.add(y); st.append(y)
    return seen

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _c[x] = r; return r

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
e_empty_in_ker = 0
nullity1_wrong = 0
example = None
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    zero_idx = A.index(frozenset())          # vertex labelled by the empty set
    rows = [[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)]
    k = kernel(rows, n)
    # e_∅ in kernel: column of the empty set must be identically zero
    if all(rows[i][zero_idx] == 0 for i in range(n)):
        e_empty_in_ker += 1
    if len(k) == 1:
        # kernel should be exactly span{e_∅}
        basis = k[0]
        nz = [i for i, v in enumerate(basis) if v != 0]
        if nz != [zero_idx]:
            nullity1_wrong += 1
    if len(k) == 2 and n == 5 and example is None:
        example = {"width": n, "set_rank": rank(x), "ranks": [rank(v) for v in A],
                   "kernel_basis": [[str(t) for t in b] for b in k],
                   "empty_set_vertex_index": zero_idx}

print(json.dumps({
    "population": len(sets),
    "sets_where_empty_column_is_zero": e_empty_in_ker,
    "sets_with_nullity_1": sum(1 for x in sets if len(kernel([[1 if (sorted(tc(x), key=rank)[i] in sorted(tc(x), key=rank)[j]) else 0 for j in range(len(tc(x)))] for i in range(len(tc(x)))], len(tc(x)))) == 1),
    "nullity_1_but_kernel_not_span_e_empty": nullity1_wrong,
    "smallest_nullity_2_example": example,
}, indent=2))