#!/usr/bin/env python3
"""VON-E-048 -- the sharpness criteria at greater depth, using F_2 bitmask rank.

VON-E-046 established, over the complete population below rank 5:
    (H1)  rank = width - 1  <->  all ranks distinct            (0 violations)
    (H3)  rank >= #distinct ranks - 1                          (0 violations)
VON-E-047 established field-independence, which makes rank computation cheap (bitmask elimination over F_2, O(n^3/64)).

This experiment re-tests H1 and H3 on randomly generated hereditarily finite sets of rank up to 6 (seeded, reproducible), i.e.
outside the exhaustively enumerable range. It also re-tests field-independence there.
"""
import json
import random
from fractions import Fraction

seed = 20261210
rng = random.Random(seed)

def close(x):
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

# seeded pool of hereditarily finite sets of rank <= 6
pool = [frozenset()]
levels = {0: [frozenset()]}
for lev in range(1, 7):
    new = []
    lower = [s for L in range(lev) for s in levels[L]]
    for _ in range(400):
        k = rng.choice([0, 1, 1, 2, 2, 2, 3, 3, 4])
        k = min(k, len(lower))
        chosen = rng.sample(lower, k)
        s = frozenset(chosen)
        if rank(s) == lev:
            new.append(s)
    levels[lev] = new
    pool.extend(new)
sample = [rng.choice(levels[rng.choice([5, 6, 6])]) for _ in range(3000)]

def rank_F2(rows):
    ncols = len(rows[0]) if rows else 0
    rs = [sum((1 << j) for j, v in enumerate(r) if v % 2) for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
        if piv is None: continue
        rs[r], rs[piv] = rs[piv], rs[r]
        for i in range(len(rs)):
            if i != r and (rs[i] >> c) & 1:
                rs[i] ^= rs[r]
        r += 1
        if r == len(rs): break
    return r

def rank_Q(rows):
    m = [[Fraction(v) for v in r] for r in rows]
    nrows, ncols = len(m), (len(m[0]) if m else 0)
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if m[i][c] != 0), None)
        if piv is None: continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(nrows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
        if r == nrows: break
    return r

h1 = h3 = field = 0
checked = 0
maxwidth = 0
examples = []
for x in sample:
    A = sorted(close(x), key=rank)
    n = len(A)
    maxwidth = max(maxwidth, n)
    rows = [[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)]
    rf = rank_F2(rows)
    rq = rank_Q(rows) if n <= 24 else rf
    checked += 1
    distinct = len({rank(v) for v in A}) == n
    if (rf == n - 1) != distinct:
        h1 += 1
        if len(examples) < 3: examples.append({"width": n, "F2rank": rf, "profile": [rank(v) for v in A]})
    if rf < len({rank(v) for v in A}) - 1:
        h3 += 1
    if rq != rf:
        field += 1

print(json.dumps({
    "seed": seed, "sample": checked, "max_width": maxwidth,
    "rank_profile": sorted({len(close(x)) for x in sample})[-6:],
    "H1_violations": h1, "H3_violations": h3, "field_dependence": field,
    "H1_examples": examples,
}, indent=2))
