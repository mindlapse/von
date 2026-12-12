"""VON-E-173 — build cheap realisations, aiming at 2k nodes.

`Von.exists_minor_realisation` spends a spine: rows sp(i+1) are deep codes whose whole chain lands in the closure, costing about 3k nodes.
The DAG observation (`VON-C-000346`) says shallow rows sharing descendants should be far cheaper.  This builds realisations by construction and
measures the closure size, for two row families:

  (a) CHAIN rows:  r_0 = {}, r_{i+1} = {r_i}          -- k nodes, minimal possible depth
  (b) POWER rows:  r_i = 2^i (as nested sets)          -- distinct small codes

Columns: c_j = (rows with A[i][j]) u (markers), where markers are the chain above the top row, and columns sharing a row-pattern are separated by
distinct non-empty marker subsets.  Cost measured = |closure of everything|.

If the max over all 4x4 patterns comes in at 8 = 2k, the conjecture m(A) <= 2k is supported and a Lean construction is worth attempting.
"""
import json
from itertools import combinations, product


def chain(k):
    """r_0 = {}, r_{i+1} = {r_i}: k distinct sets, closure of them is exactly these k."""
    rows = [frozenset()]
    for _ in range(k - 1):
        rows.append(frozenset({rows[-1]}))
    return rows


def power_rows(k):
    """r_i = {a_i}, where a_0 = {}, a_{i+1} = {a_i}: shallow singleton rows sharing a chain of atoms."""
    a = [frozenset()]
    for _ in range(k - 1):
        a.append(frozenset({a[-1]}))
    return [frozenset({a[i]}) for i in range(k)]


def cl(sets):
    seen, stack = set(), list(sets)
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


def build(A, k, rows):
    """rows: list of k sets.  Returns (nodes, f, g) or None if collision."""
    # markers: the chain above the last row, so they are not rows
    mark = []
    cur = frozenset({rows[-1]})
    while len(mark) < 8:
        if cur not in rows:
            mark.append(cur)
        cur = frozenset({cur})
    # group columns by their row pattern
    groups = {}
    for j in range(k):
        key = tuple(A[i][j] for i in range(k))
        groups.setdefault(key, []).append(j)
    g = [None] * k
    for key, cols in groups.items():
        t = 0
        while 2 ** t < len(cols) + 1:      # +1 because the empty marker subset is reserved
            t += 1
        for idx, j in enumerate(cols):
            bits = idx + 1                  # non-empty subset => column cannot equal a plain row
            ms = {mark[b] for b in range(t) if bits >> b & 1}
            g[j] = frozenset({rows[i] for i in range(k) if key[i]}) | ms
    if len(set(g)) != k or any(x in rows for x in g):
        return None
    return cl(list(rows) + g)


results = {}
for k in (2, 3, 4):
    worst = {"chain": 0, "power": 0}
    fails = {"chain": 0, "power": 0}
    worst_pat = {}
    for A in product([0, 1], repeat=k * k):
        M = [list(A[i * k:(i + 1) * k]) for i in range(k)]
        for name, rows in (("chain", chain(k)), ("power", power_rows(k))):
            nodes = build(M, k, rows)
            if nodes is None:
                fails[name] += 1
                continue
            if len(nodes) > worst[name]:
                worst[name] = len(nodes)
                worst_pat[name] = M
    results[k] = {"worst_closure_size": worst, "collisions": fails,
                  "bound_2k": 2 * k, "worst_pattern": {a: b for a, b in worst_pat.items()}}
    print(f"k={k}: {results[k]}", flush=True)
print(json.dumps({str(k): {kk: vv for kk, vv in v.items() if kk != 'worst_pattern'} for k, v in results.items()}, indent=2))
open("von-e-173.json", "w").write(json.dumps({str(k): v for k, v in results.items()}, indent=2, default=str))
