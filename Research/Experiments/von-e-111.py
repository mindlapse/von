#!/usr/bin/env python3
"""VON-E-111 -- when does the Ackermann code respect inclusion?

ack(x) = sum over y in x of 2^ack(y).  For von Neumann ordinals, ack is strictly increasing and x subset y iff
ack(x) <= ack(y) (bitwise containment).  In general inclusion does NOT imply code order.

Questions:
  (1) how often does x subset y imply ack(x) <= ack(y)?  (violation count and smallest witness)
  (2) over the chains totally ordered by inclusion, which ones are also ordered by code?
  (3) are the code-ordered chains exactly the chains of TRANSITIVE sets?
"""
import json
from itertools import combinations

def sets_below(n):
    s = [frozenset()]
    for _ in range(n - 1):
        prev = list(s)
        s = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return s

def rank(x):
    return 0 if not x else 1 + max(rank(y) for y in x)

_ack = {}
def ack(x):
    if x in _ack: return _ack[x]
    v = sum(1 << ack(y) for y in x)
    _ack[x] = v
    return v

def transitive(x):
    return all(y <= x for y in x)

S = sets_below(4)          # rank <= 3
S.sort(key=rank)
n = len(S)

# (1) inclusion vs code order
pairs = 0; viol = 0; first = None
for x in S:
    for y in S:
        if x == y: continue
        if x <= y:
            pairs += 1
            if not (ack(x) <= ack(y)):
                viol += 1
                if first is None: first = (sorted(map(ack, x)), sorted(map(ack, y)), ack(x), ack(y))

# (2)/(3) maximal chains under inclusion: greedy from empty by adding one element at a time
def extend(chain, cur):
    """depth-first over all maximal chains starting at cur"""
    nxt = [y for y in S if cur < y and len(y) == len(cur) + 1]
    if not nxt:
        yield chain
        return
    for y in nxt:
        yield from extend(chain + [y], y)

chains = list(extend([frozenset()], frozenset()))
code_ok = 0; trans_ok = 0; both = 0; code_not_trans = []; trans_not_code = []
for ch in chains:
    is_code = all(ack(ch[i]) < ack(ch[i+1]) for i in range(len(ch)-1))
    is_trans = all(transitive(t) for t in ch)
    code_ok += is_code; trans_ok += is_trans
    if is_code and is_trans: both += 1
    if is_code and not is_trans and len(code_not_trans) < 3:
        code_not_trans.append([list(map(ack, t)) for t in ch])
    if is_trans and not is_code and len(trans_not_code) < 3:
        trans_not_code.append([list(map(ack, t)) for t in ch])

out = {"population": n, "inclusion_pairs": pairs, "code_violations": viol,
       "first_violation": first,
       "chains": len(chains), "chains_code_ordered": code_ok, "chains_all_transitive": trans_ok,
       "chain_ok_and_transitive": both,
       "example_code_but_not_transitive": code_not_trans,
       "example_transitive_but_not_code": trans_not_code}
print(json.dumps(out, indent=1)[:1600])
with open("Research/Experiments/von-e-111.json", "w") as f: json.dump(out, f, indent=1, default=str)
