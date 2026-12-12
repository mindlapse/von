#!/usr/bin/env python3
"""VON-E-112 -- the substantive direction: does the Ackermann code REFLECT inclusion?

ack(x) = sum_{z in x} 2^ack(z).  Since ack is a sum of positive terms over the members of x,
    x subset y  =>  ack(x) <= ack(y)
is a TRIVIALITY (VON-E-111 measured 0 violations in 65 pairs, and the reason is not combinatorial).
The content is the converse: ack(x) <= ack(y) does NOT imply x subset y.

Measures: converse violations, smallest witness, and whether the violating pairs are always
non-transitive (the hypothesis: reflection holds exactly on transitive sets).
"""
import json
from itertools import combinations

def sets_below(n):
    s = [frozenset()]
    for _ in range(n - 1):
        prev = list(s)
        s = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return s

def rank(x): return 0 if not x else 1 + max(rank(y) for y in x)
_a = {}
def ack(x):
    if x in _a: return _a[x]
    v = sum(1 << ack(y) for y in x); _a[x] = v; return v
def transitive(x): return all(y <= x for y in x)

S = sets_below(4)                      # rank <= 3, 16 sets
S.sort(key=lambda t: (rank(t), ack(t)))
code_pairs = 0; conv_viol = 0; witnesses = []
trans_pairs = 0; trans_viol = 0
for x in S:
    for y in S:
        if x == y: continue
        if ack(x) <= ack(y):
            code_pairs += 1
            if not (x <= y):
                conv_viol += 1
                if len(witnesses) < 5:
                    witnesses.append({"x": sorted(map(ack, x)), "y": sorted(map(ack, y)),
                                      "ack_x": ack(x), "ack_y": ack(y),
                                      "x_trans": transitive(x), "y_trans": transitive(y),
                                      "ranks": [rank(x), rank(y)]})
            if transitive(x) and transitive(y):
                trans_pairs += 1
                if not (x <= y): trans_viol += 1

# ordinals = transitive sets totally ordered by membership... use: transitive and linearly ordered
def ordinal(x):
    """transitive AND linearly ordered by membership -- check ALL pairs, not consecutive ones.
    (The consecutive-only version admitted {empty,{empty},{{empty}}}, which is transitive but has
    empty and {{empty}} incomparable; that bug produced a spurious ordinal violation.)"""
    if not transitive(x): return False
    el = list(x)
    for i in range(len(el)):
        for j in range(i + 1, len(el)):
            if el[i] not in el[j] and el[j] not in el[i]: return False
    return True
ords = [x for x in S if ordinal(x)]
ord_viol = 0
for x in ords:
    for y in ords:
        if x != y and ack(x) <= ack(y) and not (x <= y): ord_viol += 1

out = {"population": len(S), "code_ordered_pairs": code_pairs,
       "converse_violations": conv_viol, "witnesses": witnesses,
       "transitive_pairs": trans_pairs, "transitive_converse_violations": trans_viol,
       "ordinals": len(ords), "ordinal_converse_violations": ord_viol}
print(json.dumps(out, indent=1)[:1400])
with open("Research/Experiments/von-e-112.json", "w") as f: json.dump(out, f, indent=1, default=str)
