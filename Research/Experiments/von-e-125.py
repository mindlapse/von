"""VON-E-125 — does the toggle ever identify two nodes?  And is the unit step conditional on their not doing so?

In the lower-rank regime (`height a < height b`) the edit re-codes the target and every ancestor.  If a re-coded node coincides
with a node already present, two vertices merge and the pair count must change by more than the single pair {a,b}.

This script cross-tabulates the change in the **number of nodes** of the closure against `Δc`, over exactly the population and
hypotheses of `VON-E-124`.
"""
import json
from functools import lru_cache
from itertools import combinations

EMPTY = frozenset()


def subsets(xs):
    xs = list(xs)
    out = [frozenset()]
    for r in range(1, len(xs) + 1):
        out += [frozenset(c) for c in combinations(xs, r)]
    return out


T0 = [EMPTY]
T1 = subsets(T0)
T2 = subsets(T0 + T1)
U = T0 + T1 + T2
T3 = [frozenset(c) for k in range(0, 4) for c in combinations(U, k)]
pop = T0 + T1 + T2 + T3


@lru_cache(None)
def height(t):
    return max([height(c) + 1 for c in t], default=0)


@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t:
        acc |= closure(c)
    return frozenset(acc)


@lru_cache(None)
def rebuild(a, b, t):
    return (t | {a}) if t == b else frozenset(rebuild(a, b, c) for c in t)


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if height(u) != height(v) and u not in v and v not in u)


table = {}
rows = 0
for t in pop:
    cl = sorted(closure(t), key=repr)
    for a in cl:
        for b in cl:
            if a in b or not height(a) < height(b):
                continue
            r = rebuild(a, b, t)
            dn = len(closure(r)) - len(closure(t))
            dc = c_of(r) - c_of(t)
            table.setdefault(dn, set()).add(dc)
            rows += 1

out = {
    "experiment": "VON-E-125",
    "rows": rows,
    "dnodes_to_dc_values": {str(k): sorted(v) for k, v in sorted(table.items())},
    "verdict": "if the only key is 0, no toggle in the population identified two nodes and the unit step is unqualified there",
}
print(json.dumps(out, indent=2))
open("von-e-125.json", "w").write(json.dumps(out, indent=2))
