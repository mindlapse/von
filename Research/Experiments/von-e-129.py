"""VON-E-129 — does the INTERVAL PROPERTY survive the refutation of its mechanism?

`VON-C-000320` refuted Mechanism 5.1's (5.1b): a toggle can move `c` by up to six, because it may identify two vertices.  The paper's
§4 conclusion — within a fixed level profile the realised values of `c` form an interval — was justified *by that mechanism*.  If the
mechanism is false, the conclusion is unsupported; this script asks whether it is also false.

Method: sample many trees at ranks 3-5, group by level profile, and look for a **gap**: a profile whose realised `c` values omit an
integer between their min and max.  A gap in a group with many samples is strong evidence the interval property fails there; its absence
proves nothing (sampling cannot establish absence of gaps).
"""
import json
import random
from functools import lru_cache

random.seed(20261211)


@lru_cache(None)
def height(t): return max([height(c) + 1 for c in t], default=0)
@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t: acc |= closure(c)
    return frozenset(acc)


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if height(u) != height(v) and u not in v and v not in u)


def profile(t):
    p = [0] * (height(t) + 1)
    for x in closure(t):
        p[height(x)] += 1
    return tuple(p)


def random_tree(rank, max_branch):
    if rank == 0: return frozenset()
    k = random.randint(1, max_branch)
    return frozenset(random_tree(random.randint(0, rank - 1), max_branch) for _ in range(k))


groups = {}
for rank in (3, 4, 5):
    for _ in range(20000):
        t = random_tree(rank, 4)
        groups.setdefault(profile(t), set()).add(c_of(t))

gaps = []
for prof, vals in groups.items():
    lo, hi = min(vals), max(vals)
    missing = sorted(set(range(lo, hi + 1)) - vals)
    if missing:
        gaps.append({"profile": list(prof), "n_values": len(vals), "lo": lo, "hi": hi,
                     "missing": missing[:6], "missing_count": len(missing)})

gaps.sort(key=lambda g: -len(g["profile"]))
big = [g for g in groups.items() if len(g[1]) >= 12]
out = {
    "experiment": "VON-E-129",
    "sampling": "20000 random trees per rank (3,4,5), branching <= 4",
    "profiles_seen": len(groups),
    "profiles_with_at_least_12_distinct_c": len(big),
    "profiles_with_gaps": len(gaps),
    "largest_profile_gaps": gaps[:4],
    "verdict": "a gap in a well-sampled profile refutes the interval property; its absence is not proof",
}
print(json.dumps(out, indent=2)[:1600])
open("von-e-129.json", "w").write(json.dumps(out, indent=2))
