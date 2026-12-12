#!/usr/bin/env python3
"""VON-E-024: the combinatorics of level counts — first survey.

A set's **level-count profile** is the tuple `(a_0, a_1, ..., a_r)` where `a_i` counts the vertices of height `i` in
the membership graph of `x` (equivalently, the elements of `tc x` of rank `i`).  Two invariants read off it at once:

    sum a_i = width,   len(a) = rank + 1

so the profile is a joint refinement of width and rank, and `a_0 = 1` always (the unique bottom `∅`).

Questions:
  1. how many distinct profiles occur at each width, and how skewed is the distribution of sets per profile?
  2. which profiles are *rigid* (only one set realises them)?  the transitive sets should be the extreme case
     (profile `(1,1,...,1)`, `VON-C-000057`);
  3. does the profile determine transitivity, or only bound it?
"""
import json
from itertools import combinations
from collections import Counter

EMPTY = frozenset()

def build_levels(n):
    levels = [[EMPTY]]
    for _ in range(n):
        prev = levels[-1]
        levels.append([frozenset(c) for k in range(len(prev)+1) for c in combinations(prev, k)])
    return levels

def rank(s):
    return 0 if not s else 1 + max(rank(x) for x in s)

def tc(s):
    seen, stack = set(), [s]
    while stack:
        c = stack.pop()
        if c in seen: continue
        seen.add(c); stack.extend(c)
    return seen

def profile(s):
    counts = Counter()
    for v in tc(s):
        counts[rank(v)] += 1
    return tuple(counts[i] for i in range(max(counts)+1))

def is_transitive(s):
    return all(all(u in s for u in v) for v in s)

def main():
    levels = build_levels(4)          # V_1..V_5
    U = levels[4]                     # 65 536 sets
    print(f"# universe V_5: {len(U)} sets")

    by_width = {}
    for s in U:
        w = len(tc(s))
        by_width.setdefault(w, []).append(s)

    rows = []
    for w in sorted(by_width):
        profs = Counter(profile(s) for s in by_width[w])
        rigid = [p for p, c in profs.items() if c == 1]
        rows.append({
            "width": w,
            "sets": len(by_width[w]),
            "distinct_profiles": len(profs),
            "rigid_profiles": len(rigid),
            "most_common": profs.most_common(1)[0] if profs else None,
        })

    # does the profile determine transitivity?
    prof_trans = {}
    for s in U:
        p = profile(s)
        prof_trans.setdefault(p, set()).add(is_transitive(s))
    mixed = {p: v for p, v in prof_trans.items() if len(v) > 1}
    single_profile = profile({EMPTY}) if False else None

    out = {
        "universe_size": len(U),
        "by_width": rows,
        "profiles_seen": len(prof_trans),
        "profiles_mixing_transitivity": len(mixed),
        "examples_mixed": [list(p) for p in list(mixed)[:5]],
        "transitive_count": sum(1 for s in U if is_transitive(s)),
        "transitive_profiles": sorted(tuple(p) for p, v in prof_trans.items() if v == {True}),
    }
    print(json.dumps(out, indent=1))
    return out

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-024.json", "w"), indent=1)
