#!/usr/bin/env python3
"""VON-E-089 -- a valid connectivity test for the interval property.

VON-E-088 failed because it encoded sets by their transitive-closure (id,id) pairs; toggling one membership changes the closure, so mechanism-neighbours
were never adjacent. This version does the toggle where it belongs: pick two nodes a, b of the tree, add a as a child of b, rebuild every ancestor, and
intern the result. Two sets are adjacent iff one arises from the other by exactly such a rebuild.

Tested on the population of all sets of rank <= 4 (4096 sets, trees of <= 5 nodes) so the rebuild is cheap; profiles are computed within that population.
"""
import json
from itertools import combinations
from collections import defaultdict, Counter

children = {}
id_of = {}
def intern(k):
    if k not in id_of:
        id_of[k] = len(children); children[id_of[k]] = k
    return id_of[k]
def cid(x):
    return intern(frozenset(cid(y) for y in x))

def nodes(i):
    seen, st = set(), [i]
    while st:
        a = st.pop()
        if a in seen: continue
        seen.add(a); st.extend(children[a])
    return seen

def replace(node, target, newnode):
    if node == target: return newnode
    return intern(frozenset(replace(c, target, newnode) for c in children[node]))

_rank = {}
def lvl(i):
    if i in _rank: return _rank[i]
    r = 0 if not children[i] else 1 + max(lvl(c) for c in children[i]); _rank[i] = r; return r

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

sets = all_sets_below_rank(5)          # all sets of rank <= 4
ids = [cid(x) for x in sets]
ids = list(dict.fromkeys(ids))         # distinct structures
info = {}
for i in ids:
    ns = nodes(i)
    prof = tuple(Counter(lvl(v) for v in ns)[k] for k in range(max(lvl(v) for v in ns) + 1))
    cross = 0
    nl = sorted(ns, key=lvl)
    for u in range(len(nl)):
        for v in range(u + 1, len(nl)):
            a, b = nl[u], nl[v]
            if lvl(a) != lvl(b) and a not in nodes(b) and b not in nodes(a):
                cross += 1
    info[i] = {"prof": prof, "cross": cross, "n": len(ns)}

groups = defaultdict(list)
for i, r in info.items(): groups[r["prof"]].append(i)

def analyse(members):
    idx = set(members)
    parent = {i: i for i in members}
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    links = 0
    deltas = Counter()
    for i in members:
        for b in nodes(i):
            base = children[b]
            for a in nodes(i):
                if a == b or a in base: continue
                nb = intern(base | {a})
                new_root = replace(i, b, nb)
                if new_root != i and new_root in idx:
                    links += 1
                    deltas[abs(info[new_root]["cross"] - info[i]["cross"])] += 1
                    ra, rb = find(i), find(new_root)
                    if ra != rb: parent[ra] = rb
    return len({find(i) for i in members}), links, deltas

global_all_deltas = Counter()
out = []
for prof, members in sorted(groups.items()):
    if len(members) > 1500:
        out.append({"profile": list(prof), "size": len(members), "skipped": True}); continue
    comp, links, deltas = analyse(members)
    global_all_deltas.update(deltas)
    vals = sorted(info[i]["cross"] for i in members)
    out.append({"profile": list(prof), "size": len(members), "components": comp, "adjacent_pairs": links,
                "connected": comp == 1, "interval": set(vals) == set(range(vals[0], vals[-1] + 1)),
                "min": vals[0], "max": vals[-1]})
tested = [o for o in out if not o.get("skipped")]
print(json.dumps({
    "population": len(ids), "profiles": len(out), "profiles_tested": len(tested),
    "all_interval": all(o["interval"] for o in tested),
    "all_connected": all(o["connected"] for o in tested),
    "interval_but_disconnected": [o["profile"] for o in tested if o["interval"] and not o["connected"]],
    "cross_count_step_distribution": {str(k): v for k, v in sorted(global_all_deltas.items())},
    "every_toggle_changes_count_by_one": set(global_all_deltas) <= {0, 1},
    "detail": out,
}, indent=2))