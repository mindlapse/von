"""VON-E-028: the spanning-tree bound in the data.

`width <= edgeCount + 1` is proved (Von.card_tc_le_edgeCount_succ).  Which sets attain equality, i.e. whose
membership graph is a tree?  Candidate characterisation: every element of the closure except the root has
in-degree <= 1 (which, for a connected closure, forces an arborescence).

Codes: A x = sum_{y in x} 2^(A y); the members of a code are its set-bit indices.
"""
import json

def elems(n):
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

# exhaustive by rank: rank 0 = {0}; rank k+1 = all subsets of the rank<=k universe with a rank-k member
LEVELS, universe = [[0]], [0]
for k in range(4):
    base = sorted(universe)
    cur = set()
    for mask in range(1, 2 ** len(base)):
        cur.add(sum(1 << base[i] for i in range(len(base)) if mask >> i & 1))
    # keep only codes of rank exactly k+1: they must contain an element of rank k
    lv = sorted(c for c in cur if any(u in elems(c) and u in LEVELS[k] for u in base))
    LEVELS.append(lv)
    universe = sorted(set(universe) | set(lv))

def tc(x):
    seen, stack = set(), [x]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        stack.extend(elems(v))
    return seen

viol, eq_cases, total = 0, [], 0
for r, lv in enumerate(LEVELS):
    for x in lv:
        S = tc(x)
        width, E = len(S), sum(len(elems(v)) for v in S)
        indeg = {v: sum(1 for u in S if v in elems(u)) for v in S}
        total += 1
        if width > E + 1:
            viol += 1
        if E == width - 1:
            eq_cases.append({"rank": r, "code": x, "width": width,
                             "max_indeg": max(indeg.values()),
                             "in_degrees": sorted(indeg.values())})
print("sets tested:", total)
print("violations of width <= E+1:", viol)
print("equality cases (E = width-1):", len(eq_cases))
for c in eq_cases[:10]:
    print("  rank", c["rank"], "code", c["code"], "width", c["width"], "indegs", c["in_degrees"])
print("all equality cases have max in-degree <= 1:",
      all(c["max_indeg"] <= 1 for c in eq_cases))
print("counts by rank:", {r: sum(1 for c in eq_cases if c["rank"] == r) for r in range(5)})
print("total sets by rank:", {r: len(lv) for r, lv in enumerate(LEVELS)})
json.dump({"tested": total, "violations": viol, "equality": eq_cases,
           "all_max_indegree_le_one": all(c["max_indeg"] <= 1 for c in eq_cases),
           "by_rank": {r: len(lv) for r, lv in enumerate(LEVELS)}},
          open("Research/Experiments/von-e-028.json", "w"), indent=1)
