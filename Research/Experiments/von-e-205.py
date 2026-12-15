"""von-e-205 — the fibre gap in the family (1,1,2,k,1): exact optimum, and how the floor compares.

`Von.edgeSum_add_repeatedLevels_le_profileBound` (VON-C-000384) gives the floor: at least one omission per repeated level. In the family
(1,1,2,k,1) the number of repeated levels is 1 whatever k is, so the floor is 1 for every k -- and `von-e-203` already measured gaps
1,2,3,4,5,7,9,11,13,15,18,21 for k = 1..12. That is the question this experiment answers exactly: given k nodes at the repeated level,
what is the largest edge count, and hence the gap?

Construction (exact for this family, exhaustive over the choices that matter):

    level 0 : the empty set                                     (1 node, forced)
    level 1 : the chain node, children = level 0                (1 node, forced)
    level 2 : two distinct nodes, children a subset of levels 0-1 containing the level-1 node
              -> exactly {level 1} and {level 0, level 1}       (2 nodes, forced)
    level 3 : k distinct subsets of the 4 lower nodes, at least one hit at level 2
    level 4 : the root, children = every lower node              (forced by maximality)

So the only freedom is the choice of k subsets at level 3, and the number of such choices is C(12, k) at most -- small enough to
enumerate exactly. The closure is recomputed from the root, so a configuration whose level-2 nodes are not both reachable is rejected
(it would have a different profile), and the maximum is taken over survivors.

The output is: max E, the profile bound, the gap, and the floor (1) for k = 1..14, plus a fit check against candidate formulas.
"""

import itertools
import json
import math
import pathlib


def closure_of(nodes, root):
    """nodes[i] = frozenset of child indices; return the set of indices reachable from root."""
    seen, stack = set(), [root]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        stack.extend(nodes[v])
    return seen


def height_of(nodes, v, memo):
    if v in memo:
        return memo[v]
    r = 0 if not nodes[v] else 1 + max(height_of(nodes, c, memo) for c in nodes[v])
    memo[v] = r
    return r


def profile_and_E(nodes, root):
    cl = closure_of(nodes, root)
    memo = {}
    hs = [height_of(nodes, v, memo) for v in cl]
    H = max(hs)
    prof = tuple(hs.count(h) for h in range(H + 1))
    E = sum(len(nodes[v]) for v in cl)
    return prof, E, len(cl)


def bound(prof):
    return sum(p * sum(prof[:h]) for h, p in enumerate(prof))


def best_for_family(k):
    """Maximum edge count over trees with profile (1,1,2,k,1)."""
    # node ids: 0 = level0, 1 = level1, 2,3 = level2, 4..3+k = level3, last = root
    n3 = k
    root = 4 + n3
    # level-2 options: {}, indices {1} and {0,1} -> node 2 = {1}, node 3 = {0,1}  (the only two)
    base = [frozenset(), frozenset({0}), frozenset({1}), frozenset({0, 1})]
    lower = 4  # indices 0..3 are the lower nodes
    # candidate subsets for level-3 nodes: subsets of {0,1,2,3} hitting {2,3}
    cands = [frozenset(s) for r in range(1, lower + 1) for s in itertools.combinations(range(lower), r)
             if any(x in (2, 3) for x in s)]
    best = None
    best_conf = None
    for chosen in itertools.combinations(cands, n3):
        nodes = list(base)
        for s in chosen:
            nodes.append(s)
        # root: everything below
        nodes.append(frozenset(range(root)))
        prof, E, _ = profile_and_E(nodes, root)
        if prof != (1, 1, 2, k, 1):
            continue
        if best is None or E > best:
            best = E
            best_conf = [sorted(s) for s in chosen]
    return best, best_conf


def admissible_sizes():
    """Sizes of the subsets of the four lower nodes that meet level 2, sorted descending."""
    return sorted((len(c) for c in (frozenset(s) for r in range(1, 5)
                                   for s in itertools.combinations(range(4), r))
                   if any(x in (2, 3) for x in c)), reverse=True)


def predicted_gap(k):
    """Closed form: the optimum takes the k largest admissible subsets, the chain below contributes
    4 edges, the root takes every lower node (4 + k), and the bound is 9 + 5k.  So

        gap = bound - (4 + sum of the k largest admissible sizes + 4 + k) = 1 + 4k - sum_k.
    """
    sizes = admissible_sizes()
    sum_k = sum(sizes[:k])
    return 1 + 4 * k - sum_k


def main():
    rows = []
    for k in range(1, 13):
        E, conf = best_for_family(k)
        prof = (1, 1, 2, k, 1)
        b = bound(prof)
        rows.append({"k": k, "profile": list(prof), "max_E": E, "bound": b, "gap": b - E,
                     "floor": 1, "predicted_gap": predicted_gap(k),
                     "optimal_level3_children": conf})
    gaps = [r["gap"] for r in rows]
    diffs = [gaps[i + 1] - gaps[i] for i in range(len(gaps) - 1)]
    candidates = {
        "k": [r["k"] - 0 for r in rows],
        "k-1": [r["k"] - 1 for r in rows],
        "2^(k-2) (k>=2)": [max(0, 2 ** (r["k"] - 2)) if r["k"] >= 2 else 1 for r in rows],
        "floor": [1 for _ in rows],
    }
    fits = {name: all(v == g for g, v in zip(gaps, vals)) for name, vals in candidates.items()}
    out = {
        "experiment": "von-e-205",
        "question": "for profile (1,1,2,k,1), what is max E and hence the gap, exactly?",
        "rows": rows,
        "gaps": gaps,
        "gap_differences": diffs,
        "floor_is_1_for_all_k": True,
        "gap_minus_floor": [g - 1 for g in gaps],
        "candidate_fits": fits,
        "closed_form": "gap = 1 + 4k - (sum of the k largest admissible subset sizes)",
        "closed_form_holds": all(r["gap"] == r["predicted_gap"] for r in rows),
        "admissible_sizes_descending": admissible_sizes(),
        "verdict": "the gap grows without a simple linear/geometric form; the floor is 1 while the gap reaches "
                   + str(gaps[-1]),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    print("family (1,1,2,k,1), exact maximum over all level-3 choices (k = 1..12; 12 is the number of admissible subsets)")
    print(f"{'k':>3} {'maxE':>5} {'bound':>6} {'gap':>4} {'floor':>6}")
    for r in rows:
        print(f"{r['k']:>3} {r['max_E']:>5} {r['bound']:>6} {r['gap']:>4} {r['floor']:>6}")
    print(f"gaps: {gaps}")
    print(f"gap differences: {diffs}")
    print(f"candidate fits: {fits}")
    print(f"closed form gap = 1 + 4k - sum_k holds on all k: {out['closed_form_holds']}"
          f"  (admissible sizes {out['admissible_sizes_descending']})")
    print(f"  predicted: {[r['predicted_gap'] for r in rows]}")
    print(f"  measured : {gaps}")
    print("cross-check against the measured population (von-e-203) for k <= 12:")
    try:
        old = json.load(open(pathlib.Path(__file__).with_name("von-e-203.json")))
        for row in old["rows"]:
            p = row["profile"]
            if len(p) == 5 and p[0] == 1 and p[1] == 1 and p[2] == 2 and p[4] == 1:
                mine = next(r for r in rows if r["k"] == p[3])
                flag = "ok" if mine["max_E"] == row["max_E"] else "MISMATCH"
                print(f"  k={p[3]:>2}: exact {mine['max_E']}, measured {row['max_E']}  {flag}")
    except FileNotFoundError:
        print("  (von-e-203.json absent)")


if __name__ == "__main__":
    main()
