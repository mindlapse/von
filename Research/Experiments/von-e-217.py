"""von-e-217 — the capacity formula, corrected: it is an elementary symmetric function, not a binomial.

`VON-C-000421` claimed that the number of chains of `r+1` nodes realising two ordered edges `(a,b)`, `(c,d)` is the binomial `C(B+M+A, s)`, where `B, M, A` count the
*occupied levels* in the three free regions. `von-e-216` checked that on 2,561,056 pairs of omitted edges with no mismatch — and it is nevertheless **false**, with a
two-line counterexample:

    profile (1,1,2,1,1), rung 4, edges (0→1) at levels 0,1 and (3→4) at levels 3,4.
    The only free level is 2, which holds **two** nodes, and s = 5 − 4 = 1.
    True count: 2 (either node at level 2).  Formula: C(1,1) = 1.

**Why the census could not see it.** In the fibre families of `von-e-208`, every node's kids form a *nonempty* subset of the previous level, so when the previous level
holds a single node, the edge from it is **forced**. In `(1,1,2,1,1)` the level-3 node is the only one at its level, so `3 → 4` is present in every family and can
never be an omission. The tested pairs were always pairs of *omitted* edges, so no test ever left a multi-node level free. The census was correct on its domain and
the domain was narrower than the claim.

**The corrected formula.** A chain realising both edges is determined by its **level set** together with a choice of one node at each chosen level: the four edge
nodes are forced, and the `s` spare nodes occupy `s` free levels chosen freely. So

    #chains = Σ over s-element subsets L of the free levels of Π_{h ∈ L} mult(h)

— the elementary symmetric function `e_s` of the multiplicities of the free levels. The binomial `C(#free levels, s)` is exactly the case where every free level holds
one node, which is the chain profile and *not* the general one.

This experiment checks the corrected formula on **arbitrary pairs of edges**, not only omitted ones, so multi-node free levels are exercised, and reports both the
corrected count and how often the old binomial would have been wrong.
"""

import importlib.util
import itertools
import json
import pathlib

_spec = importlib.util.spec_from_file_location("e208", pathlib.Path(__file__).with_name("von-e-208.py"))
assert _spec is not None and _spec.loader is not None
e208 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(e208)


def nodes_of(profile):
    return [(h, i) for h, p in enumerate(profile) for i in range(p)]


def full_kids(nodes):
    return {v: frozenset(u for u in nodes if u[0] < v[0]) for v in nodes}


def chains_of_size(fam, size):
    out = []
    for combo in itertools.combinations(sorted(fam.keys()), size):
        seq = sorted(combo, key=lambda x: (x[0], x[1]))
        if len({x[0] for x in seq}) != size:
            continue
        if all(seq[i] in fam[seq[i + 1]] for i in range(size - 1)):
            out.append(tuple(seq))
    return out


def free_levels(profile, e, f):
    """Levels usable by spare nodes for the ordered pair, or None if the pair is impossible."""
    a, b = e
    c, d = f
    if not (b[0] <= c[0]):
        e, f = f, e
        a, b, c, d = c, d, a, b
    if not (b[0] <= c[0]):
        return None                                     # interleaving intervals
    if b[0] == c[0] and b != c:
        return None                                     # two nodes at one level
    shared = (b == c)
    used = {a[0], b[0], c[0], d[0]} if not shared else {a[0], b[0], d[0]}
    lv = [h for h in range(len(profile)) if profile[h] > 0]
    below = [h for h in lv if h < a[0] and h not in used]
    between = [] if shared else [h for h in lv if b[0] < h < c[0] and h not in used]
    above = [h for h in lv if h > d[0] and h not in used]
    return sorted(set(below) | set(between) | set(above)), (3 if shared else 4)


def symmetric_count(profile, lvls, s):
    """Σ over s-subsets of lvls of the product of multiplicities (elementary symmetric function)."""
    if s < 0 or s > len(lvls):
        return 0
    total = 0
    for sub in itertools.combinations(lvls, s):
        prod = 1
        for h in sub:
            prod *= profile[h]
        total += prod
    return total


def main():
    profiles = [(1, 1, 2, 1, 1), (1, 1, 2, 2, 1), (1, 1, 3, 1), (1, 2, 1, 1, 1), (2, 2, 2)]
    report = []
    bad_new = []
    old_wrong = 0
    old_wrong_example = None
    checked = 0
    for profile in profiles:
        n = len(profile) - 1
        nodes = nodes_of(profile)
        full = full_kids(nodes)
        edges = [(u, v) for v in nodes for u in nodes if u[0] < v[0]]
        for r in range(1, n + 1):
            chains = chains_of_size(full, r + 1)
            cell_bad = 0
            for e, f in itertools.combinations(edges, 2):
                brute = 0
                for ch in chains:
                    prs = {(ch[i], ch[i + 1]) for i in range(len(ch) - 1)}
                    if e in prs and f in prs:
                        brute += 1
                fl = free_levels(profile, e, f)
                if fl is None:
                    pred = 0
                    old = 0
                else:
                    lvls, used = fl
                    s = (r + 1) - used
                    pred = symmetric_count(profile, lvls, s)
                    old = 0 if (s < 0 or s > len(lvls)) else __import__("math").comb(len(lvls), s)
                checked += 1
                if brute != pred:
                    cell_bad += 1
                    if len(bad_new) < 4:
                        bad_new.append({"profile": list(profile), "rung": r,
                                        "pairs": [list(e), list(f)], "brute": brute, "predicted": pred})
                if old != brute:
                    old_wrong += 1
                    if old_wrong_example is None:
                        old_wrong_example = {"profile": list(profile), "rung": r,
                                             "pairs": [list(e), list(f)], "brute": brute, "binomial": old}
            report.append({"profile": list(profile), "rung": r,
                           "chains": len(chains), "pairs": len(edges) * (len(edges) - 1) // 2,
                           "corrected_mismatches": cell_bad})
    out = {
        "experiment": "von-e-217",
        "question": "is the chain count an elementary symmetric function of the free-level multiplicities?",
        "formula_corrected": "#chains = sum over s-subsets L of free levels of prod_{h in L} mult(h)",
        "pairs_checked": checked,
        "corrected_mismatches": len(bad_new),
        "corrected_mismatch_examples": bad_new,
        "old_binomial_wrong": old_wrong,
        "old_binomial_example": old_wrong_example,
        "report": report,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "report"}, indent=1))


if __name__ == "__main__":
    main()
