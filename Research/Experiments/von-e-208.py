"""von-e-208 — does the plateaus's gap law survive a repeated level?

`VON-C-000399` proved, for level families with one node per level: the rung-`r` total is unchanged exactly when every *omitted* edge spans a gap of at
least `n − r + 2` (an edge with a smaller gap lies on a chain of `r+1` nodes and is load-bearing).

With a repeated level the picture changes: a "full" family does not exist (two nodes at one level must differ), so the maximiser cannot be described as
"full minus omissions". The question this experiment asks is the weaker, testable one:

    (G) on a fibre with profile p, every rung-r maximiser omits only pairs (u, v) with level gap H v − H u >= n − r + 2,

i.e. every *small*-gap pair is present in every maximiser. If (G) fails, the gap law is a chain-profile phenomenon and the frontier statement must say so.

Objects are level families over a fixed profile: nodes are (level, index); a node at level `h` has kids = a nonempty subset of level `h−1` nodes together
with any subset of levels `≤ h−2`. This is exactly the set of trees with that level profile, with no codes involved.
"""

import itertools
import json
import pathlib


def families(profile):
    """All level families with the given profile. A node is (level, index); kids are given by a dict."""
    nodes = [(h, i) for h, p in enumerate(profile) for i in range(p)]
    by_level = {h: [(h, i) for i in range(p)] for h, p in enumerate(profile)}
    top = max(profile_len for _, profile_len in [(0, len(profile))])
    # build choices level by level
    choices = [None] * len(profile)
    for h in range(1, len(profile)):
        below = [u for lv in range(h) for u in by_level[lv]]
        prev = by_level[h - 1]
        opts = []
        # each node at level h: a nonempty subset of level h-1, plus arbitrary subset of levels <= h-2
        rest = [u for lv in range(h - 1) for u in by_level[lv]]
        for _ in by_level[h]:
            per_node = []
            for r in range(1, len(prev) + 1):
                for sub in itertools.combinations(prev, r):
                    for m in range(2 ** len(rest)):
                        extra = {rest[i] for i in range(len(rest)) if (m >> i) & 1}
                        per_node.append(frozenset(set(sub) | extra))
            opts.append(per_node)
        choices[h] = opts
    level_range = range(1, len(profile))
    for combo in itertools.product(*[itertools.product(*choices[h]) for h in level_range]):
        fam = {by_level[0][0]: frozenset()}
        for h, node_kids in zip(level_range, combo):
            for node, kk in zip(by_level[h], node_kids):
                fam[node] = kk
        yield fam


def ladder(fam, profile):
    n = len(profile) - 1
    # chainCount[r][node] = chains of r+1 nodes topped at node
    nodes = list(fam.keys())
    C = {v: 1 for v in nodes}
    totals = [sum(C.values())]          # rung 0 = width
    for _r in range(1, n + 1):
        C = {v: sum(C[u] for u in fam[v]) for v in nodes}
        totals.append(sum(C.values()))
    return totals


def omissions(fam):
    """Every pair (u, v) with u a strict lower level of v and u not a child of v."""
    out = []
    for v, kids in fam.items():
        hv = v[0]
        for u in fam:
            if u[0] < hv and u not in kids:
                out.append((u, v))
    return out


def main():
    rows = []
    for profile in [(1, 1, 2, 1, 1), (1, 1, 2, 2, 1), (1, 2, 1, 1)]:
        n = len(profile) - 1
        fams = list(families(profile))
        for r in range(1, n + 1):
            vals = [(ladder(f, profile)[r], f) for f in fams]
            mx = max(v for v, _ in vals)
            argmax = [f for v, f in vals if v == mx]
            # (G): every omission has level gap >= n - r + 2
            ok = all(v[0] - u[0] >= n - r + 2 for f in argmax for (u, v) in omissions(f))
            witnesses = [f for f in argmax
                         if any(v[0] - u[0] < n - r + 2 for (u, v) in omissions(f))]
            rows.append({
                "profile": list(profile),
                "n": n,
                "rung": r,
                "families": len(fams),
                "max": mx,
                "num_maximisers": len(argmax),
                "holds": ok,
                "counterexamples": len(witnesses),
            })

    out = {
        "experiment": "von-e-208",
        "question": "on a fibre with a repeated level, does every rung-r maximiser omit only pairs with level gap >= n-r+2?",
        "claim (G)": "yes -- if it fails, the gap law of VON-C-000399 is a chain-profile phenomenon",
        "all_hold": all(row["holds"] for row in rows),
        "rows": rows,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    print(f"{'profile':>18} {'rung':>4} {'fams':>5} {'max':>4} {'#max':>5}  (G)")
    for row in rows:
        print(f"{str(tuple(row['profile'])):>18} {row['rung']:>4} {row['families']:>5} {row['max']:>4} "
              f"{row['num_maximisers']:>5}  {row['holds']}")
    print(f"(G) holds on every (profile, rung): {out['all_hold']}")


if __name__ == "__main__":
    main()
