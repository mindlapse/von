"""von-e-209 — are a maximiser's omissions always far or dead?

`VON-C-000400` measured that on a repeated-level fibre every rung-`r` maximiser omits only *far* pairs (level gap `>= n - r + 2`). `VON-C-000401`
refuted the local proof of that: adding a small-gap edge sometimes changes nothing, because the edge lies on no chain of `r+1` nodes — the pair is
*dead*. So the honest statement cannot be "maximisers omit only far pairs"; the counterexamples of `-000401` are maximisers of nothing, and the claim
has to be repaired to:

    (G')  every omission of a rung-r maximiser is FAR or DEAD.

An omitted pair `(u, v)` is

    FAR   if  level v - level u >= n - r + 2,
    DEAD  if it lies on no chain of r+1 nodes inside the family-with-the-edge-added,
          i.e. sum over i of (#i-node chains ending at u) * (#(r-i)-node chains starting at v) = 0.

This experiment censuses the maximisers of the `(1,1,2,1,1)` fibre (768 families) by that classification. If (G') fails, the counterexample is the new
obstruction; if it holds, the census says exactly what a proof must exclude.
"""

import importlib.util
import json
import pathlib

spec = importlib.util.spec_from_file_location("e208", pathlib.Path(__file__).with_name("von-e-208.py"))
e208 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(e208)


def down_counts(fam, depth):
    """down[i][u] = number of chains of i+1 nodes ending at u (i edges)."""
    node_list = list(fam.keys())
    down = [{u: 1 for u in node_list}]
    for _ in range(depth):
        prev = down[-1]
        down.append({u: sum(prev[w] for w in fam[u]) for u in node_list})
    return down


def up_counts(fam, depth):
    """up[j][v] = number of chains of j+1 nodes starting at v (j edges going up)."""
    node_list = list(fam.keys())
    parents = {u: [w for w in node_list if u in fam[w]] for u in node_list}
    up = [{u: 1 for u in node_list}]
    for _ in range(depth):
        prev = up[-1]
        up.append({u: sum(prev[w] for w in parents[u]) for u in node_list})
    return up


def chains_through(fam, u, v, r):
    """Number of chains of r+1 nodes that use the edge u -> v, once that edge is present."""
    down = down_counts(fam, r)
    up = up_counts(fam, r)
    total = 0
    for i in range(0, r):            # i nodes below u, r-1-i above v
        total += down[i][u] * up[r - 1 - i][v]
    return total


def classify(fam, u, v, r, n):
    if v[0] - u[0] >= n - r + 2:
        return "far"
    if chains_through(fam, u, v, r) == 0:
        return "dead"
    return "LIVE"


def main():
    profile = (1, 1, 2, 1, 1)
    n = len(profile) - 1
    fams = list(e208.families(profile))
    rows = []
    bad = []
    for r in range(1, n + 1):
        vals = [(e208.ladder(f, profile)[r], f) for f in fams]
        mx = max(v for v, _ in vals)
        argmax = [f for v, f in vals if v == mx]
        counts = {"far": 0, "dead": 0, "LIVE": 0}
        for f in argmax:
            for (u, v) in e208.omissions(f):
                c = classify(f, u, v, r, n)
                counts[c] += 1
                if c == "LIVE":
                    bad.append({"rung": r, "pair": [list(u), list(v)],
                                "family": {str(k): [list(w) for w in f[k]] for k in f},
                                "gap": v[0] - u[0], "chains": chains_through(f, u, v, r)})
        rows.append({"rung": r, "max": mx, "num_maximisers": len(argmax), **counts})
    out = {
        "experiment": "von-e-209",
        "question": "is every omission of a rung-r maximiser FAR or DEAD?",
        "claim (G')": "no maximiser has a LIVE small-gap omission",
        "profile": list(profile),
        "families": len(fams),
        "holds": not bad,
        "rows": rows,
        "live_witnesses": bad[:5],
        "num_live": len(bad),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    print(f"{'rung':>4} {'max':>4} {'#max':>5} {'far':>5} {'dead':>5} {'LIVE':>5}")
    for row in rows:
        print(f"{row['rung']:>4} {row['max']:>4} {row['num_maximisers']:>5} {row['far']:>5} {row['dead']:>5} {row['LIVE']:>5}")
    print(f"(G') holds: {out['holds']}  (live omissions found: {out['num_live']})")


if __name__ == "__main__":
    main()
