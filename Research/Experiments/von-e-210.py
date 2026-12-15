"""von-e-210 — the far/dead/live census on a larger repeated-level fibre.

`VON-C-000402` censused the `(1,1,2,1,1)` fibre and found that **every** omission of every rung-`r` maximiser is *far*: no dead and no live small-gap
omissions. That was the smallest repeated-level fibre, so the question is whether it is an artefact of size. This runs the same classification
(`von-e-209`'s `classify`, via `down_counts`/`up_counts`/`chains_through`) on two larger fibres:

    (1,1,2,2,1)   27,648 families     (repeated level in the middle)
    (1,2,1,1)         48 families     (repeated level at the bottom)
    (1,1,2)            4 families     (repeated level at the TOP -- only one direction of repair available)

An omitted pair `(u,v)` is FAR (level gap `>= n-r+2`), DEAD (small gap, but on no chain of `r+1` nodes once the edge is added) or LIVE (small gap and on
such a chain). The claim under test is the strong one: **no maximiser has a small-gap omission at all** — neither live nor dead.
"""

import importlib.util
import json
import pathlib


def load(name):
    spec = importlib.util.spec_from_file_location(name, pathlib.Path(__file__).with_name(f"{name}.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


e208 = load("von-e-208")
e209 = load("von-e-209")


def census(profile):
    n = len(profile) - 1
    fams = list(e208.families(profile))
    rows = []
    live = []
    for r in range(1, n + 1):
        vals = [(e208.ladder(f, profile)[r], f) for f in fams]
        mx = max(v for v, _ in vals)
        argmax = [f for v, f in vals if v == mx]
        counts = {"far": 0, "dead": 0, "live": 0}
        for f in argmax:
            for (u, v) in e208.omissions(f):
                c = e209.classify(f, u, v, r, n)
                counts[c.lower()] += 1
                if c == "LIVE":
                    live.append({"profile": list(profile), "rung": r,
                                 "pair": [list(u), list(v)],
                                 "family": {str(k): [list(w) for w in f[k]] for k in f}})
        rows.append({"rung": r, "max": mx, "num_maximisers": len(argmax), **counts})
    return rows, live


def main():
    out = {"experiment": "von-e-210",
           "claim": "no maximiser has a small-gap omission at all (neither live nor dead)",
           "by_profile": {}, "live": []}
    ok = True
    for profile in [(1, 1, 2, 2, 1), (1, 2, 1, 1), (1, 1, 2)]:
        rows, live = census(profile)
        holds = all(row["dead"] == 0 and row["live"] == 0 for row in rows)
        ok = ok and holds
        out["by_profile"][str(list(profile))] = {"rows": rows, "holds": holds}
        out["live"].extend(live[:3])
    out["all_hold"] = ok
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2, sort_keys=True))

    for profile, data in out["by_profile"].items():
        print(f"profile {profile}")
        print(f"  {'rung':>4} {'max':>4} {'#max':>6} {'far':>6} {'dead':>5} {'live':>5}")
        for row in data["rows"]:
            print(f"  {row['rung']:>4} {row['max']:>4} {row['num_maximisers']:>6} "
                  f"{row['far']:>6} {row['dead']:>5} {row['live']:>5}")
        print(f"  holds: {data['holds']}")
    print(f"claim holds on every profile: {out['all_hold']}  (live witnesses: {len(out['live'])})")


if __name__ == "__main__":
    main()
