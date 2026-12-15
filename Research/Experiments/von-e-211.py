"""von-e-211 — is the rung-`r` deficit linear in the omissions?

`VON-C-000411` turned the plateau into a characterisation: on an occupied label-monotone profile, a family's rung-`r` total equals the level maximum exactly
when every omitted pair spans a level gap of at least `n − r + 2`. That is a *decision*; the obvious next question is quantitative.

Let `F` be graded by level on a fixed profile, and `full` the level-full family on the same nodes (each node's kids are all nodes of strictly lower level). Since
`F.chains ⊆ full.chains`, the deficit

    D(r) = full.total r − F.total r

counts exactly the chains of the full family that use at least one omitted edge. The first-order guess is that the deficit is the **sum over omitted pairs** of the
number of chains through that pair:

    P(r) = Σ over omitted (u, v) of #{chains of full with r+1 nodes using the edge u → v}.

`P` double-counts chains that use two or more omitted edges. Writing `Q` for the overcount,

    Q(r) = Σ over chains of (#omitted edges the chain uses − 1), taken over chains using ≥ 2,

the identity `D = P − Q` holds **by construction** (with `n_k` = chains using exactly `k` omitted edges, `P = Σ k·n_k` and `Q = Σ (k−1)·n_k`, so
`P − Q = Σ n_k = D`). So this experiment does *not* test `D = P ⟺ Q = 0` — that would be testing its own definitions. What it does measure is

  (a) the model: is `D` really the number of full-family chains using at least one omitted edge?
  (b) the **rate** at which the linear formula `D = P` holds, since that is what a counting theorem would need;
  (c) a witness whenever it fails, so the obstruction is visible.

The honest reading of (b) is a negative result about linearity, not a positive one about `Q`.

Three checks over every graded family of the `(1,1,2,1,1)` profile (768), all rungs:

  (i)   D(r) equals the number of full-family chains using ≥ 1 omitted edge — a check on the model itself;
  (ii)  for how many families does the linear formula `D = P` hold, rung by rung;
  (iii) an explicit smallest witness where it fails, with its overlap term.

If (L) holds the deficit has a linear formula and the successor is a counting theorem; if it fails, the failure rate and an explicit smallest witness are content.
"""

import importlib.util
import itertools
import json
import pathlib

_spec = importlib.util.spec_from_file_location("e208", pathlib.Path(__file__).with_name("von-e-208.py"))
assert _spec is not None and _spec.loader is not None
e208 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(e208)


def profile_nodes(profile):
    return [(h, i) for h, p in enumerate(profile) for i in range(p)]


def full_kids(nodes):
    """The level-full family on these nodes: each node's kids are all nodes of strictly lower level."""
    return {v: frozenset(u for u in nodes if u[0] < v[0]) for v in nodes}


def chains_of_size(fam, size):
    """Every chain of `size` nodes in `fam`, as a tuple sorted by level (top last)."""
    nodes = sorted(fam.keys(), key=lambda x: (x[0], x[1]))
    out = []
    for combo in itertools.combinations(nodes, size):
        seq = sorted(combo, key=lambda x: (x[0], x[1]))
        if len({x[0] for x in seq}) != size:
            continue
        if all(seq[i] in fam[seq[i + 1]] for i in range(size - 1)):
            out.append(tuple(seq))
    return out


def edges_of(chain):
    return frozenset((chain[i], chain[i + 1]) for i in range(len(chain) - 1))


def analyse(profile, fam, r):
    nodes = profile_nodes(profile)
    full = full_kids(nodes)
    D = e208.ladder(full, profile)[r] - e208.ladder(fam, profile)[r]
    omitted = {(u, v) for v in nodes for u in nodes if u[0] < v[0] and u not in fam[v]}
    chains = chains_of_size(full, r + 1)
    using = [len(edges_of(c) & omitted) for c in chains]
    return {
        "D": D,
        "P": sum(using),
        "Q": sum(k - 1 for k in using if k >= 2),
        "chains_using_omissions": sum(1 for k in using if k >= 1),
    }


def main():
    profile = (1, 1, 2, 1, 1)
    n = len(profile) - 1
    fams = list(e208.families(profile))
    rows = []
    model_broken = 0
    maximiser_live = 0
    counterexample = None
    l_iff_q = 0
    l_iff_total = 0
    for r in range(1, n + 1):
        n_eq = 0
        sum_D = 0
        max_D = 0
        n_max = 0
        for f in fams:
            a = analyse(profile, f, r)
            sum_D += a["D"]
            max_D = max(max_D, a["D"])
            if a["D"] != a["chains_using_omissions"]:
                model_broken += 1
            l_iff_total += 1
            if (a["D"] == a["P"]) == (a["Q"] == 0):
                l_iff_q += 1
            if a["D"] == a["P"]:
                n_eq += 1
            elif counterexample is None:
                counterexample = {
                    "rung": r, "D": a["D"], "P": a["P"], "Q": a["Q"],
                    "family": {str(k): sorted([list(w) for w in v]) for k, v in f.items()},
                }
            if a["D"] == 0:
                n_max += 1
                if a["P"] != 0:
                    maximiser_live += 1
        rows.append({
            "rung": r,
            "families": len(fams),
            "deficit_zero": n_max,
            "deficit_sum": sum_D,
            "deficit_max": max_D,
            "linear_holds": n_eq,
            "linear_fails": len(fams) - n_eq,
        })
    out = {
        "experiment": "von-e-211",
        "question": "is the rung-r deficit of a graded family linear in its omissions?",
        "claim tested": "the deficit is linear: D = P, i.e. omissions contribute independently",
        "profile": list(profile),
        "families": len(fams),
        "model_check_failures": model_broken,
        "maximisers_with_live_chain": maximiser_live,
        "L_iff_Q_zero": {"agreements": l_iff_q, "cases": l_iff_total},
        "rows": rows,
        "first_counterexample_to_linearity": counterexample,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "first_counterexample_to_linearity"}, indent=1))
    if counterexample:
        print("first failure of D = P: rung", counterexample["rung"],
              "D =", counterexample["D"], "P =", counterexample["P"], "Q =", counterexample["Q"])


if __name__ == "__main__":
    main()
