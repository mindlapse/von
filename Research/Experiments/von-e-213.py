"""von-e-213 — which families have a linear deficit, and is the condition structural?

`VON-C-000412` showed the rung-`r` deficit is **not** the sum of the omitted pairs' through-counts: the linear formula `D = P` fails on 432 of 768 families at
rung 2 and 256 of 768 at rung 3 of the `(1,1,2,1,1)` profile. Since `D` counts full-family chains using at least one omitted edge and `P` counts each chain once
per omitted edge it uses, the failure is caused by chains that use **two** omitted edges.

At rung 2 the shape of such a chain is forced, which suggests a purely structural condition. A rung-2 chain has three nodes `x < y < z` and two edges; both edges
omitted means the omission set contains the two-step path `x → y → z`. So a chain double-counts exactly when some node `y` is *both* the top of an omitted pair and
the bottom of an omitted pair. Call such a `y` an **elbow**:

    elbow(y)  ⟺  (∃ x, (x, y) omitted) ∧ (∃ z, (y, z) omitted).

The conjecture this experiment tests:

    (E2)  at rung 2,  D = P  ⟺  no elbow exists.

At rung 3 (chains of four nodes, three edges) two omitted edges can also sit in the middle and at the end, so the elbow condition is necessary but perhaps not
sufficient; the experiment measures the rung-3 agreement too, and reports the smallest family where `D = P` fails while no elbow exists, if there is one.

Objects are the graded families of the profile, as in `von-e-208`; `full` is the level-full family on the same nodes and `D = full.total r − fam.total r`.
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
    nodes = sorted(fam.keys(), key=lambda x: (x[0], x[1]))
    out = []
    for combo in itertools.combinations(nodes, size):
        seq = sorted(combo, key=lambda x: (x[0], x[1]))
        if len({x[0] for x in seq}) != size:
            continue
        if all(seq[i] in fam[seq[i + 1]] for i in range(size - 1)):
            out.append(tuple(seq))
    return out


def analyse(profile, fam, r):
    nodes = nodes_of(profile)
    full = full_kids(nodes)
    D = e208.ladder(full, profile)[r] - e208.ladder(fam, profile)[r]
    omitted = {(u, v) for v in nodes for u in nodes if u[0] < v[0] and u not in fam[v]}
    using = [len({(c[i], c[i + 1]) for i in range(len(c) - 1)} & omitted)
             for c in chains_of_size(full, r + 1)]
    P = sum(using)
    # a node is an elbow when it is the top of one omission and the bottom of another
    tops = {v for (_, v) in omitted}
    bottoms = {u for (u, _) in omitted}
    elbows = tops & bottoms
    return {"D": D, "P": P, "elbows": len(elbows), "chains_two": sum(1 for k in using if k >= 2)}


def main():
    profile = (1, 1, 2, 1, 1)
    n = len(profile) - 1
    fams = list(e208.families(profile))
    rows = []
    witness = None
    for r in range(1, n + 1):
        agree = 0
        disagree = 0
        elbow_true = 0
        counter = None
        for f in fams:
            a = analyse(profile, f, r)
            lin = (a["D"] == a["P"])
            no_elbow = (a["elbows"] == 0)
            if lin == no_elbow:
                agree += 1
            else:
                disagree += 1
                if counter is None:
                    counter = {"rung": r, "D": a["D"], "P": a["P"], "elbows": a["elbows"], "linear": lin}
            if no_elbow:
                elbow_true += 1
        rows.append({
            "rung": r,
            "families": len(fams),
            "no_elbow": elbow_true,
            "conjecture_agrees": agree,
            "conjecture_disagrees": disagree,
            "first_disagreement": counter,
        })
        if disagree > 0 and witness is None and counter is not None:
            witness = {"rung": r, "D": counter["D"], "P": counter["P"],
                       "elbows": counter["elbows"], "linear": counter["linear"]}
    out = {
        "experiment": "von-e-213",
        "question": "is the linearity of the deficit the same as 'no elbow' — a node both above an omission and below one?",
        "claim (E2)": "at rung 2, D = P exactly when no node is the top of one omitted pair and the bottom of another",
        "profile": list(profile),
        "families": len(fams),
        "rows": rows,
        "first_non_elbow_disagreement": witness,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
