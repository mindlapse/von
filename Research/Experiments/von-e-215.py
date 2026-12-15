"""von-e-215 — when can two omitted edges lie on one chain, and does that give m_2?

`VON-C-000419` showed one more invariant suffices past rung 2, and that the natural third invariant is `Z = #{chains with ≥ 2 missing edges}`. The arithmetic
quantity that a double count can actually reach is the number of **(chain, unordered pair of missing edges)** incidences,

    M = Σ over full chains of C(k, 2),      k = number of missing consecutive pairs of the chain,

which equals `Σ over unordered pairs {e, f} of omitted edges of #{chains containing both}`. So the closed-form question for `m_2` reduces to two things:

  (Q1) **when can two omitted edges be consecutive pairs of a single chain?** The candidate criterion is geometric: with `e = (a,b)`, `f = (c,d)` and
       `lvl a < lvl b`, `lvl c < lvl d`, the two pairs can co-occur only if their **level intervals do not overlap in the interior** — i.e. `lvl b ≤ lvl c`
       or `lvl d ≤ lvl a` — because a chain visits levels in strict order, so an edge's endpoints must be adjacent among the chosen levels. Touching
       (`b = c`) is allowed and is exactly the elbow of `VON-C-000416`. Capacity then has to fit: a chain of `r+1` nodes must contain 4 nodes (3 if the
       pairs touch) plus enough spare levels below, between and above.
  (Q2) does `M` computed by the incidence sum equal `M` computed as `Σ_s C(k_s, 2)`? (It must — both count the same pairs — but a mismatch would mean the
       criterion used to enumerate incidences is wrong.)

The experiment brute-forces both sides on four profiles and reports the agreement of the criterion with the brute-forced co-occurrence of every pair of omitted
edges, plus the identity check. If the criterion is exact, then `M` has a formula: sum, over unordered pairs of omissions satisfying it, of the number of ways to
fill the three level regions — and `m_2 ≤ M` with equality exactly when no chain carries three missing pairs.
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


def pairs_of(chain):
    return [(chain[i], chain[i + 1]) for i in range(len(chain) - 1)]


def analyse(profile, fam, r):
    nodes = nodes_of(profile)
    full = full_kids(nodes)
    omitted = {(u, v) for v in nodes for u in nodes if u[0] < v[0] and u not in fam[v]}
    chains = chains_of_size(full, r + 1)
    # k per chain, and the two sides of the incidence identity
    ks = []
    direct = 0
    incidences = {}
    for c in chains:
        prs = pairs_of(c)
        k = sum(1 for p in prs if p in omitted)
        ks.append(k)
        direct += k * (k - 1) // 2
        for i in range(len(prs)):
            for j in range(i + 1, len(prs)):
                if prs[i] in omitted and prs[j] in omitted:
                    key = tuple(sorted([prs[i], prs[j]]))
                    incidences[key] = incidences.get(key, 0) + 1
    return {"direct": direct, "incidences": incidences, "ks": ks, "omitted": omitted, "nodes": nodes}


def criterion_ok(a, b, c, d):
    """Criterion (Q1) without the capacity clause: level intervals must not overlap in the interior."""
    return (b[0] <= c[0]) or (d[0] <= a[0])


def main():
    profiles = [(1, 1, 2, 1, 1), (1, 1, 2, 2, 1), (1, 1, 3, 1), (1, 2, 1, 1, 1)]
    report = []
    tot = {"realised": 0, "realised_but_overlap": 0, "geo_but_not_realised": 0}
    examples = {"realised_but_overlap": None, "geo_but_not_realised": None}
    for profile in profiles:
        n = len(profile) - 1
        fams = list(e208.families(profile))
        for r in range(1, n + 1):
            id_ok = 0
            counts = {"realised": 0, "realised_but_overlap": 0, "geo_but_not_realised": 0}
            for f in fams:
                a = analyse(profile, f, r)
                if sum(a["incidences"].values()) == a["direct"]:
                    id_ok += 1
                for e, f2 in itertools.combinations(sorted(a["omitted"]), 2):
                    realised = a["incidences"].get(tuple(sorted([e, f2])), 0) > 0
                    geo = criterion_ok(e[0], e[1], f2[0], f2[1]) or criterion_ok(f2[0], f2[1], e[0], e[1])
                    if realised:
                        counts["realised"] += 1
                        if not geo:
                            counts["realised_but_overlap"] += 1
                            if examples["realised_but_overlap"] is None:
                                examples["realised_but_overlap"] = {
                                    "profile": list(profile), "rung": r, "pairs": [list(e), list(f2)]}
                    elif geo:
                        counts["geo_but_not_realised"] += 1
                        if examples["geo_but_not_realised"] is None:
                            examples["geo_but_not_realised"] = {
                                "profile": list(profile), "rung": r, "pairs": [list(e), list(f2)]}
            for k in counts:
                tot[k] += counts[k]
            report.append({"profile": list(profile), "rung": r, "families": len(fams),
                           "identity_holds": id_ok, **counts})
    out = {
        "experiment": "von-e-215",
        "question": "when two omitted edges share a chain: is disjointness of level interiors necessary?",
        "totals": tot,
        "report": report,
        "examples": examples,
        "reading": (
            "realised_but_overlap counts pairs of omitted edges that DO share a chain while their level intervals overlap in the interior — "
            "the criterion's failures.  geo_but_not_realised counts pairs the geometry permits but no chain realises, i.e. capacity failures, "
            "which the criterion deliberately does not model."
        ),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
