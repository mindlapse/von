"""von-e-214 — is the deficit's distribution recoverable past rung 2?

`VON-C-000417` proved the deficit `D` equals the number of full chains carrying at least one missing edge, and `VON-C-000418` proved that `D + excess` equals the
total `P` of missing edges counted over chains. Writing `n_k` for the number of full chains with exactly `k` missing consecutive pairs, that is

    D = Σ_{k ≥ 1} n_k          P = Σ_{k ≥ 1} k · n_k

— the first two moments of the distribution `(n_1, n_2, …, n_r)`, since a chain of `r+1` nodes has `r` consecutive pairs. `VON-C-000417` and `-000418` both record
that `(D, P)` therefore cannot determine the distribution once `r ≥ 3`, but that was an argument from counting unknowns, not a demonstration.

This experiment demonstrates it, and asks what would suffice:

  (a) exhibit two graded families with the **same `(D, P)`** and **different distributions** at rung 3 — a constructive proof of insufficiency;
  (b) test whether adding the third invariant `Z = #{chains with ≥ 2 missing edges}` suffices — i.e. whether `(D, P, Z)` determines `(n_1, n_2, n_3)`;
  (c) report the minimal `k` at which the distribution acquires a third unknown, on this profile.

If (b) fails, the honest conclusion is that each further moment buys exactly one more entry of the distribution and there is no small invariant list — which ends the
"quantify the deficit by counting omissions" programme at rung 2 and says why.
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


def distribution(profile, fam, r):
    """(n_1, …, n_r) for the full chains of `r+1` nodes at this rung."""
    nodes = nodes_of(profile)
    full = full_kids(nodes)
    omitted = {(u, v) for v in nodes for u in nodes if u[0] < v[0] and u not in fam[v]}
    counts = [0] * (r + 1)          # index k = number of missing consecutive pairs
    for c in chains_of_size(full, r + 1):
        pairs = {(c[i], c[i + 1]) for i in range(len(c) - 1)}
        k = len(pairs & omitted)
        counts[k] += 1
    return counts


def census(profile):
    n = len(profile) - 1
    fams = list(e208.families(profile))
    rows = []
    witness = None
    z_witness = None
    for r in range(1, n + 1):
        # map (D, P) -> set of distributions ; map (D, P, Z) -> set of distributions
        byDP = {}
        byDPZ = {}
        byDPM = {}
        for f in fams:
            dist = distribution(profile, f, r)
            D = sum(dist[1:])
            P = sum(k * dist[k] for k in range(1, r + 1))
            Z = sum(dist[2:])
            # M = sum over chains of C(k,2): the pair count that has a closed form (VON-C-000421)
            M = sum((k * (k - 1) // 2) * dist[k] for k in range(1, r + 1))
            byDP.setdefault((D, P), set()).add(tuple(dist))
            byDPZ.setdefault((D, P, Z), set()).add(tuple(dist))
            byDPM.setdefault((D, P, M), set()).add(tuple(dist))
        dp_amb = [k for k, v in byDP.items() if len(v) > 1]
        dpz_amb = [k for k, v in byDPZ.items() if len(v) > 1]
        dpm_amb = [k for k, v in byDPM.items() if len(v) > 1]
        rows.append({
            "rung": r,
            "families": len(fams),
            "distinct_DP": len(byDP),
            "DP_ambiguous": len(dp_amb),
            "distinct_DPZ": len(byDPZ),
            "DPZ_ambiguous": len(dpz_amb),
            "distinct_DPM": len(byDPM),
            "DPM_ambiguous": len(dpm_amb),
        })
        if dp_amb and witness is None:
            key = dp_amb[0]
            witness = {"rung": r, "D,P": list(key), "distributions": sorted(byDP[key])}
        if dpz_amb and z_witness is None:
            key = dpz_amb[0]
            z_witness = {"rung": r, "D,P,Z": list(key), "distributions": sorted(byDPZ[key])}
    return {"profile": list(profile), "families": len(fams), "rows": rows,
            "DP_insufficient_witness": witness, "DPZ_insufficient_witness": z_witness}


def main():
    profiles = [(1, 1, 2, 1, 1), (1, 1, 2, 2, 1), (1, 1, 3, 1), (1, 2, 1, 1, 1)]
    results = [census(p) for p in profiles]
    out = {
        "experiment": "von-e-214",
        "question": "does (D, P) — or (D, P, Z) — determine the missing-edge distribution of the full chains?",
        "profiles": results,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
    for res in results:
        print("profile", res["profile"], "families", res["families"])
        for row in res["rows"]:
            print("  ", row)
        print("   DP witness:", json.dumps(res["DP_insufficient_witness"]))
        print("   DPZ witness:", json.dumps(res["DPZ_insufficient_witness"]))


if __name__ == "__main__":
    main()
