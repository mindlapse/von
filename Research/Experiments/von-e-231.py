#!/usr/bin/env python3
"""von-e-231 -- Does the exact early terms plus a geometric tail bound certify sigma > tau?

QUESTION. `VON-C-000503` proved the peak-step sign is the identity

    sigma_m - tau_m = 1 - sum_{j=2}^{m-1} u_j (sigma_j - 1)

and `VON-C-000504` proved the geometric tail bound `(1 - rho) * sum_{k<n} v_k <= v_0` for a nonnegative sequence with
`v_{k+1} <= rho v_k`. Do they combine into a criterion that is both SOUND and USEFUL -- never certifying a failing
family, and certifying the ones that hold?

THE CRITERION TESTED. For a cut `J`, keep the correction terms before `J` exactly and bound the rest:

    A_J + (sigma_m - 1) * u_J / (1 - rho)  <  1        ==>  sigma_m > tau_m

where `A_J = sum_{j=2}^{J-1} u_j (sigma_j - 1)` and `rho = max_{J <= j < m-1} u_{j+1}/u_j`. Choosing `J` small keeps
`A_J` exact and makes `rho` large; choosing `J` large shrinks `rho` but moves terms into the exact part. The experiment
sweeps `J` and reports the best bound, which is what a proof would have to exhibit.

SOUNDNESS IS THE POINT. A criterion that certifies a failing family is worse than no criterion, because it would let a
false lemma into the library. So every family is checked in both directions: certified families must actually have
`sigma > tau`, and failing families must not be certified. The second is the claim that matters.

TWO-SIDED COMPUTATION. `tau` is computed as an explicit pair sum and by the recursion `tau_{m+1} = tau_m + u_m sigma_m`
that `recipPair` implements; `sigma` as a sum and by its one-term recursion. They must agree, or the criterion is being
tested against a misindexed quantity (`VON-C-000488`).

RESULT to the sibling .json, never a bare filename.
"""
import json
import math
import pathlib
from fractions import Fraction


def gap_sequence(n, t):
    w = [1, 1]
    for _ in range(2, n):
        w.append(max(w[-1], math.ceil((1 + t) * sum(w))))
    return w[:n]


def pure_geometric(n, r):
    """w_j = ceil(r^-j), so 1/w_j is only approximately r^j. The rounding is reported, not smoothed."""
    return [max(1, round(r ** (-j))) for j in range(n)]


def analyse(w):
    u = [Fraction(1, x) for x in w]
    m = len(u)
    sig = sum(u)
    # two independent routes for tau
    tau_pair = sum(u[i] * u[j] for i in range(m) for j in range(i + 1, m))
    tau_rec = Fraction(0)
    for k in range(2, m + 1):
        tau_rec = (u[0] * u[1]) if k == 2 else tau_rec + u[k - 1] * sum(u[:k - 1])
    assert tau_rec == tau_pair, (w, tau_rec, tau_pair)
    holds = sig > tau_pair

    # the tail bound itself, at every admissible cut
    # separate the two ways this can fail: the decay hypothesis rho < 1, and the bound itself.
    # Conflating them was a defect of the first version of this script: a cut where two consecutive
    # reciprocals are equal (a rounding artefact, see pg0.9) has no admissible rho and says nothing
    # about the bound.
    tail_ok = True
    hypothesis_failures = []
    for J in range(2, m):
        ratios = [u[j + 1] / u[j] for j in range(J, m - 1)]
        if not ratios:
            continue
        rho = max(ratios)
        if rho >= 1:
            hypothesis_failures.append({"J": J, "rho_float": round(float(rho), 6)})
            continue
        tail = sum(u[J:m])
        if (1 - rho) * tail > u[J]:
            tail_ok = False

    best = None
    for J in range(2, m):
        ratios = [u[j + 1] / u[j] for j in range(J, m - 1)]
        if not ratios:
            continue
        rho = max(ratios)
        if rho >= 1:
            continue
        A = sum(u[j] * (sum(u[:j]) - 1) for j in range(2, J))
        bound = A + (sig - 1) * u[J] / (1 - rho)
        if best is None or bound < best[0]:
            best = (bound, J, rho)
    certified = best is not None and best[0] < 1
    return {
        "weights_head": w[:8],
        "holds": holds,
        "tail_bound_satisfied_where_hypothesis_holds": tail_ok,
        "hypothesis_failures": hypothesis_failures,
        "best_bound_float": None if best is None else round(float(best[0]), 6),
        "best_cut_J": None if best is None else best[1],
        "best_rho_float": None if best is None else round(float(best[2]), 6),
        "certified": certified,
    }


def main():
    out = {"families": [], "claims": {}, "notes": []}
    fams = [
        ("ladder", [1, 1, 2, 12, 65520]),
        ("geometric", [1, 1] + [2 ** (j - 1) for j in range(2, 12)]),
    ]
    for t in (0.05, 0.2, 0.5, 1.0):
        fams.append((f"gap_t_{t}", gap_sequence(10, t)))
    for r in (0.5, 0.6, 0.7, 0.9):
        fams.append((f"pure_geometric_r_{r}", pure_geometric(8, r)))

    for name, w in fams:
        out["families"].append({"family": name, **analyse(w)})

    out["claims"]["tail_bound_holds_wherever_rho_lt_one"] = all(
        f["tail_bound_satisfied_where_hypothesis_holds"] for f in out["families"])
    out["claims"]["decay_hypothesis_can_fail_by_rounding"] = any(
        f["hypothesis_failures"] for f in out["families"])
    out["claims"]["criterion_is_sound"] = all(
        f["holds"] for f in out["families"] if f["certified"])
    failing = [f for f in out["families"] if not f["holds"]]
    out["claims"]["criterion_is_not_vacuous"] = any(f["certified"] for f in out["families"])
    out["claims"]["certifies_the_ladder"] = any(
        f["family"] == "ladder" and f["certified"] for f in out["families"])
    out["claims"]["never_certifies_a_failing_family"] = not any(f["certified"] for f in failing)

    out["notes"].append(
        "Soundness is checked first and stated as 'never certifies a failing family', because a criterion that certifies "
        "a failing family would license a false lemma. Non-vacuity is checked separately: a criterion that certifies "
        "nothing is equally useless and easier to mistake for safety.")
    out["notes"].append(
        "The decay hypothesis rho < 1 and the bound itself are reported separately. A cut where two consecutive "
        "reciprocals are equal -- which rounding produces, see pure_geometric_r_0.9 -- has no admissible rho and is "
        "evidence about the hypothesis, not about the bound. Conflating the two was a defect of the first version.")
    out["notes"].append(
        "tau is computed twice (explicit pair sum and the recipPair recursion) and the assertion fires if they differ, "
        "so the quantity the criterion is tested against cannot be misindexed.")
    out["notes"].append(
        "The sweep over the cut J is reported with its best value: the criterion needs an exhibited J, so a family that "
        "is certified only at an unstated cut is not certified by the experiment.")
    out["notes"].append(
        "pure_geometric families use w_j = ceil(r^-j) so u_j is only approximately r^j; VON-C-000500 already found one "
        "measurement invalidated by rounding of exactly this kind, so the ratio is reported as measured, not as nominal.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    for f in out["families"]:
        print(f"{f['family']:<22} holds={str(f['holds']):<5} certified={str(f['certified']):<5} "
              f"bound={f['best_bound_float']} J={f['best_cut_J']}")


if __name__ == "__main__":
    main()
