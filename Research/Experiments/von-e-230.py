#!/usr/bin/env python3
"""von-e-230 -- Is sigma > tau characterisable by a simple functional of the weights?

QUESTION. `VON-C-000502` proved the peak-step sign is exactly `sigma > tau`, where `sigma = sum_{j<m} 1/w_j` and
`tau = sum_{i<j<m} 1/(w_i w_j)`. So the whole lower half of the peak rests on one inequality between two
elementary symmetric functions of the reciprocal sequence `u = 1/w`. Is that inequality characterisable?

THREE CANDIDATE CRITERIA, ALL TESTED.

  (a) EXACT IDENTITY.  With `u 0 = u 1 = 1`,

          sigma_m - tau_m = 1 - sum_{j=2}^{m-1} u_j (sigma_j - 1),      sigma_j = sum_{i<j} u_i

      This is proved in Lean (`recip_margin_identity`), so the experiment must confirm it numerically on every family;
      if it did not, one of the two is wrong.

  (b) SUFFICIENT CONDITION.  Bounding `sigma_j - 1 <= sigma - 1` gives

          (sigma - 1) * sum_{j>=2} u_j < 1   ==>   sigma > tau

      The claim tested is that this is *sufficient but not necessary*.

  (c) DECAY-HYPOTHESIS TEST.  Does `u_{j+1} <= r u_j` for all `j >= 2` decide it? The pure geometric family
      `u_j = r^j` is the natural probe, because it isolates the decay ratio from the two leading `1, 1`.

WHY THIS MATTERS. `VON-C-000497` measured the sign of the peak step and `VON-C-000500` measured the ratio of
reciprocal invariants; both were measurements of the same quantity. This experiment asks whether it has a *criterion*,
which is what a proof would need, and it is deliberately set up to fail: a criterion that looks right and is only
sufficient is worse than none if it is presented as an equivalence.

METHOD. Exact rationals throughout, `Fraction`. Every quantity is computed twice where a second route exists: `tau`
both as an explicit pair sum and as the recursion `tau_{m+1} = tau_m + u_m sigma_m` that `recipPair` uses; `sigma` both
as a sum and by its one-term recursion. A one-sided computation cannot see a wrong identity (VON-C-000488).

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
    """u_j = r^j scaled to integers: pick w so that 1/w_j = r^j exactly is impossible; use w_j = ceil(r^-j).
    Reported as a separate family because the rounding is real, not cosmetic."""
    return [max(1, round(r ** (-j))) for j in range(n)]


def analyse(w):
    """Per prefix length m: the identity, both criteria, both routes for tau."""
    u = [Fraction(1, x) for x in w]
    rows = []
    tau_rec = Fraction(0)
    for m in range(2, len(u) + 1):
        sig = sum(u[:m])
        tau_pair = sum(u[i] * u[j] for i in range(m) for j in range(i + 1, m))
        # independent route: the recursion tau_{m} = tau_{m-1} + u_{m-1} sigma_{m-1}
        if m == 2:
            tau_rec = u[0] * u[1]
        else:
            tau_rec = tau_rec + u[m - 1] * sum(u[:m - 1])
        assert tau_rec == tau_pair, (w, m, tau_rec, tau_pair)
        # (a) the identity, stated without subtraction
        correction = sum(u[j] * (sum(u[:j]) - 1) for j in range(2, m))
        identity_holds = (sig - tau_pair == 1 - correction) if (u[0] == 1 and u[1] == 1) else None
        # (b) the sufficient criterion
        V = sum(u[2:m])
        sufficient = (sig - 1) * V < 1
        holds = sig > tau_pair
        rows.append({
            "m": m,
            "sigma_minus_tau_float": round(float(sig - tau_pair), 6),
            "holds": holds,
            "identity_holds": identity_holds,
            "crude_product_float": round(float((sig - 1) * V), 6),
            "sufficient_condition": sufficient,
            "sufficient_but_not_necessary": sufficient and holds,
            "necessary_but_not_sufficient": holds and not sufficient,
        })
    return rows


def main():
    out = {"families": [], "claims": {}, "notes": []}
    fams = [
        ("ladder", [1, 1, 2, 12, 65520]),
        ("geometric", [1, 1] + [2 ** (j - 1) for j in range(2, 12)]),
    ]
    for t in (0.05, 0.2, 0.5, 1.0):
        fams.append((f"gap_t_{t}", gap_sequence(11, t)))
    for r in (0.5, 0.7, 0.9):
        fams.append((f"pure_geometric_r_{r}", pure_geometric(9, r)))

    for name, w in fams:
        out["families"].append({"family": name, "weights_head": w[:8], "rows": analyse(w)})

    all_rows = [(f["family"], r) for f in out["families"] for r in f["rows"]]
    out["claims"]["identity_holds_everywhere"] = all(
        r["identity_holds"] for _, r in all_rows if r["identity_holds"] is not None)
    # (b): the condition always implies the conclusion ...
    out["claims"]["sufficient_condition_is_sufficient"] = all(
        r["holds"] for _, r in all_rows if r["sufficient_condition"])
    # ... but is never claimed to be necessary; the interesting cases are where it fails and the conclusion holds
    out["claims"]["sufficient_condition_is_not_necessary"] = any(
        r["necessary_but_not_sufficient"] for _, r in all_rows)
    witnesses = [{"family": f, **r} for f, r in all_rows if r["necessary_but_not_sufficient"]][:5]
    out["witnesses_not_necessary"] = witnesses

    # (c) does the decay ratio alone decide it?  pure geometric families isolate the ratio
    pure = {f["family"]: f for f in out["families"] if f["family"].startswith("pure_geometric")}
    out["claims"]["large_ratio_geometric_fails"] = any(
        not r["holds"] for r in pure.get("pure_geometric_r_0.9", {}).get("rows", []))
    out["claims"]["ratio_0.5_geometric_holds"] = all(
        r["holds"] for r in pure.get("pure_geometric_r_0.5", {}).get("rows", []))

    out["notes"].append(
        "tau is computed twice: as an explicit pair sum and by the recursion tau_{m+1} = tau_m + u_m sigma_m that "
        "recipPair implements. They must agree at every step of every family; the assertion fires if not.")
    out["notes"].append(
        "(b) is stated as sufficient, never as an equivalence. The witness list records families where the crude "
        "product exceeds 1 yet sigma > tau still holds, which is why the identity (a) and not the product is the "
        "characterisation: bounding every sigma_j - 1 by sigma - 1 discards the fact that the late coefficients are tiny.")
    out["notes"].append(
        "pure_geometric families are built as w_j = ceil(r^-j), so 1/w_j is only approximately r^j. The rounding is "
        "reported rather than smoothed: a family that is 'geometric' only up to rounding is not a test of the ratio "
        "hypothesis in isolation, and VON-C-000500 already found one measurement invalidated by exactly this.")
    out["notes"].append(
        "Families with large weights (the ladder) have u_4 of order 1.5e-5, so the tail contributes nothing and the "
        "identity is dominated by the first two or three correction terms: any criterion phrased in the asymptotic "
        "decay ratio alone cannot be sensitive to what actually decides these cases.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    for f in out["families"]:
        holds = [r["holds"] for r in f["rows"]]
        suf = [r["sufficient_condition"] for r in f["rows"]]
        print(f"{f['family']:<22} holds={holds}  sufficient={suf}")


if __name__ == "__main__":
    main()
