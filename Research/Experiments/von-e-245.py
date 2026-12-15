#!/usr/bin/env python3
"""von-e-245 -- is `sigma` the right invariant for `tau <= sigma`?

QUESTION. `von-e-244` bounded the threshold of `tau <= sigma` by `sigma`, reporting that at `h = 4` the largest successful
`sigma` is `2.833333` at `(1,1,2,3)` and the smallest failing one is `3.000000` at `(1,1,2,2)`. That framing assumes the
property is determined by `sigma`. This experiment tests the assumption directly instead of bracketing around it.

THE TEST. Group every family by its exact `sigma`. If any group contains both a family with `tau <= sigma` and one with
`tau > sigma`, then `sigma` does not determine the property, and every "threshold in `sigma`" is a statement about a
sufficient condition rather than about the property. That is the decisive question, and it is answerable by exhaustion.

Also measured, because they are the numbers a future theorem would need:
  * the smallest `sigma` of any failing family, per `h` -- the property is known to be safe below `2` (`VON-C-000526`);
  * the number of failing families per `h`, so the phenomenon is not a single freak;
  * two families sharing a `sigma` on opposite sides of the property, if any exist.

ARITHMETIC. Exact integers with `D = prod w`: `sigma = S/D`, `tau = T/D^2`, and `tau <= sigma <=> T <= S*D`. Families are
grouped by the reduced fraction `S/D`, so "same `sigma`" means exactly the same rational, not approximately.

HONEST LIMIT. Exhaustion is over `w_i <= C` for a stated `C`. A separating pair found inside the box settles the
question; not finding one does not prove `sigma` determines the property.

RESULT to the sibling .json.
"""
import json
import pathlib
from fractions import Fraction


def measures(w):
    D = 1
    for x in w:
        D *= x
    S = 0
    for x in w:
        S += D // x
    T = 0
    for i in range(len(w)):
        for j in range(i + 1, len(w)):
            T += (D // w[i]) * (D // w[j])
    return D, S, T


def main():
    out = {"claims": {}, "per_h": {}, "separating_pairs": [], "notes": []}
    CAP = 18

    for h in (3, 4, 5):
        groups = {}
        n = 0
        fails = 0
        min_fail = None
        best_pair = None
        w = [1] * h

        def rec(i, cur):
            nonlocal n, fails, min_fail, best_pair
            if i == h:
                D, S, T = measures(cur)
                ok = T <= S * D
                key = Fraction(S, D)
                n += 1
                if not ok:
                    fails += 1
                    if min_fail is None or key < min_fail[0]:
                        min_fail = (key, list(cur))
                slot = groups.setdefault(key, [0, 0, None, None])
                if ok:
                    slot[0] += 1
                    if slot[2] is None:
                        slot[2] = list(cur)
                else:
                    slot[1] += 1
                    if slot[3] is None:
                        slot[3] = list(cur)
                return
            for x in range(1, CAP + 1):
                cur.append(x)
                rec(i + 1, cur)
                cur.pop()

        rec(0, [])
        mixed = {str(k): v for k, v in groups.items() if v[0] > 0 and v[1] > 0}
        if mixed and best_pair is None:
            k0 = sorted(mixed)[0]
            v = mixed[k0]
            best_pair = {"sigma": k0, "success": v[2], "failure": v[3]}
            out["separating_pairs"].append({"h": h, **best_pair})

        out["per_h"][str(h)] = {
            "families": n,
            "cap": CAP,
            "failing": fails,
            "distinct_sigma": len(groups),
            "sigma_groups_with_both_outcomes": len(mixed),
            "smallest_failing_sigma": None if min_fail is None else {
                "w": min_fail[1], "value": round(float(min_fail[0]), 6), "exact": str(min_fail[0])},
        }

    sep = out["separating_pairs"]
    out["claims"]["sigma_alone_determines_tau_le_sigma"] = all(
        d["sigma_groups_with_both_outcomes"] == 0 for d in out["per_h"].values())
    out["claims"]["separation_found"] = len(sep) > 0
    out["claims"]["failure_is_common_not_a_freak"] = all(d["failing"] > 0 for d in out["per_h"].values())

    out["notes"].append(
        "`tau * P = e_{m-2}` and `sigma * P = e_{m-1}` (`esymmComp2_mul_eq`, `esymmComp_rat_eq`), so `tau <= sigma` is "
        "EQUIVALENT to the rung comparison `e_{m-2} <= e_{m-1}`, not merely sufficient for it. The criterion "
        "`sigma^2 - 2 sigma <= sum a_i^2` is therefore a sufficient condition for the rung comparison, and any "
        "'threshold in sigma' is a threshold for that sufficient condition.")
    out["notes"].append(
        "The `sigma <= 2` bound of `VON-C-000526` is not arbitrary: `2*tau <= sigma^2` means failure requires "
        "`sigma^2/2 > sigma`, i.e. `sigma > 2`. So no family with `sigma <= 2` can fail, and the region of interest is "
        "exactly `sigma > 2`.")
    out["notes"].append(
        "Failure requires the reciprocal multiset to be BALANCED -- `tau` for fixed `sigma` is largest when the `a_i` are "
        "equal -- so `sigma` alone should not decide it. This experiment tests that expectation rather than assuming it.")
    out["notes"].append(
        f"Exhaustion at `w_i <= {CAP}`. Finding a separating pair settles that `sigma` is not the invariant; failing to "
        "find one would be evidence for, not proof of, the converse.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    for h, d in out["per_h"].items():
        print(f"  h={h}: {d['families']} families, {d['failing']} failing, "
              f"{d['distinct_sigma']} distinct sigma, {d['sigma_groups_with_both_outcomes']} mixed groups")
        if d["smallest_failing_sigma"]:
            print(f"        smallest failing sigma ~ {d['smallest_failing_sigma']['value']} "
                  f"at {d['smallest_failing_sigma']['w']}")
    for p in sep:
        print(f"  separating pair at h={p['h']}: sigma={p['sigma']} success={p['success']} failure={p['failure']}")
    print(json.dumps(out["claims"], indent=1))


if __name__ == "__main__":
    main()
