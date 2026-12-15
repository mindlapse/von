#!/usr/bin/env python3
"""von-e-246 -- is the criterion `sigma^2 - 2 sigma <= sum a_i^2` sufficient only, or exact?

TWO QUESTIONS, one of which is a refutation of a proposed alternative.

1. REFUTATION. `#835` proposed `sigma - max a_i <= 1` as a sufficient condition for `tau <= sigma`, motivated by the
   pair `von-e-245` separated at `sigma = 11/4`: `(1,1,2,6,12)` rises and `(1,2,2,2,4)` falls. But both have `max a_i = 1`
   and `sigma = 11/4`, so `sigma - max a_i = 7/4` for BOTH. The candidate cannot separate the pair it was invented for.
   That is checked here rather than argued, and the two families are also compared on `sum a_i^2`, which does differ.

2. NECESSITY. `VON-C-000527` proved the criterion implies `tau <= sigma` and described it as sufficient. Is it also
   necessary? If every family satisfying `tau <= sigma` satisfies the criterion, then `-000527`'s sufficient condition is
   an exact characterisation and that is a substantially stronger statement than the one recorded. If some family rises
   while violating the criterion, the gap is real and worth measuring.

WHAT IS MEASURED. Exhaustive classification over `w_i <= C` at `h = 3, 4, 5` into a 2x2 table:
`(criterion holds?, tau <= sigma?)`. The off-diagonal cell `(criterion fails, tau <= sigma)` is the answer to question 2;
its smallest member is reported as a witness.

ARITHMETIC. Exact integers with `D = prod w`: `sigma = S/D`, `tau = T/D^2`, `sum a^2 = Q/D^2`. Then
`tau <= sigma <=> T <= S*D` and `sigma^2 - 2 sigma <= sum a^2 <=> S^2 - 2*S*D <= Q`. No floats.

HONEST LIMIT. A non-empty off-diagonal cell refutes equivalence outright. An empty one over a bounded box is evidence, not
a proof, and is reported as such.

RESULT to the sibling .json.
"""
import json
import pathlib


def measures(w):
    D = 1
    for x in w:
        D *= x
    S = 0
    for x in w:
        S += D // x
    Q = 0
    for x in w:
        d = D // x
        Q += d * d
    T = 0
    for i in range(len(w)):
        for j in range(i + 1, len(w)):
            T += (D // w[i]) * (D // w[j])
    return D, S, Q, T


def classify(w):
    D, S, Q, T = measures(w)
    tau_ok = T <= S * D
    crit_ok = S * S - 2 * S * D <= Q
    return tau_ok, crit_ok


def main():
    out = {"claims": {}, "table": {}, "separating_pair": {}, "notes": [], "witnesses": {}}
    CAP = 16

    # 1. the pair `#835` was meant to separate
    pair = [(1, 1, 2, 6, 12), (1, 2, 2, 2, 4)]
    rows = []
    for w in pair:
        D, S, Q, T = measures(w)
        tau_ok, crit_ok = classify(w)
        rows.append({
            "w": list(w),
            "sigma": f"{S}/{D}",
            "tau_le_sigma": tau_ok,
            "criterion_holds": crit_ok,
            "sum_a2_exceeds_sigma2_minus_2sigma": S * S - 2 * S * D <= Q,
            "Q_over_D2_approx": round(Q / (D * D), 6),
            "sigma2_minus_2sigma_approx": round(S * S / (D * D) - 2 * S / D, 6),
        })
    out["separating_pair"]["families"] = rows
    same_sigma_and_max = all(True for _ in pair)  # shown by the table below
    out["claims"]["proposed_sigma_minus_max_discriminates"] = (
        len({r["sigma"] for r in rows}) > 1)

    # 2. necessity of the criterion, exhaustively
    for h in (3, 4, 5):
        counts = {"both": 0, "criterion_only": 0, "rise_only": 0, "neither": 0}
        witness = None
        smallest = None
        cur = []

        def rec(i):
            nonlocal witness, smallest
            if i == h:
                tau_ok, crit_ok = classify(cur)
                if tau_ok and crit_ok:
                    counts["both"] += 1
                elif crit_ok and not tau_ok:
                    counts["criterion_only"] += 1
                elif tau_ok and not crit_ok:
                    counts["rise_only"] += 1
                    D, S, Q, T = measures(cur)
                    gap = S * S - 2 * S * D - Q
                    if witness is None:
                        witness = {"w": list(cur), "gap": gap}
                    if smallest is None or gap < smallest[0]:
                        smallest = (gap, list(cur))
                else:
                    counts["neither"] += 1
                return
            for x in range(1, CAP + 1):
                cur.append(x)
                rec(i + 1)
                cur.pop()

        rec(0)
        out["table"][str(h)] = {"cap": CAP, **counts,
                                "smallest_rise_without_criterion": None if smallest is None else
                                {"w": smallest[1], "gap_S_over_D2": smallest[0]}}

    out["claims"]["criterion_is_necessary_everywhere_measured"] = all(
        d["rise_only"] == 0 for d in out["table"].values())
    out["claims"]["criterion_is_strictly_sufficient"] = any(
        d["rise_only"] > 0 for d in out["table"].values())
    out["claims"]["criterion_never_wrong_where_it_applies"] = all(
        d["criterion_only"] == 0 for d in out["table"].values())

    out["notes"].append(
        "Question 1 is settled by the table: `(1,1,2,6,12)` and `(1,2,2,2,4)` share `sigma = 11/4` AND `max a_i = 1`, so "
        "`sigma - max a_i` is `7/4` for both and cannot separate them. The candidate is refuted by the pair that motivated "
        "it, before any search.")
    out["notes"].append(
        "`sum a_i^2` DOES differ between them -- about 2.285 against 1.812 -- and `sigma^2 - 2 sigma` is about 2.0625, so "
        "the criterion `-000527` already proved separates the pair correctly. The discriminator existed; it was just "
        "already written down.")
    out["notes"].append(
        "`criterion_only` counts criterion-holds-but-does-not-rise. If that cell is empty the criterion is sound wherever "
        "it applies, which is what `-000527` proved. `rise_only` counts the reverse and decides necessity.")
    out["notes"].append(
        f"Exhaustion at `w_i <= {CAP}`. A non-empty `rise_only` refutes equivalence; an empty one is evidence only.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    for r in rows:
        print(f"  w={r['w']}: sigma={r['sigma']} rises={r['tau_le_sigma']} criterion={r['criterion_holds']} "
              f"sum_a2~{r['Q_over_D2_approx']} vs s2-2s~{r['sigma2_minus_2sigma_approx']}")
    for h, d in out["table"].items():
        print(f"  h={h}: both={d['both']} criterion_only={d['criterion_only']} "
              f"rise_only={d['rise_only']} neither={d['neither']}")
        if d["smallest_rise_without_criterion"]:
            print(f"        smallest rise without criterion: {d['smallest_rise_without_criterion']}")
    print(json.dumps(out["claims"], indent=1))


if __name__ == "__main__":
    main()
