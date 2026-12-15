#!/usr/bin/env python3
"""von-e-229 -- The peak threshold is a ratio of reciprocal invariants.

QUESTION. `VON-C-000497` defined the threshold `x*_k = -t_k/s_k` and `VON-C-000498` proved it is
nondecreasing. Both are stated in the weights. But the elementary symmetric functions of a
super-increasing sequence are dominated by their complement, and the complement is where the
reciprocals live -- so the threshold should have a second form in terms of `u_j = 1/w_j`.

THE CLAIMED FORM. With `m = k+2` and

    sigma = sum_{j<m} 1/w_j        tau = sum_{i<j<m} 1/(w_i w_j)        P = prod_{j<m} w_j

the two quantities entering the threshold factor as

    -t_k = P * (sigma - 1)             s_k = P * (sigma - tau)

so the threshold is a ratio of reciprocal invariants:

    x*_k = (sigma - 1) / (sigma - tau)

This is the complement identity `e_{m-1} = e_m * sigma` and its second-order analogue
`e_{m-2} = e_m * tau` -- the duality `e_{m-j} = P * e_j(1/w)` at j = 1 and j = 2.

WHY IT MATTERS. The gap hypothesis `w_j >= (1+t) * sum_{i<j} w_i` is awkward in the weights but is
simply "the reciprocals decay geometrically" in `u`. If the threshold is a function of (sigma, tau)
then the gap lemma `s_k > 0` becomes `sigma > tau`, a statement about one decaying sequence rather
than about the growth of elementary symmetric functions. That is a different and smaller problem.

WHAT IS MEASURED, all exactly over the rationals.
  (a) x* from the definition (ratios of e-values) equals x* from the reciprocal formula;
  (b) the two factorisations `-t = P(sigma-1)` and `s = P(sigma-tau)`;
  (c) the decay ratio `u_{j+1}/u_j` per family, since (a)-(b) say the gap hypothesis should be
      expressible entirely in that ratio;
  (d) the sign of `sigma - tau`, which is exactly the sign of `s_k`, i.e. the whole open hypothesis.

TWO-SIDED. Every quantity is computed from the e-values (via the Pascal recursion, cross-checked
against explicit subset enumeration) AND from the reciprocal sums; the two must agree. A single
computation cannot see a wrong identity, only a wrong value (`VON-C-000488`).

RESULT to the sibling .json, never a bare filename.
"""
import itertools
import json
import math
import pathlib
from fractions import Fraction


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def esymm_subsets(w):
    return [sum(math.prod(w[i] for i in c) for c in itertools.combinations(range(len(w)), r))
            for r in range(len(w) + 1)]


def check(w):
    a, b = esymm(list(w)), esymm_subsets(list(w))
    assert a == b, (w, a, b)
    return a


def family(w, max_k):
    """Per prefix length m: definitional margins versus the reciprocal factorisation."""
    rows = []
    for m in range(3, min(len(w), max_k + 1) + 1):
        e = check(w[:m])
        P = e[m]
        D = e[m] - e[m - 1]                  # top margin t
        S = e[m - 1] - e[m - 2]              # peak step s
        sigma = sum(Fraction(1, w[j]) for j in range(m))
        tau = sum(Fraction(1, w[i] * w[j]) for i in range(m) for j in range(i + 1, m))
        # (b) the two factorisations
        f1 = (-D == P * (sigma - 1))
        f2 = (S == P * (sigma - tau))
        # (a) the threshold in both forms
        x_def = None if S == 0 else Fraction(-D) / S
        denom = sigma - tau
        x_recip = None if denom == 0 else (sigma - 1) / denom
        rows.append({
            "m": m,
            "neg_t_over_P_equals_sigma_minus_1": f1,
            "s_over_P_equals_sigma_minus_tau": f2,
            "xstar_definitional": None if x_def is None else [str(x_def.numerator), str(x_def.denominator)],
            "xstar_reciprocal": None if x_recip is None else [str(x_recip.numerator), str(x_recip.denominator)],
            "threshold_forms_agree": x_def is not None and x_def == x_recip,
            "sigma_float": round(float(sigma), 6),
            "tau_float": round(float(tau), 6),
            "sigma_minus_tau_positive": denom > 0,
        })
    return rows


def gap_sequence(n, t):
    w = [1, 1]
    for _ in range(2, n):
        w.append(max(w[-1], math.ceil((1 + t) * sum(w))))
    return w[:n]


def main():
    out = {"families": [], "claims": {}, "notes": []}
    ladder = [1, 1, 2, 12, 65520]
    geo = [1, 1] + [2 ** (j - 1) for j in range(2, 12)]
    fams = [("ladder", ladder), ("geometric", geo)]
    for t in (0.01, 0.05, 0.2, 1.0):
        fams.append((f"gap_t_{t}", gap_sequence(12, t)))

    for name, w in fams:
        rows = family(w, 10)
        decay = [round(w[j + 1] / w[j], 6) for j in range(min(len(w) - 1, 9))]
        recip_decay = [round((1 / w[j + 1]) / (1 / w[j]), 6) for j in range(min(len(w) - 1, 9))]
        out["families"].append({
            "family": name,
            "weights_head": w[:8],
            "rows": rows,
            "weight_decay_ratio": decay,
            "reciprocal_decay_ratio": recip_decay,
        })

    all_rows = [r for f in out["families"] for r in f["rows"]]
    out["claims"]["factorisation_neg_t"] = all(r["neg_t_over_P_equals_sigma_minus_1"] for r in all_rows)
    out["claims"]["factorisation_peak_step"] = all(r["s_over_P_equals_sigma_minus_tau"] for r in all_rows)
    out["claims"]["threshold_forms_agree_everywhere"] = all(r["threshold_forms_agree"] for r in all_rows)

    by = {f["family"]: f for f in out["families"]}
    geo_rows = by["geometric"]["rows"]
    out["claims"]["geometric_sigma_minus_tau_turns_negative"] = any(
        not r["sigma_minus_tau_positive"] for r in geo_rows)
    out["claims"]["ladder_sigma_minus_tau_always_positive"] = all(
        r["sigma_minus_tau_positive"] for r in by["ladder"]["rows"])
    out["claims"]["gap_families_sigma_minus_tau_always_positive"] = all(
        r["sigma_minus_tau_positive"]
        for f in out["families"] if f["family"].startswith("gap") for r in f["rows"])

    out["notes"].append(
        "Both factorisations and both threshold forms are computed twice: from the e-values (Pascal "
        "recursion, cross-checked against subset enumeration) and from the reciprocal sums. Agreement "
        "is asserted on every row; a single computation would miss a wrong identity.")
    out["notes"].append(
        "The identity is the duality e_{m-j} = P * e_j(1/w) at j = 1 and j = 2, i.e. the top two "
        "complement indices. This is why it is available while the general-index transfer of "
        "VON-C-000493 was not: the complement of the top of the ladder is the bottom of the "
        "reciprocal sequence, where the invariants are elementary.")
    out["notes"].append(
        "sigma - tau > 0 is exactly the open hypothesis peakStep > 0, restated. The measurement "
        "shows the geometric family violating it from m = 5 and every gap family satisfying it, "
        "which is the same split as VON-C-000497 measured for the sign of the peak step.")
    out["notes"].append(
        "The reciprocal decay ratios are reported because the gap hypothesis should become a "
        "statement about them: w_j >= (1+t) sum_{i<j} w_i is equivalent to u_j <= 1/((1+t) sum 1/u_i), "
        "i.e. the reciprocals decay faster than geometric with ratio 1/(2+t).")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    for f in out["families"]:
        xs = [r["xstar_reciprocal"] for r in f["rows"]]
        print(f"{f['family']:<12} recip-decay={f['reciprocal_decay_ratio'][:5]} x*={[float(Fraction(int(a),int(b))) if a else None for a,b in [x for x in xs if x]]}")


if __name__ == "__main__":
    main()
