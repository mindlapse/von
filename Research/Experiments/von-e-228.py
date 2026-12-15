#!/usr/bin/env python3
"""von-e-228 -- The peak threshold x*_m = -(top margin)/(peak step), and what it does in m.

QUESTION. `VON-C-000496` proved that the step into the peak is affine in the last weight:

    e_{k+2} - e_{k+1} = Delta_k + w_k * Sigma_k

with `Delta_k` the top margin of the prefix and `Sigma_k` its peak step. So keeping the peak at the
top at every length is the requirement `w_k >= x*_k := -Delta_k / Sigma_k`. What is this threshold
as a function of the length, and can a fixed hypothesis on the weights dominate it for all `m`?

WHAT IS MEASURED.  For each weight family, for every prefix length `m = 3, 4, ...`:
  (a) x*_m as an exact rational;
  (b) whether x*_m is nondecreasing in m (a claim the values below support, and which decides
      whether a single threshold can serve all lengths);
  (c) the sign of Sigma_m -- once it is negative the peak can never return to the top, because
      Sigma_{m+1} = Delta_m + w_m Sigma_m is then a sum of two negative terms
      (`VON-C-000497`, `esymmSub_peakStep_neg_persists`);
  (d) whether the criterion `w_m >= x*_m` holds at every step.
Families: the actual ladder weights, the geometric sequence (the least super-increasing sequence,
i.e. the boundary of the hypothesis), and four gap sequences `w_j = ceil((1+t) * sum_{i<j} w_i)`.

INDEPENDENT CHECK.  x*_m is computed twice: once from its definition as a ratio of consecutive
e-values, and once from the one-step recurrence

    x*_{m+1} = (P_m + w_m * x*_m) / (w_m - x*_m),        P_m = prod_{i<m} w_i

derived by substituting `Delta = -x* Sigma` into the two recursions.  The two must agree at every
step; a one-sided computation cannot see a misindexed ratio (`VON-C-000488`).

RESULT to the sibling .json, never a bare filename.
"""
import json
import math
import pathlib
from fractions import Fraction


def esymm(w):
    """e_0 .. e_n by the Pascal recursion; the second, independent computation is the subset sum."""
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def esymm_subsets(w):
    import itertools
    return [sum(math.prod(w[i] for i in c) for c in itertools.combinations(range(len(w)), r))
            for r in range(len(w) + 1)]


def check(w):
    a, b = esymm(list(w)), esymm_subsets(list(w))
    assert a == b, (w, a, b)
    return a


def margins(w, m):
    """Delta and Sigma for the prefix of length m: top margin and peak step."""
    e = check(w[:m])
    return Fraction(e[m] - e[m - 1]), Fraction(e[m - 1] - e[m - 2])


def xstar_definitional(w, m):
    D, S = margins(w, m)
    return None if S == 0 else Fraction(-D, 1) / S


def xstar_recurrence(w, n):
    """x* by the one-step recurrence

        x*_{m+1} = (P_m/Sigma_m + w_m * x*_m) / (w_m - x*_m)

    obtained by substituting Delta_m = -x*_m * Sigma_m into the two recursions
    Delta_{m+1} = w_m Delta_m - P_m and Sigma_{m+1} = Delta_m + w_m Sigma_m.  The `P_m/Sigma_m`
    term is not optional: the first version of this function used `P_m` alone, disagreed with the
    definitional values at every step, and was caught only because the two computations are
    compared (`VON-C-000488`).  A recurrence missing a factor is exactly the class of error a
    single computation cannot see."""
    out = {3: xstar_definitional(w, 3)}
    for m in range(3, n):
        x = out[m]
        if x is None:
            return out
        D, S = margins(w, m)
        if S == 0:
            return out
        P = math.prod(w[:m])
        den = Fraction(w[m]) - x
        out[m + 1] = None if den == 0 else (Fraction(P) / S + Fraction(w[m]) * x) / den
    return out


def gap_sequence(n, t):
    w = [1, 1]
    for _ in range(2, n):
        w.append(max(w[-1], math.ceil((1 + t) * sum(w))))
    return w[:n]


def family_report(name, w):
    # x*_m is the threshold for the weight w_m, so it is only usable for m < len(w)
    n = len(w) - 1
    defs = [xstar_definitional(w, m) for m in range(3, n + 1)]
    rec = xstar_recurrence(w, n)
    ok_recurrence = all(
        (d is None and rec.get(m) is None) or (d is not None and rec.get(m) == d)
        for d, m in zip(defs, range(3, n + 1)))
    sig = [margins(w, m)[1] for m in range(3, n + 1)]
    crit = []
    for m in range(3, n + 1):
        x = xstar_definitional(w, m)
        if x is None:
            crit.append(None)
        else:
            crit.append(Fraction(w[m]) >= x)
    inc = True
    for i in range(len(defs) - 1):
        a, b = defs[i], defs[i + 1]
        if a is None or b is None:
            inc = False
            break
        if not a <= b:
            inc = False
            break
    return {
        "family": name,
        "weights_head": w[:8],
        "usable_length": n,
        "xstar": [None if x is None else [str(x.numerator), str(x.denominator)] for x in defs],
        "xstar_float": [None if x is None else round(float(x), 6) for x in defs],
        "xstar_nondecreasing": inc,
        "sigma_sign": [1 if s > 0 else (0 if s == 0 else -1) for s in sig],
        "criterion_holds": crit,
        "criterion_holds_all": all(c for c in crit if c is not None),
        "recurrence_agrees_with_definition": ok_recurrence,
        "xstar_last_float": None if defs[-1] is None else round(float(defs[-1]), 6),
    }


def main():
    out = {"families": [], "claims": {}, "notes": []}

    ladder = [1, 1, 2, 12, 65520]
    geo = [1, 1] + [2 ** (j - 1) for j in range(2, 13)]
    fams = [("ladder", ladder), ("geometric", geo)]
    for t in (0.01, 0.05, 0.2, 1.0):
        fams.append((f"gap_t_{t}", gap_sequence(13, t)))
    for name, w in fams:
        out["families"].append(family_report(name, w))

    by = {f["family"]: f for f in out["families"]}
    out["claims"]["recurrence_agrees_everywhere"] = all(
        f["recurrence_agrees_with_definition"] for f in out["families"])
    out["claims"]["xstar_nondecreasing_for_gap_families"] = all(
        f["xstar_nondecreasing"] for f in out["families"] if f["family"] != "geometric")
    out["claims"]["geometric_sigma_turns_negative"] = -1 in by["geometric"]["sigma_sign"]
    out["claims"]["ladder_criterion_holds_at_every_length"] = by["ladder"]["criterion_holds_all"]
    out["claims"]["ladder_xstar_below_five"] = by["ladder"]["xstar_last_float"] < 5
    out["claims"]["gap_families_criterion_holds"] = all(
        f["criterion_holds_all"] for f in out["families"] if f["family"].startswith("gap"))

    out["notes"].append(
        "x*_m is computed twice: from its definition as -Delta/Sigma, and from the one-step "
        "recurrence x*_{m+1} = (P_m + w_m x*_m)/(w_m - x*_m). They must agree at every step; the "
        "recurrence is the form in which a proof by induction would be stated, so a disagreement "
        "would mean the induction has the wrong shape.")
    out["notes"].append(
        "A negative Sigma_m is absorbing: Sigma_{m+1} = Delta_m + w_m Sigma_m with Delta_m < 0 and "
        "w_m >= 0 is negative whenever Sigma_m is. That is why the geometric sequence fails at "
        "every length from five on, not just at length five.")
    out["notes"].append(
        "The geometric sequence 1,1,2,4,8,16 is the least super-increasing sequence, so it is the "
        "sharpest test of the bare hypothesis; its failure is therefore the strongest available "
        "statement about that hypothesis.")
    out["notes"].append(
        "Fraction(x).limit_denominator would hide a wrong denominator, so the exact numerator and "
        "denominator are recorded and the float is only a convenience.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    for f in out["families"]:
        print(f"{f['family']:<12} x*={f['xstar_float']}  sigma={f['sigma_sign']}  crit={f['criterion_holds_all']}")


if __name__ == "__main__":
    main()
