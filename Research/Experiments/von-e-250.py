"""von-e-250 — the defect of Newton at `k = n−1`: three forms, and a closed form for its relative size.

QUESTION. `VON-C-000545` proves the defect identity

    (n−1)·e_{n−1}²  −  2n·e_{n−2}·e_n  =  Σ_{i<j} (A_i − A_j)² ,     A_i = P / w_i ,  P = e_n .

Since `A_i = P/w_i` this should also equal `P²·Σ_{i<j}(v_i − v_j)²` with `v_i = 1/w_i`; and the classical identity
`Σ_{i<j}(v_i − v_j)² = n·Σv² − (Σv)²` should then give a **closed form for the relative defect**:

    defect / ((n−1)·e_{n−1}²)  =  [ n·Σv² − (Σv)² ] / [ (n−1)·(Σv)² ] ,      v_i = 1/w_i .

Three questions:

  Q1  do the cofactor form and the reciprocal form agree with Newton's defect, exactly, everywhere tested?
  Q2  does the closed form agree with the measured relative defect, exactly, everywhere tested?
  Q3  for the ladder's own weights — reciprocals collapsing fast — where does the relative defect tend?

METHOD. Exact integer and rational arithmetic throughout (`fractions.Fraction`); no floats in any decision, because a float
check cannot distinguish `1356` from `1356.0000001` and these identities are exact. Families: every tuple of positive
integers in `1..6` of length `3..5`. Ladder lengths `3..6`, with `w_5 = 2^65536 − 65536`.

**Artefact discipline.** At `h = 6` the defect has 39,470 digits, so the exact value is *not* written to the JSON — only the
ratio's float and a digit count. Ratios are the comparable quantity anyway: the raw defect grows like `P²` and says nothing
across lengths. The exact comparison still happens in-process and its boolean verdict is recorded.

Determinism: pure enumeration, no randomness, no seeds. Runtime: under a second.
"""
import itertools
import json
import math
import pathlib
import sys
from fractions import Fraction

# python refuses int->str above 4300 digits by default; we never print these numbers, we only count their digits
sys.set_int_max_str_digits(200000)

MAXW = 6
HS = (3, 4, 5)
LADDER = {
    3: (1, 1, 2),
    4: (1, 1, 2, 12),
    5: (1, 1, 2, 12, 65520),
    6: (1, 1, 2, 12, 65520, 2**65536 - 65536),   # 19,729-digit weight; ratios only
}
EXACT_DIGIT_LIMIT = 1000   # above this, never serialise the integer itself


def esymm(ws, r):
    if r < 0 or r > len(ws):
        return 0
    return sum(math.prod(c) for c in itertools.combinations(ws, r))


def forms(ws):
    """(Newton defect, cofactor squares, reciprocal squares, relative defect, closed form)."""
    n = len(ws)
    en1, en2, en = esymm(ws, n - 1), esymm(ws, n - 2), esymm(ws, n)
    lhs = (n - 1) * en1**2 - 2 * n * en2 * en
    scale = (n - 1) * en1**2
    v = [Fraction(1, w) for w in ws]
    S, sq = sum(v), sum(x * x for x in v)
    cof = rec = None
    if len(str(en1)) < EXACT_DIGIT_LIMIT:
        P = math.prod(ws)
        A = [P // w for w in ws]
        cof = sum((A[i] - A[j]) ** 2 for i in range(n) for j in range(i + 1, n))
        rec = P**2 * sum((v[i] - v[j]) ** 2 for i in range(n) for j in range(i + 1, n))
    rel = Fraction(lhs, scale)
    closed = (n * sq - S * S) / ((n - 1) * S * S)
    return lhs, cof, rec, rel, closed


def main():
    out = {"max_weight": MAXW, "lengths": list(HS)}

    fams = cof_bad = rec_bad = closed_bad = 0
    for h in HS:
        for ws in itertools.product(range(1, MAXW + 1), repeat=h):
            fams += 1
            lhs, cof, rec, rel, closed = forms(ws)
            cof_bad += (cof != lhs)
            rec_bad += (rec != lhs)
            closed_bad += (rel != closed)

    ladder = []
    for h, ws in LADDER.items():
        lhs, cof, rec, rel, closed = forms(ws)
        entry = {
            "h": h,
            "defect_digits": len(str(lhs)),
            "relative_defect_float": float(rel),
            "closed_form_float": float(closed),
            "closed_form_matches": rel == closed,
        }
        if len(str(lhs)) <= EXACT_DIGIT_LIMIT:
            entry["weights"] = list(ws)
            entry["defect"] = lhs
            entry["cofactor_form_matches"] = cof == lhs
            entry["reciprocal_form_matches"] = rec == lhs
            entry["reciprocal_sum"] = str(sum(Fraction(1, w) for w in ws))
        else:
            entry["weights_head"] = list(ws[:5]) + ["2^65536-65536"]
        ladder.append(entry)

    # with later reciprocals negligible, the ratio tends to Σv²/(Σv)²
    v = [Fraction(1, w) for w in LADDER[5]]
    S, sq = sum(v), sum(x * x for x in v)

    out.update({
        "families_checked": fams,
        "cofactor_form_disagreements": cof_bad,
        "reciprocal_form_disagreements": rec_bad,
        "closed_form_disagreements": closed_bad,
        "ladder": ladder,
        "ladder_reciprocal_sum": str(S),
        "predicted_limit_float": float(sq / (S * S)),
        "verdict": ("all forms agree everywhere tested" if cof_bad == rec_bad == closed_bad == 0
                    else "FORMS DISAGREE"),
    })

    print("von-e-250: Newton defect at k=n-1 — three forms, and a closed form for its relative size")
    print(f"  families checked (weights 1..{MAXW}, h in {HS}) : {fams}")
    print(f"  Newton vs cofactor squares disagree             : {cof_bad}")
    print(f"  Newton vs reciprocal squares disagree           : {rec_bad}")
    print(f"  relative defect vs closed form disagree         : {closed_bad}")
    print("  ladder: relative defect  =  [n*Sv^2 - (Sv)^2] / ((n-1)*(Sv)^2)")
    for L in ladder:
        print(f"    h={L['h']}: measured {L['relative_defect_float']:.6f}   closed form "
              f"{L['closed_form_float']:.6f}   match={L['closed_form_matches']}   "
              f"defect has {L['defect_digits']} digits")
    print(f"  ladder reciprocal sum  sum v                    : {S} = {float(S):.6f}")
    print(f"  predicted limit  sum v^2 / (sum v)^2            : {float(sq / (S * S)):.6f}")
    print(f"  VERDICT: {out['verdict']}")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
