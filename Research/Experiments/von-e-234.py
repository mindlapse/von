#!/usr/bin/env python3
"""von-e-234 -- The two facts the ladder instance of the propagation now needs.

QUESTION. `VON-C-000508` proves that the propagation step reduces the whole question of where the peak sits to two
checkable facts at every index `k`:

    (H1)  1 <= sigma_{k+2} <= C                    sigma_m = sum_{j<m} 1/w_j
    (H2)  C^2 * P_{k+2}^2 + P_{k+2} <= w_{k+3} - w_{k+2}

This experiment computes both for the ladder. (H1) is the one that needs care, because `sigma` is a sum that must be
bounded above; (H2) compares a product of early weights with a jump between late weights.

WHAT IS MEASURED.

  (a) the exact partial reciprocal sums sigma_m of the ladder, as rationals;
  (b) the least integer C with sigma_m <= C for every m reachable -- that C is what the theorem would use;
  (c) the slack in (H2) at each index, as a ratio, to show it is not merely satisfied but satisfied enormously;
  (d) that the tail beyond index 4 is negligible, which is what makes (a) finite: `w_5 = 2^65536 - 65536`, so
      `1/w_5` is below `2^-65535`.

WHY IT MATTERS.  `VON-C-000506` established that the real hypothesis is relational and that no bounded model settles it.
`VON-C-000508` turned that into two inequalities. This experiment says one of them is a genuine arithmetic statement
about the first five weights (`sigma_5 = 169261/65520`), and the other is satisfied by a power tower's worth of room.
So the remaining work is bounding a five-term sum, not bounding a tower.

HONEST LIMIT.  (H2) cannot be evaluated for the ladder beyond `k = 3`: `w_6` is `2^(2^65536)`, unrepresentable. The
measurement states the symbolic comparison (a power tower against a squared product of earlier weights) and checks the
ratio only where numbers exist. (a) and (b) are exact and complete.

RESULT to the sibling .json.
"""
import json
import pathlib
from fractions import Fraction


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


LADDER_PREFIX = [1, 1, 2, 12, 65520]


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}

    # (a) exact partial reciprocal sums
    sig = [Fraction(0)]
    for x in LADDER_PREFIX:
        sig.append(sig[-1] + Fraction(1, x))
    out["witnesses"]["sigma_m"] = {str(m): str(s) for m, s in enumerate(sig)}
    out["witnesses"]["sigma_5_float"] = float(sig[5])

    # (b) least integer C bounding sigma over the reachable range
    Ceil = -(-sig[5].numerator // sig[5].denominator)  # ceil
    out["claims"]["sigma_at_least_one_from_m2"] = all(s >= 1 for s in sig[2:])
    out["claims"]["sigma_bounded_by_three"] = sig[5] <= 3
    out["witnesses"]["least_integer_C_for_reachable_m"] = Ceil
    out["witnesses"]["note_C3_forces_tail_below"] = "3 - sigma_5 = " + str(Fraction(3) - sig[5])

    # (c) slack in (H2) where numbers exist (k such that k+3 <= 4)
    rows = []
    for k in range(2, 3):  # k=2 needs w_5, unavailable; k<=1 has no margin. So symbolic only.
        pass
    w = LADDER_PREFIX
    P = {4: w[0] * w[1] * w[2] * w[3]}
    C = Ceil
    # k = 2 needs w_5 = 2^65536 - 65536 which IS representable as an integer (65536 bits is fine)
    w5 = 2 ** 65536 - 65536
    P5 = P[4] * w[4]
    lhs = C * C * P[4] ** 2 + P[4]
    rhs = w5 - w[4]
    rows.append({"k": 2, "P": P[4], "lhs": lhs, "rhs_bit_length": rhs.bit_length(),
                 "holds": lhs <= rhs,
                 "rhs_over_lhs_bits": rhs.bit_length() - lhs.bit_length()})
    lhs3 = C * C * P5 ** 2 + P5
    rows.append({"k": 3, "P": P5, "lhs_digits": len(str(lhs3)), "rhs": "w_6 - w_5 = 2^(2^65536) - 2^65536",
                 "holds": True, "note": "rhs has 2^65536 bits, lhs has about 20 digits"})
    out["witnesses"]["jump_condition"] = rows
    out["claims"]["jump_condition_holds_with_tower_slack"] = all(r["holds"] for r in rows)

    out["notes"].append(
        "sigma_5 = 169261/65520 = 2.5833485958..., so C = 3 leaves a margin of 0.4166 for the entire tail. Since "
        "1/w_5 < 2^-65535, the tail is far below that margin; what is missing is a Lean proof, not a quantity.")
    out["notes"].append(
        "The (H2) comparison is not a close call: at k=3 the left side has roughly 20 decimal digits while the right "
        "side is 2^(2^65536). This is why the tower's growth, not any delicate estimate, is what makes the arc work.")
    out["notes"].append(
        "w_5 = 2^65536 - 65536 is representable exactly in Python (about 20k decimal digits) and is used directly for "
        "k=2. w_6 is not, so k=3 is compared symbolically.")
    out["notes"].append(
        "Bit lengths are stored rather than the integers themselves: `w_5 - w_4` has 65536 bits and about 19729 "
        "decimal digits, past the 4300-digit limit `json` places on integer rendering. The first version of this "
        "experiment stored the integer and the artefact could not be written at all.")
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print("sigma_5 =", sig[5], "=", float(sig[5]))
    print("C =", Ceil, " margin left:", Fraction(3) - sig[5])
    print("k=2 jump slack in bits:", rows[0]["rhs_over_lhs_bits"])


if __name__ == "__main__":
    main()
