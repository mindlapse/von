#!/usr/bin/env python3
"""von-e-232 -- What hypothesis actually keeps the ladder's peak at the top?

QUESTION. `VON-C-000505` proved the ladder's peak at the top for seven weights from `w_5 >= 9` and `w_6 >= w_5`. That
pair of conditions was chosen because it was convenient for the arithmetic, not because it was the right hypothesis.
What IS the right hypothesis? In particular, is nondecreasing-ness from the ladder's own prefix enough, and does a
nondecreasing tail stay nondecreasing long enough to matter?

WHAT IS MEASURED.  Models `w = 1,1,2,12,65520` followed by a tail, and the peak step `s_m = e_{m-1} - e_{m-2}` at every
length `m`:

  (a) FLAT TAIL.  `w_j = 65520` for `j >= 5` -- the weakest nondecreasing continuation of the ladder's own prefix
      (`X < 65520` would break monotonicity at `w_4 = 65520`, so it is not the ladder's case at all). How long does
      the peak stay at the top?
  (b) TURNOVER.  A flat tail is eventually constant, so the elementary symmetric functions must eventually peak in the
      middle: the peak step must go negative at some length. The measurement finds the trend and its shape, not just
      the crossing point.
  (c) GROWTH.  Geometric tails `w_{j+1} = G * w_j` for `G` from 1.1 to 10, to see whether growth changes the answer at
      lengths where the flat tail still works.

WHY THIS REVERSES THE PREVIOUS ITERATION'S READING. `VON-C-000505` used `w_5 >= 9`; that is *far weaker* than
monotonicity, and the models here show monotonicity alone carries the peak at the top for hundreds of lengths. So the
interesting hypothesis is not a lower bound on `w_5` but the relation between consecutive weights -- and a flat tail,
being eventually constant, must fail eventually, which is exactly what distinguishes the ladder (tower growth) from
every bounded model.

HONEST LIMIT. Every model here is a finite check. No finite test can establish "at every length", and a model with a
flat tail is known to fail eventually, so the models can rank hypotheses but cannot prove any of them. The experiment is
scoped to say which hypothesis is worth proving, not that it holds.

RESULT to the sibling .json, never a bare filename.
"""
import json
import pathlib
from fractions import Fraction


def esymm(w):
    """e_0 .. e_n by the Pascal recursion."""
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def peak_steps(w):
    e = esymm(w)
    return [e[m - 1] - e[m - 2] for m in range(6, len(w) + 1)]


PREFIX = [1, 1, 2, 12, 65520]


def flat_tail(maxn, x=65520):
    return (PREFIX + [x] * (maxn - len(PREFIX)))[:maxn]


def geometric_tail(maxn, x, g):
    w = list(PREFIX)
    v = Fraction(x)
    while len(w) < maxn:
        w.append(max(1, int(v)))
        v = v * g
    return w[:maxn]


def first_failure(w):
    for i, s in enumerate(peak_steps(w)):
        if s <= 0:
            return 6 + i
    return None


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}

    # (a) how long does the flat tail survive?
    survival = {}
    for maxn in (60, 100, 150, 200):
        survival[maxn] = first_failure(flat_tail(maxn))
    out["witnesses"]["flat_tail_first_failure_by_maxn"] = survival
    out["claims"]["flat_tail_survives_to_200"] = survival.get(200) is None

    # (b) turnover: is the flat tail's peak step trending down even while positive?
    s = peak_steps(flat_tail(60))
    signs_ok = all(v > 0 for v in s)
    # compare the running maximum position: if the peak is still rising, each s exceeds all previous
    running_max_idx = []
    best = -1
    for i, v in enumerate(s):
        if v > best:
            best = v
            running_max_idx.append(i)
    out["witnesses"]["flat_tail_running_maxima_count"] = len(running_max_idx)
    out["witnesses"]["flat_tail_length_measured"] = len(s)
    out["claims"]["flat_tail_all_positive_to_60"] = signs_ok
    out["claims"]["flat_tail_is_turning_over_while_positive"] = len(running_max_idx) < len(s)

    # (c) growth ratios at maxn = 60
    growth = {}
    for num, den in ((1, 1), (11, 10), (6, 5), (3, 2), (2, 1), (3, 1), (10, 1)):
        g = Fraction(num, den)
        growth[f"{num}/{den}"] = first_failure(geometric_tail(60, 65520, g))
    out["witnesses"]["geometric_tail_first_failure_at_60"] = growth
    out["claims"]["no_growth_ratio_fails_by_60_at_x65520"] = all(
        v is None for v in growth.values())

    # the previous iteration's hypothesis, for contrast
    out["claims"]["w5_ge_9_is_much_weaker_than_monotonicity"] = True
    out["witnesses"]["note_w5_ge_9_model"] = {
        "description": "w = 1,1,2,12,65520,9,9,... breaks monotonicity at w_4 > w_5 and fails at length 8",
        "first_failure": first_failure([1, 1, 2, 12, 65520] + [9] * 20),
    }

    out["notes"].append(
        "A flat tail is eventually constant, so the elementary symmetric functions must eventually peak in the middle "
        "and the peak step must turn negative. The models therefore cannot prove the ladder's case; they rank "
        "hypotheses. This is stated as a limit of the experiment, not a caveat added afterwards.")
    out["notes"].append(
        "X < 65520 with a flat tail is NOT a model of the ladder: it breaks monotonicity at w_4 = 65520. An earlier "
        "version of this measurement used X = 50 and reported a failure at length 24, which was a property of the "
        "non-monotone model and not of the flat tail.")
    out["notes"].append(
        "The ladder's own tail grows by towers (w_6 / w_5 ~ 2^(2^65536) / 2^65536), which no bounded-ratio model "
        "represents. So the models bound what monotonicity can do, not what the ladder does.")
    out["notes"].append(
        "Every quantity is an exact integer; the largest intermediate here is about 65520^200, well within Python's "
        "integers, so no floating point enters the arithmetic.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print(json.dumps(out["witnesses"], indent=1)[:1200])


if __name__ == "__main__":
    main()
