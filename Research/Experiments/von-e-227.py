#!/usr/bin/env python3
"""von-e-227 -- Where is the peak of the elementary symmetric ladder?

QUESTION. `VON-C-000494` built `esymmSub`, so the lower half of the peak is now stateable: for
which weight sequences `w` is `e_0 <= e_1 <= ... <= e_{n-1}`, i.e. is the peak of `r |-> e_r(w)`
at the top index `n-1` rather than in the middle?  The ladder weights are `w 0 = 1` and
super-increasing (`w j >= sum_{i<j} w i`); the conjecture under test was that these two
conditions put the peak at the top.

WHAT IS TESTED, AND WHY EACH FAMILY IS SEPARATE.
  (a) BARE HYPOTHESIS.  `w 0 = 1` and super-increasing, over a box.  Reports the failure count
      and the smallest failing sequence.  This is the decisive test: if it fails, the
      conjecture is mis-specified and the hypothesis must be quantitative.
  (b) IS SUPER-INCREASING NECESSARY?  `w 0 = 1`, nondecreasing, NOT super-increasing.  If the
      peak is at the top for most of these too, then super-increasing is not the mechanism.
  (c) IS `w 0 = 1` NECESSARY?  Super-increasing with `w 0 >= 2`; `(2,3)` has `e = 1,5,6` with
      the peak at `r = n`, above `n-1`.
  (d) THE QUANTITATIVE FAMILY.  If (a) fails, the natural repair is a *gap*: `w j >= (1+t) *
      sum_{i<j} w i`.  For each n and each t, test whether the peak is at the top, and report
      the smallest `t` that works.  This is the hypothesis the theorem should carry.
  (e) THE ACTUAL LADDER.  The ladder weights `1,1,2,12,65520` and their ratio to
      `sum_{i<j} w i`; compares the ladder's gap with the threshold from (d).
  (f) MONOTONICITY IN `w`.  `e_r` is nondecreasing in each coordinate, so a theorem proved for
      one sequence transfers upward to all larger ones.  Checked directly, because the whole
      reduction strategy depends on it.

METHOD. Exact integers.  Every `e` is computed twice -- by the Pascal recursion and by explicit
enumeration of r-subsets -- and the two must agree, so a misindexed table cannot pass (the
failure recorded in `VON-C-000488` was a one-sided computation).

RESULT to the sibling .json, never a bare filename.
"""
import itertools
import json
import math
import pathlib

MAXN = 5          # sequence length for the exhaustive families
MAXW = 40         # coordinate bound
LIMIT = 40000     # cap on sequences examined per family
GAPMAXN = 8       # sequence length for the gap-threshold family


def esymm_pascal(w):
    """e_r for r = 0..n, by the Pascal recursion (the form the Lean proofs use)."""
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def esymm_subsets(w):
    """e_r for r = 0..n, by explicit enumeration of r-subsets (the independent computation)."""
    return [sum(math.prod(w[i] for i in c) for c in itertools.combinations(range(len(w)), r))
            for r in range(len(w) + 1)]


def check(w):
    """Both computations, asserted equal; returns the coefficient list."""
    a, b = esymm_pascal(list(w)), esymm_subsets(list(w))
    assert a == b, (w, a, b)
    return a


def peak_index(e):
    m = max(e)
    return min(i for i, v in enumerate(e) if v == m)


def peak_at_top(e):
    """The conjecture is `max(e) is attained at n-1`, NOT `the first maximum is at n-1`.
    A tie between `e_{n-2}` and `e_{n-1}` satisfies the conjecture, and reporting the tie as a
    failure was a defect of the first version of this script.
    Note the index: `e` has length n+1, so the top rung of the peak is `e[n-1] = e[-2]`.  The
    first repair of this function used `e[-1]`, which is the rung ABOVE the peak, so every
    sequence was reported as failing."""
    return e[len(e) - 2] == max(e)


def super_increasing(w):
    s = 0
    for x in w:
        if x < s:
            return False
        s += x
    return True


def sequences(n, maxw, w0=None):
    """Nondecreasing sequences of length n with coordinates <= maxw, and w 0 = w0 if given."""
    lo0 = w0 if w0 is not None else 1

    def rec(prefix):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        lo = prefix[-1] if prefix else lo0
        hi = lo0 if (not prefix and w0 is not None) else maxw
        for x in range(lo, hi + 1):
            yield from rec(prefix + [x])
    yield from rec([])


def gap_sequence(n, t):
    """w 0 = w 1 = 1, then w j = ceil((1+t) * sum_{i<j} w i) -- the gap family."""
    w = [1, 1]
    for _ in range(2, n):
        w.append(max(w[-1], math.ceil((1 + t) * sum(w))))
    return w[:n]


def main():
    out = {"max_n": MAXN, "max_w": MAXW, "claims": {}, "witnesses": {}, "notes": []}

    # -- (a) bare hypothesis: w 0 = 1 and super-increasing
    tested = fails = 0
    failures = []
    smallest_failure = None
    best_ratio, ratio_at = None, None
    for n in range(2, MAXN + 1):
        for w in sequences(n, MAXW, w0=1):
            if not super_increasing(w) or tested >= LIMIT:
                continue
            tested += 1
            e = check(w)
            if not peak_at_top(e):
                fails += 1
                if smallest_failure is None:
                    smallest_failure = {"w": list(w), "e": e, "peak": peak_index(e), "n": n}
                if len(failures) < 12:
                    failures.append({"w": list(w), "e": e, "peak": peak_index(e), "n": n})
            if e[n - 2] > 0:
                r = e[n - 1] / e[n - 2]
                if best_ratio is None or r < best_ratio:
                    best_ratio, ratio_at = r, list(w)
    out["claims"]["bare_super_increasing_puts_peak_at_top"] = fails == 0
    out["witnesses"]["a_tested"] = tested
    out["witnesses"]["a_failures"] = fails
    out["witnesses"]["a_smallest_failure"] = smallest_failure
    out["witnesses"]["a_failures_all"] = failures
    out["witnesses"]["a_min_last_step_ratio"] = round(best_ratio, 6) if best_ratio else None
    out["witnesses"]["a_min_ratio_at"] = ratio_at

    # -- (b) super-increasing necessary?  w 0 = 1, NOT super-increasing
    n_tested = n_top = 0
    cx = None
    for n in range(3, MAXN + 1):
        for w in sequences(n, 12, w0=1):
            if super_increasing(w) or n_tested >= LIMIT:
                continue
            n_tested += 1
            e = check(w)
            if peak_at_top(e):
                n_top += 1
            elif cx is None:
                cx = {"w": list(w), "e": e, "peak": peak_index(e)}
    out["claims"]["super_increasing_is_necessary"] = n_top < n_tested
    out["witnesses"]["b_tested"] = n_tested
    out["witnesses"]["b_peak_at_top"] = n_top
    out["witnesses"]["b_counterexample"] = cx

    # -- (c) w 0 = 1 necessary?  (2,3) is super-increasing with w 0 = 2
    e23 = check([2, 3])
    out["claims"]["w0_one_is_necessary"] = peak_index(e23) == 1
    out["witnesses"]["c_w_2_3"] = e23
    out["witnesses"]["c_w_2_3_peak"] = peak_index(e23)

    # -- (d) the quantitative gap family
    thresholds = {}
    for n in range(3, GAPMAXN + 1):
        found = None
        for k in range(0, 61):          # t = k/20, i.e. gap 1.00 .. 4.00
            t = k / 20
            w = gap_sequence(n, t)
            if peak_at_top(check(w)):
                found = t
                break
        thresholds[n] = found
    out["claims"]["a_gap_threshold_exists_for_every_n"] = all(v is not None for v in thresholds.values())
    out["witnesses"]["d_min_gap_t_by_n"] = thresholds

    # -- (e) the actual ladder weights, and their gap
    ladder = [1, 1, 2, 12, 65520]
    gaps = []
    for j, x in enumerate(ladder):
        s = sum(ladder[:j])
        gaps.append(None if s == 0 else round(x / s, 6))
    e_lad = check(ladder)
    out["witnesses"]["e_ladder_weights"] = ladder
    out["witnesses"]["e_ladder_gap_ratio"] = gaps
    out["witnesses"]["e_ladder_coefficients"] = e_lad
    out["witnesses"]["e_ladder_peak"] = peak_index(e_lad)
    out["claims"]["ladder_peak_at_top"] = peak_at_top(e_lad)
    out["witnesses"]["e_ladder_ties_at_top"] = e_lad[-1] == e_lad[-2]

    # -- (f) monotonicity in each weight
    mono_ok, mono_bad = True, None
    for n in range(2, MAXN + 1):
        for w in sequences(n, 10, w0=1):
            base = check(w)
            for i in range(n):
                up = list(w)
                up[i] += 1
                e = check(up)
                if any(e[r] < base[r] for r in range(n + 1)):
                    mono_ok, mono_bad = False, {"w": list(w), "raised": up}
                    break
            if not mono_ok:
                break
        if not mono_ok:
            break
    out["claims"]["esymm_monotone_in_each_weight"] = mono_ok
    out["witnesses"]["monotonicity_violation"] = mono_bad

    out["notes"].append(
        "Every e is computed twice (Pascal recursion and explicit r-subset enumeration) and the "
        "two must agree on every sequence; a one-sided computation cannot detect a misindexed "
        "table (VON-C-000488).")
    out["notes"].append(
        "The geometric sequence 1,1,2,4,8,... is the equality case of super-increasing "
        "(w j = sum_{i<j} w i for j>=2), so it is the least super-increasing sequence at each "
        "length; family (a) failing there is the strongest possible negative result for the bare "
        "hypothesis, since e_r is monotone in w (family f).")
    out["notes"].append(
        "Family (d) is the repair: a gap factor 1+t. Its threshold is measured only for "
        "n <= GAPMAXN and t on a grid of 1/20, so the reported t is an upper bound on the true "
        "threshold, not an exact value.")
    out["notes"].append(
        "An earlier version of this script ignored its own w 0 restriction (the generator let "
        "w 0 float), so its claim (a) reported a failure count for a different family. The "
        "restriction is enforced here and the count in (a) is for w 0 = 1 only.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({k: out[k] for k in ("claims",)}, indent=1))
    print(json.dumps(out["witnesses"], indent=1)[:1800])


if __name__ == "__main__":
    main()
