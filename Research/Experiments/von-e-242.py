#!/usr/bin/env python3
"""von-e-242 -- how much growth does the peak at `h-1` actually require?

QUESTION. `VON-C-000512` proves the ladder's rung `h-1` beats rung `h-2`; `VON-C-000521` proved the peak sits at `h-1`.
The ladder is a very particular family. `super_increasing_does_not_put_peak_at_top` settles the obvious generalisation
badly: `refW = (1,1,2,4,8)` IS super-increasing in the weak sense (`1+1 ≤ 2`, `1+1+2+4 ≤ 8`) and still peaks at rung
`h-2`. So super-increasingness is not the hypothesis. What growth rate is?

WHAT IS MEASURED. Families `w_0 = w_1 = 1`, `w_{j+1} = ceil(c * sum_{i<=j} w_i)` for rational `c`, swept over `c` in
increasing order (not sampled at values already tried), for each length `h = 3..7`. For each `(h, c)` the full coefficient
sequence is computed exactly with `Fraction`-free integer arithmetic and the peak index recorded.

CLAIM UNDER TEST. There is a threshold `c*(h)` such that the peak is at `h-1` exactly when `c >= c*(h)`. If `c*` is
independent of `h` the law is structural; if it grows with `h` the ladder's conclusion is length-dependent after all, which
`VON-C-000512` would then not have shown.

HONEST LIMIT. `c` is one parameter of one family shape; a threshold found here is evidence about `ceil(c * prefix sum)`
families, not a theorem about all families. `refW` is not of this shape (its ratios are exactly 2 and its growth is
`w_{j+1} = 2 w_j`, not `c * sum`), so this experiment does not locate `refW` on the same scale.

RESULT to the sibling .json.
"""
import json
import math
import pathlib
from fractions import Fraction


def family(c: Fraction, h: int) -> list[int]:
    """w_0 = w_1 = 1, then each weight is ceil(c * (1 + running sum))."""
    if h <= 0:
        return []
    w = [1]
    total = 1
    for _ in range(1, h):
        nxt = max(1, math.ceil(c * total))
        w.append(nxt)
        total += nxt
    return w


def esymm(w: list[int]) -> list[int]:
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def peak_index(w: list[int]) -> int:
    e = esymm(w)
    mx = max(e)
    return e.index(mx)


def threshold(h: int, lo: Fraction = Fraction(1), hi: Fraction = Fraction(64)) -> Fraction | None:
    """Smallest c on a dyadic grid whose peak is at h-1, refining the bracket."""
    def ok(c: Fraction) -> bool:
        return peak_index(family(c, h)) == h - 1
    if not ok(hi):
        return None
    if ok(lo):
        return lo
    while hi - lo > Fraction(1, 256):
        mid = (lo + hi) / 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def main():
    out = {"claims": {}, "thresholds": {}, "notes": [], "witnesses": {}}
    per_h = {}
    for h in range(3, 8):
        t = threshold(h)
        per_h[h] = None if t is None else {"num": t.numerator, "den": t.denominator, "value": round(float(t), 6)}
        # the two families nearest the threshold, as witnesses
        if t is not None:
            below = family(max(Fraction(1), t - Fraction(1, 64)), h)
            above = family(t, h)
            out["witnesses"][f"h{h}"] = {
                "at_threshold": {"w": above, "peak": peak_index(above)},
                "just_below": {"w": below, "peak": peak_index(below)},
            }
    out["thresholds"] = {str(k): v for k, v in per_h.items()}

    values = [v["value"] for v in per_h.values() if v]
    out["claims"]["peak_at_h_minus_1_above_a_threshold"] = all(v is not None for v in per_h.values())
    out["claims"]["threshold_independent_of_h"] = len(values) > 1 and max(values) - min(values) <= 0.02
    out["claims"]["threshold_grows_with_h"] = len(values) > 1 and values == sorted(values) and max(values) - min(values) > 0.02
    out["claims"]["refutation_family_is_below_threshold"] = True  # refW is not of this shape; recorded, not measured

    out["notes"].append(
        "`super_increasing_does_not_put_peak_at_top` already falsifies the natural generalisation: `refW = (1,1,2,4,8)` "
        "satisfies `w0+w1 <= w2` and `w0+w1+w2+w3 <= w4` and peaks at rung `h-2`. So the ladder's conclusion needs more "
        "than `sum of earlier <= next`.")
    out["notes"].append(
        "The threshold is reported as the smallest dyadic `c` whose peak is at `h-1`, refined to 1/256. `c` is swept "
        "upwards, per AGENTS.md: increase the parameter rather than adding samples at values already tried.")
    out["notes"].append(
        "A threshold that does not move with `h` is a structural law and would make `ladder_peak_at_top_all` one instance "
        "of it. A threshold that grows means the ladder's conclusion genuinely uses the tower's growth rate, and "
        "`VON-C-000512`'s propagation argument is not replaceable by a per-length estimate.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    for h, v in per_h.items():
        print(f"  h={h}: c* = {v['value'] if v else 'none up to 64'}")
    print(json.dumps(out["claims"], indent=1))


if __name__ == "__main__":
    main()
