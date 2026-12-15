#!/usr/bin/env python3
"""von-e-243 -- is strict super-increasingness exactly the hypothesis for "peak at h-1"?

QUESTION. `von-e-242` found that for families `w_{j+1} = ceil(c * sum_{i<=j} w_i)` the peak is at `h-1` precisely when
`c > 1`, with the threshold essentially independent of `h` (1.00385 for `h >= 5`, and `c = 1` failing). At `c = 1` the
family is `1,1,2,4,8,16,...` — the refutation family of `VON-C-000495` extended — and it peaks at `h-2`.

So the candidate law is: **strict** super-increasingness, `w_{j+1} > sum_{i<=j} w_i`, is exactly the boundary.

CLAIM UNDER TEST. Every strictly super-increasing family `w_0 <= w_1 < ...` has `e_{h-1} >= e_r` for all `r`, i.e. the
peak is at `h-1`. And conversely, every family that is super-increasing but not strictly has its peak below `h-1`.

WHAT IS MEASURED. Three populations.
  1. EXHAUSTIVE: all families with `w_0 = 1`, `w_i <= 24`, strictly super-increasing, for `h = 3..6`. Small enough to rule
     out sampling bias for short lengths.
  2. EXHAUSTIVE non-strict: the same bounds for families that are super-increasing with at least one equality, so the
     converse has a population too.
  3. DEEP: fixed-seed random strictly super-increasing families for `h = 7..10`, where exhaustion is impossible. Growth is
     capped so the integers stay small enough to compute exactly.

HONEST LIMIT. Exhaustion is bounded by `w_i <= 24`; a counterexample needing a larger weight would be missed. The deep
population is random, not exhaustive, and its seed is fixed so the run is reproducible rather than representative.
`e_r` is computed with exact integer arithmetic throughout.

RESULT to the sibling .json.
"""
import json
import pathlib
import random


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def peak(e):
    mx = max(e)
    return e.index(mx)


def strict(w):
    s = w[0]
    for x in w[1:]:
        if not x > s:
            return False
        s += x
    return True


def nonstrict_super(w):
    s = w[0]
    ok = True
    equal = False
    for x in w[1:]:
        if x < s:
            return False
        if x == s:
            equal = True
        s += x
    return ok and equal


def exhaustive(h, cap, pred):
    """All families of length h with w0 = 1, each weight <= cap, satisfying `pred`."""
    def rec(prefix, total):
        if len(prefix) == h:
            if pred(prefix):
                yield list(prefix)
            return
        for x in range(1, cap + 1):
            if pred(prefix + [x]):
                yield from rec(prefix + [x], total + x)
    yield from rec([1], 1)


def main():
    out = {"claims": {}, "populations": {}, "notes": [], "witnesses": {}}

    # 1 and 2: exhaustive
    strict_rows = []
    for h in range(3, 7):
        n = 0
        bad = None
        for w in exhaustive(h, 24, strict):
            n += 1
            if peak(esymm(w)) != h - 1 and bad is None:
                bad = {"w": w, "peak": peak(esymm(w)), "h_minus_1": h - 1}
        strict_rows.append({"h": h, "families": n, "peak_not_at_h_minus_1": bad})
    out["populations"]["strict_exhaustive_w_le_24"] = strict_rows

    loose_rows = []
    for h in range(3, 7):
        n = 0
        n_peak_top = 0
        example = None
        for w in exhaustive(h, 24, nonstrict_super):
            n += 1
            if peak(esymm(w)) == h - 1:
                n_peak_top += 1
                if example is None:
                    example = w
        loose_rows.append({"h": h, "families": n, "with_peak_at_h_minus_1": n_peak_top,
                           "example_peak_at_top": example})
    out["populations"]["nonstrict_exhaustive_w_le_24"] = loose_rows

    # 3: deep random
    rng = random.Random(20261214)
    deep = []
    for h in (7, 8, 9, 10):
        n = 400
        bad = None
        for _ in range(n):
            w = [1]
            for _j in range(h - 1):
                s = sum(w)
                w.append(s + rng.randint(1, max(1, s // 4 + 1)))
            if not strict(w):
                continue
            p = peak(esymm(w))
            if p != h - 1 and bad is None:
                bad = {"w": w[:6] + ["..."], "peak": p}
        deep.append({"h": h, "families": n, "seed": 20261214, "peak_not_at_h_minus_1": bad})
    out["populations"]["strict_random_deep"] = deep

    out["claims"]["strict_super_increasing_implies_peak_at_h_minus_1"] = all(
        r["peak_not_at_h_minus_1"] is None for r in strict_rows) and all(
        r["peak_not_at_h_minus_1"] is None for r in deep)
    out["claims"]["nonstrict_can_still_peak_at_top"] = any(r["with_peak_at_h_minus_1"] > 0 for r in loose_rows)
    out["claims"]["nonstrict_never_peaks_at_top"] = all(r["with_peak_at_h_minus_1"] == 0 for r in loose_rows)
    out["witnesses"]["strict_unsatisfiable_under_cap"] = [r for r in strict_rows if r["families"] == 0]

    out["notes"].append(
        "Strict super-increasingness over integers is a strong condition: each weight exceeds the sum of all earlier ones, "
        "so the family is dominated by its last term. The question is whether that alone locates the peak, or whether the "
        "ladder's much faster tower growth is genuinely needed.")
    out["notes"].append(
        "The non-strict population is not merely a converse test: `refW = (1,1,2,4,8)` is in it, and `VON-C-000495` "
        "already shows its peak at `h-2`. A population count of families that still peak at `h-1` is the honest way to "
        "see whether equality is what breaks it or whether something else does.")
    out["notes"].append(
        "`von-e-242` swept `c` upward rather than sampling; this experiment instead exhausts the small lengths, because a "
        "law about all families cannot be established by one parametrised shape.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    for r in strict_rows:
        print(f"  strict h={r['h']}: {r['families']} families, counterexample={r['peak_not_at_h_minus_1']}")
    for r in loose_rows:
        print(f"  non-strict h={r['h']}: {r['families']} families, peak-at-top={r['with_peak_at_h_minus_1']}")
    for r in deep:
        print(f"  deep h={r['h']}: {r['families']} random, counterexample={r['peak_not_at_h_minus_1']}")
    print(json.dumps(out["claims"], indent=1))


if __name__ == "__main__":
    main()
