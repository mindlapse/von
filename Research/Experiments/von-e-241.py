#!/usr/bin/env python3
"""von-e-241 -- Where the ladder's peak actually sits: h-1, one rung BELOW the top.

QUESTION. The records for `VON-C-000512` described its result as "the ladder's peak is at the top at every length". This
experiment checks that description against the object. `peakStep w n > 0` says `e_{n+1} > e_n` on the prefix of length
`n+2`, i.e. that the SECOND-to-top rung exceeds the third-to-top on every prefix. It does not say the topmost rung is the
largest. Where is the peak of `e_0, ..., e_h` for the length-`h` ladder prefix?

WHAT IS MEASURED.  For each reachable `h`, the whole coefficient sequence and the index of its maximum, compared against
`h` (the top) and `h-1` (one below). `h` up to 6 is reachable: `w_5 = 2^65536 - 65536` is an exact integer of about 19729
decimal digits, and `w_6` is not representable.

Also measured: the two single-rung comparisons that are proved as `ladder_rung_pred_strict_max` -- that rung `h-1` exceeds
rung `h-2` and does not exceed... is not below rung `h`.

WHY IT MATTERS.  A description error in a record is worse than an omitted result: `VON-C-000512`'s theorem is correct and
its stated meaning was not. The same mistake would mislead every downstream claim that depended on "the peak is at the
top".

HONEST LIMIT.  The global statement "rung `h-1` is the maximum" needs unimodality, which is Newton's inequality
(`VON-C-000517`) and is not formalised. What is both proved and measured here is the LOCAL statement: rung `h-1` beats
both its neighbours.

RESULT to the sibling .json.
"""
import json
import pathlib


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


LADDER = [1, 1, 2, 12, 65520]


def family(h):
    w = list(LADDER)
    if h >= 6:
        w = w[:5] + [2 ** 65536 - 65536]
    return w[:h]


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}
    rows = []
    for h in (3, 4, 5, 6):
        w = family(h)
        e = esymm(w)
        mx = max(e)
        idx = e.index(mx)
        rows.append({
            "h": h,
            "peak_rung": idx,
            "h_minus_1": h - 1,
            "peak_is_h_minus_1": idx == h - 1,
            "peak_is_top": idx == h,
            # store the comparisons, never the giant values themselves
            "e_last_gt_e_prev": e[h] > e[h - 1],
            "e_prev_gt_e_prev2": e[h - 1] > e[h - 2],
        })
    out["witnesses"]["rows"] = rows
    out["claims"]["peak_is_at_h_minus_1_not_at_the_top"] = all(r["peak_is_h_minus_1"] for r in rows)
    out["claims"]["top_rung_never_exceeds_the_one_below"] = all(not r["e_last_gt_e_prev"] for r in rows)
    out["claims"]["rung_h_minus_1_beats_its_lower_neighbour"] = all(r["e_prev_gt_e_prev2"] for r in rows)

    out["notes"].append(
        "`peakStep w n > 0` is a statement about the prefix of length `n+2`: it says rung `n+1` exceeds rung `n` there. For "
        "the full length-`h` prefix that is rung `h-1` exceeding rung `h-2`, which bounds the peak from below at `h-1`. "
        "It says nothing about rung `h`.")
    out["notes"].append(
        "The other side comes from the drop condition: `Σ 1/w_j > 1` gives `e_h ≤ e_{h-1}`, bounding the peak from above "
        "at `h-1`. Together the two give `h-1`, and neither alone does.")
    out["notes"].append(
        "This is a correction, not a new result: `VON-C-000512` is correct and was mis-described. The records are retracted "
        "in place rather than reworded, per the repository's invariant that a claim is never silently edited to be true.")
    out["notes"].append(
        "`h = 6` uses `w_5 = 2^65536 - 65536` exactly. The values are compared, never printed -- an earlier version of this "
        "family of experiments printed them and produced seventy-nine kilobytes of digits.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    for r in rows:
        print(f"  h={r['h']}: peak at rung {r['peak_rung']} (h-1={r['h_minus_1']}, top={r['h']})")


if __name__ == "__main__":
    main()
