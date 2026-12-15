#!/usr/bin/env python3
"""von-e-235 -- Is the peak of a super-increasing sequence monotone in its weights?

QUESTION. `VON-C-000495` refuted "super-increasing puts the peak at the top" with `(1,1,2,4,8)`, whose peak sits at
`h-2`, and `VON-C-000496` showed the peak step is affine in the LAST weight with slope the earlier step, so raising the
last weight moves the peak up. Both results are about one weight. The interior question is: if a single weight anywhere
in the sequence increases, can the peak move DOWN? If not, the peak's position is a monotone function of the weight
vector, which would make every family's peak comparable to its least member.

WHAT IS MEASURED.  For a population of weight families and every single-index increase by each of several deltas,
the index of the maximum of `e_1, …, e_n` (ties resolved to the largest index). Reported:

  (a) whether the peak index is nondecreasing as the raised weight grows, at every index and in every family;
  (b) how far the peak moves in one step -- whether it can jump by more than one rung;
  (c) the families where raising a weight moves the peak to the very top, which is the phenomenon the ladder exhibits
      at every length (`VON-C-000512`) and which no super-increasing family manages from its own least member.

WHY IT MATTERS.  `esymmSub_mono` makes the least member of a family decisive for the TOP rung. If the peak's position
is monotone in the weights, a similar reduction is available for interior rungs, which is the untouched half of the
share (`VON-C-000493` showed duality cannot carry the top characterisation there).

HONEST LIMIT.  This is a finite population of short families. A monotone-in-each-weight law is a statement about all
weight vectors of every length; nothing here establishes it. The experiment finds whether the law is worth proving and
which single counterexample, if any, would kill it.

RESULT to the sibling .json.
"""
import json
import pathlib


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def peak_index(w):
    """Index (1-based) of the largest e_r, ties resolved upward -- the peak can only move up under a tie break that
    favours later rungs, so a decrease would be a genuine decrease."""
    e = esymm(w)[1:]
    best = e[0]
    idx = 1
    for i, v in enumerate(e, start=1):
        if v >= best:
            best = v
            idx = i
    return idx


FAMILIES = {
    "super_1_1_2_4_8": [1, 1, 2, 4, 8],
    "super_1_1_2_4_16": [1, 1, 2, 4, 16],
    "tie_1_1_2_4_14": [1, 1, 2, 4, 14],
    "geometric_1_2_4_8_16": [1, 2, 4, 8, 16],
    "geometric_1_3_9_27_81": [1, 3, 9, 27, 81],
    "constant_1_1_1_1_1": [1, 1, 1, 1, 1],
    "ladder_prefix": [1, 1, 2, 12, 65520],
    "long_super": [1, 2, 4, 8, 16, 32, 64],
}

DELTAS = (1, 2, 4, 8, 16, 32, 64)


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}
    rows = []
    monotone_everywhere = True
    max_jump = 0
    jump_witness = None
    reached_top = []

    for name, base in FAMILIES.items():
        for pos in range(len(base)):
            peaks = []
            for d in DELTAS:
                v = list(base)
                v[pos] += d
                peaks.append(peak_index(v))
            mono = all(peaks[i] <= peaks[i + 1] for i in range(len(peaks) - 1))
            if not mono:
                monotone_everywhere = False
            for i in range(len(peaks) - 1):
                step = peaks[i + 1] - peaks[i]
                if step > max_jump:
                    max_jump = step
                    jump_witness = {"family": name, "index": pos, "from": peaks[i], "to": peaks[i + 1]}
            if max(peaks) == len(base):
                reached_top.append({"family": name, "index": pos, "peaks": peaks})
            rows.append({"family": name, "raised_index": pos, "peak_of_base": peak_index(base),
                         "peaks": peaks, "nondecreasing": mono})

    out["claims"]["peak_index_nondecreasing_in_every_single_weight"] = monotone_everywhere
    out["claims"]["peak_can_jump_more_than_one_rung"] = max_jump > 1
    out["claims"]["raising_a_weight_can_reach_the_top"] = len(reached_top) > 0
    out["witnesses"]["rows"] = rows
    out["witnesses"]["largest_single_step"] = {"size": max_jump, "witness": jump_witness}
    out["witnesses"]["reach_top"] = reached_top

    out["notes"].append(
        "Ties are resolved to the LARGEST index. That direction makes the claim harder to satisfy: a tie at two rungs "
        "reports the upper one, so a reported decrease would be real rather than an artefact of tie-breaking.")
    out["notes"].append(
        "The structural reason the law should hold: e_r is affine in each weight w_j, with slope the elementary "
        "symmetric function e_{r-1} of the sequence with index j deleted. Raising w_j therefore raises the peak step "
        "at r by exactly the peak step of the shorter sequence at r-1 -- so a weight increase moves the peak in the "
        "direction of the shorter sequence's own peak. Proving that needs a deletion map on `ℕ → ℕ`, which the "
        "library does not have; it is the named next step, not a defect of this measurement.")
    out["notes"].append(
        "The ladder prefix 1,1,2,12,65520 is included because VON-C-000512 proves its peak is at the top at every "
        "length; here it is used only as a long-weight comparison inside a five-term family.")
    out["notes"].append(
        "All arithmetic is exact integer arithmetic on elementary symmetric functions computed by the Pascal recursion; "
        "no floating point, no sampling.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print("largest single step:", max_jump, jump_witness)
    print("families/indices reaching the top:", [f"{r['family']}@{r['index']}" for r in reached_top])


if __name__ == "__main__":
    main()
