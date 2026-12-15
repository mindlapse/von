#!/usr/bin/env python3
"""von-e-237 -- Unimodality and the one-rung bound, at increasing length.

QUESTION. `VON-C-000513` measured that raising one weight moves the peak by at most one rung, on families of length five.
`VON-C-000516` proves the reason: the ladder's peak steps, once negative, stay negative, because the recursion
`peakStep w (k+1) = topMargin w k + w (k+2) * peakStep w k` has both terms negative whenever the top margin is negative --
and the top margin is negative exactly when the reciprocal sum exceeds one. So the coefficient sequence is unimodal: one
sign change, downward.

Two things are measured here, both at INCREASING length rather than at more samples of the same length:

  (a) the one-rung bound, over families of length 4 to 10, ten deltas up to 10^5;
  (b) unimodality -- the number of sign changes in the peak-step sequence -- for the full family and for every
      single-weight deletion, since the interior threshold criterion of `VON-C-000515` is stated in terms of the deleted
      sequence.

WHY INCREASING LENGTH.  The programme's rule is to test by increasing the parameter, not by adding samples at the values
already tried: a claim about peaks that held at length 5 and failed at length 9 would have been invisible in the earlier
population. Both claims are checked across seven lengths here.

HONEST LIMIT.  Finite evidence for a statement about all lengths. (b) is proved for the ladder and for any family with
`1 < Σ 1/w_j` at every prefix; (a) is not proved, and this experiment is what says it is worth proving.

RESULT to the sibling .json.
"""
import json
import pathlib


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def peak(w):
    """Largest index of the maximum of e_1..e_n; ties resolve upward, making a decrease harder to produce."""
    e = esymm(w)[1:]
    best, idx = e[0], 1
    for i, v in enumerate(e, 1):
        if v >= best:
            best, idx = v, i
    return idx


def sign_changes(w):
    e = esymm(w)
    s = [e[r + 1] - e[r] for r in range(1, len(e) - 1)]
    nz = [x for x in s if x != 0]
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))


def family(name, h):
    if name == "super_increasing":
        w = [1, 1]
        while len(w) < h:
            w.append(sum(w) + 1)
        return w[:h]
    if name == "geometric_2":
        return [2 ** i for i in range(h)]
    if name == "geometric_3":
        return [3 ** i for i in range(h)]
    if name == "constant":
        return [1] * h
    if name == "ladder":
        b = [1, 1, 2, 12, 65520]
        while len(b) < h:
            b.append(b[-1] * 2)
        return b[:h]
    raise ValueError(f"unknown family {name!r}")


NAMES = ("super_increasing", "geometric_2", "geometric_3", "constant", "ladder")
LENGTHS = (4, 5, 6, 7, 8, 9, 10)
DELTAS = (1, 2, 3, 5, 9, 17, 50, 200, 1000, 10 ** 5)


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}

    # (a) the one-rung bound
    tried = 0
    violations = []
    largest = 0
    largest_witness = None
    for name in NAMES:
        for h in LENGTHS:
            base = family(name, h)
            p0 = peak(base)
            for j in range(h):
                for d in DELTAS:
                    v = list(base)
                    v[j] += d
                    step = peak(v) - p0
                    tried += 1
                    if abs(step) > largest:
                        largest = abs(step)
                        largest_witness = {"family": name, "h": h, "index": j, "delta": d,
                                           "from": p0, "to": peak(v)}
                    if abs(step) > 1:
                        violations.append({"family": name, "h": h, "index": j, "delta": d,
                                           "from": p0, "to": peak(v)})
    out["claims"]["one_weight_increase_moves_the_peak_at_most_one_rung"] = len(violations) == 0
    out["witnesses"]["one_rung_configurations"] = tried
    out["witnesses"]["one_rung_violations"] = violations[:5]
    out["witnesses"]["largest_observed_move"] = {"size": largest, "witness": largest_witness}

    # (b) unimodality, for the family and for every single-weight deletion
    full_bad = []
    del_bad = []
    checked_full = 0
    checked_del = 0
    for name in NAMES:
        for h in LENGTHS:
            base = family(name, h)
            checked_full += 1
            if sign_changes(base) > 1:
                full_bad.append({"family": name, "h": h, "changes": sign_changes(base)})
            for j in range(h):
                checked_del += 1
                if sign_changes([base[i] for i in range(h) if i != j]) > 1:
                    del_bad.append({"family": name, "h": h, "deleted": j})
    out["claims"]["coefficients_are_unimodal_at_every_length"] = len(full_bad) == 0
    out["claims"]["deleted_sequences_are_unimodal_too"] = len(del_bad) == 0
    out["witnesses"]["families_checked_for_unimodality"] = checked_full
    out["witnesses"]["deletions_checked_for_unimodality"] = checked_del
    out["witnesses"]["unimodality_violations"] = full_bad
    out["witnesses"]["deletion_unimodality_violations"] = del_bad

    out["notes"].append(
        "Lengths run 4 to 10 rather than more deltas at length 5. A peak claim that held at length 5 and failed at length "
        "9 would be invisible in the earlier population, and the programme's rule is to move the parameter.")
    out["notes"].append(
        "Unimodality of the DELETED sequences matters separately: VON-C-000515 states the interior threshold as the peak "
        "step of the sequence with one weight removed, so a claim about interior rungs is a claim about the shape of a "
        "shorter family's coefficients.")
    out["notes"].append(
        "VON-C-000516 proves the ladder's descent is irreversible from `1 < sum 1/w_j` alone, needing nothing about the "
        "tower's growth; that is why unimodality survived every length here. The one-rung bound is not proved and would "
        "need a comparison between the peak-step sequences of a family and of its deletions.")
    out["notes"].append(
        "All arithmetic is exact integer arithmetic; the largest intermediate at h=10 is about 3^(45), no floating point.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print("one-rung configurations:", tried, "violations:", len(violations),
          "largest move:", largest)
    print("unimodality: families", checked_full, "deletions", checked_del,
          "violations", len(full_bad), len(del_bad))


if __name__ == "__main__":
    main()
