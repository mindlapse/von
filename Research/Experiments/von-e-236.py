#!/usr/bin/env python3
"""von-e-236 -- Verifying the interior threshold criterion against brute force.

QUESTION. `VON-C-000515` proves two statements about raising a single weight `w_j` by `d` in a weight family of length `h`:

    esymmSub_interior_peak_iff:
      (rung r+1 of the raised family >= rung r)   <=>   d * (e_r - e_{r-1})(deleted j) >= (e_r - e_{r+1})(original)
    esymmSub_peakStep_shift_iff:
      sign of the change in the peak step at r+1  ==  sign of (e_r - e_{r-1})(deleted j)

A mis-stated `iff` would be a silent defect: Lean checks the proof against the statement it was given, not against the
mathematical claim the statement was supposed to encode. This experiment checks the STATEMENTS, not the proofs, by
brute force over a population.

WHAT IS MEASURED, for every family, every index `j`, every rung `r >= 1`, and several deltas `d`:

  (a) the criterion's two sides agree (no mismatch);
  (b) the sign claim's two sides agree (both strictly positive, both strictly negative, or both zero);
  (c) the population size actually covered, so the claim is bounded by a number rather than by an adjective.

HONEST LIMIT.  Six families of length five and one of length six: this is a check of the statement against instances, not
a proof of it, and the proof is Lean's. Its value is that a transcription error between the mathematics and the Lean
statement would show up here and nowhere else.

RESULT to the sibling .json.
"""
import json
import pathlib
from itertools import combinations


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def esymm_fin(w, r, idx):
    """e_r over the index set `idx`, by direct enumeration of r-subsets."""
    total = 0
    for c in combinations(idx, r):
        p = 1
        for i in c:
            p *= w[i]
        total += p
    return total


FAMILIES = [
    [1, 1, 2, 4, 8],
    [1, 1, 2, 4, 16],
    [1, 2, 4, 8, 16],
    [1, 3, 9, 27, 81],
    [1, 1, 1, 1, 1],
    [1, 1, 2, 12, 20],
    [1, 2, 4, 8, 16, 32],
]
DELTAS = (1, 2, 5, 9, 30)


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}
    crit_tested = 0
    crit_bad = []
    sign_tested = 0
    sign_bad = []

    for base in FAMILIES:
        h = len(base)
        ew = esymm(base)
        for j in range(h):
            delidx = [i for i in range(h) if i != j]
            for r in range(1, h):
                B = esymm_fin(base, r, delidx) - esymm_fin(base, r - 1, delidx)
                for d in DELTAS:
                    v = list(base)
                    v[j] += d
                    ev = esymm(v)

                    lhs = ev[r] <= ev[r + 1]
                    rhs = d * B >= ew[r] - ew[r + 1]
                    crit_tested += 1
                    if lhs != rhs:
                        crit_bad.append({"family": base, "j": j, "r": r, "d": d,
                                         "criterion_says": lhs, "algebra_says": rhs})

                    change = (ev[r + 1] - ev[r]) - (ew[r + 1] - ew[r])
                    sign_tested += 1
                    if (change > 0) != (B > 0) or (change < 0) != (B < 0):
                        sign_bad.append({"family": base, "j": j, "r": r, "d": d,
                                         "change": change, "deleted_step": B})

    out["claims"]["interior_peak_iff_agrees_on_every_instance"] = len(crit_bad) == 0
    out["claims"]["peakStep_shift_sign_agrees_on_every_instance"] = len(sign_bad) == 0
    out["witnesses"]["criterion_instances_tested"] = crit_tested
    out["witnesses"]["sign_instances_tested"] = sign_tested
    out["witnesses"]["criterion_mismatches"] = crit_bad[:5]
    out["witnesses"]["sign_mismatches"] = sign_bad[:5]

    out["notes"].append(
        "The deleted-set elementary symmetric functions are computed by direct enumeration of r-subsets, while the full "
        "family is computed by the Pascal recursion. Two independent computations, so a transcription error in the "
        "criterion's algebra would surface as a mismatch rather than cancelling.")
    out["notes"].append(
        "`r >= 1` is enforced because the criterion is false at r = 0 -- the deleted sequence's step at -1 should "
        "contribute e_0 = 1 but has no r-1 to index. The Lean statement carries the same hypothesis for the same "
        "reason (VON-C-000514).")
    out["notes"].append(
        "This checks the STATEMENTS, not the proofs. Lean verifies a proof against the statement it is given, so a gap "
        "between the intended mathematics and the formal statement is invisible to the kernel and visible only to an "
        "independent computation like this one.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print("criterion instances:", crit_tested, "mismatches:", len(crit_bad))
    print("sign instances:", sign_tested, "mismatches:", len(sign_bad))


if __name__ == "__main__":
    main()
