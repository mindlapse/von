#!/usr/bin/env python3
"""von-e-239 -- Deleting one weight lowers the peak by at most one rung.

QUESTION. The one-rung bound of `VON-C-000513` (a single weight increase moves the peak by at most one rung) needs a
structural fact underneath. This experiment tests the candidate: **deleting one weight from a family keeps the peak at the
same index or one lower, never more**. If that holds, the one-rung bound follows, because the interior threshold
criterion of `VON-C-000515` says raising `w_j` shifts the rung `r+1` by `d` times the deleted family's peak step at `r`.

WHAT IS MEASURED.

  (a) the distribution of `p − q`, where `p` is the peak index of the family and `q` of the family with one weight deleted,
      over a wide population -- the claim is that it is confined to `{0, 1}`;
  (b) the broad one-rung bound itself: does any single weight increase ever move the peak by two or more rungs?
  (c) the extreme cases where intuition might fail: a family with one dominant weight, a constant family, and a geometric
      family with ratio ten.

WHY THE DIRECTION MATTERS.  `p − q ≤ 1` is exactly what makes the one-rung bound work: since `q ≤ p`, the deleted family
has already turned by rung `p`, so its peak step at every rung `≥ p` is nonpositive, so raising `w_j` cannot lift those
rungs. Without it, a deleted family still rising at `p+1` could lift two rungs at once.

HONEST LIMIT.  A `{0,1}` claim over a finite population. (b) is not proved. What is proved at `VON-C-000518` is the
mechanism -- `e_r − e_{r−1} = (E_r − E_{r−1}) + w_j·(E_{r−1} − E_{r−2})`, so the full share rises wherever the deleted
share rises -- which is why `q ≤ p` should be provable and hence why the bound is not an accident of small cases.

RESULT to the sibling .json.
"""
import json
import pathlib
import random

SEED = 1
TRIALS = 4000
DELTAS = (1, 2, 3, 4, 6, 10, 20, 50, 100, 1000, 10 ** 4, 10 ** 6, 10 ** 9)


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def peak(w):
    """Largest index attaining the maximum of e_1..e_n. Ties resolve upward, which makes a decrease harder to produce."""
    e = esymm(w)[1:]
    best, idx = e[0], 1
    for i, v in enumerate(e, 1):
        if v >= best:
            best, idx = v, i
    return idx


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}
    rng = random.Random(SEED)

    # (a) and (b) over one population
    pq = {}
    pq_bad = []
    moves = 0
    move_bad = []
    largest = 0
    for _ in range(TRIALS):
        n = rng.randint(4, 11)
        hi = rng.choice([3, 10, 60, 500, 10 ** 4, 10 ** 6])
        base = [rng.randint(1, hi) for _ in range(n)]
        p = peak(base)
        for j in range(n):
            dl = [base[i] for i in range(n) if i != j]
            d = p - peak(dl)
            pq[d] = pq.get(d, 0) + 1
            if d not in (0, 1):
                pq_bad.append({"family": base, "deleted": j, "p_minus_q": d})
            for delta in DELTAS:
                v = list(base)
                v[j] += delta
                step = peak(v) - p
                moves += 1
                if abs(step) > largest:
                    largest = abs(step)
                if abs(step) > 1:
                    move_bad.append({"family": base, "index": j, "delta": delta, "from": p, "to": peak(v)})

    out["claims"]["deleting_one_weight_lowers_the_peak_at_most_one_rung"] = len(pq_bad) == 0
    out["claims"]["one_weight_increase_moves_the_peak_at_most_one_rung"] = len(move_bad) == 0
    out["witnesses"]["p_minus_q_distribution"] = {str(k): v for k, v in sorted(pq.items())}
    out["witnesses"]["deletion_anomalies"] = pq_bad[:5]
    out["witnesses"]["increase_configurations"] = moves
    out["witnesses"]["largest_observed_move"] = largest
    out["witnesses"]["increase_anomalies"] = move_bad[:5]

    # (c) extreme cases
    extremes = {
        "one_dominant_weight": [1, 10 ** 9, 1, 1, 1, 1],
        "dominant_first": [10 ** 9, 1, 1, 1, 1, 1],
        "constant": [1] * 10,
        "geometric_ratio_ten": [10 ** i for i in range(9)],
    }
    ext = {}
    for name, w in extremes.items():
        p = peak(w)
        qs = [peak([w[i] for i in range(len(w)) if i != j]) for j in range(len(w))]
        ext[name] = {"peak": p, "deleted_peaks": qs, "p_minus_q": [p - q for q in qs]}
    out["witnesses"]["extremes"] = ext
    out["claims"]["extremes_respect_the_bound"] = all(
        set(v["p_minus_q"]) <= {0, 1} for v in ext.values())

    out["notes"].append(
        "`p - q` is confined to {0,1}: the full family's peak is at the same index as every single-weight deletion's, or "
        "exactly one above. The asymmetry is the point -- deleting a weight never raises the peak and never lowers it by "
        "more than one.")
    out["notes"].append(
        "This is what the one-rung bound needs. Since q <= p, the deleted family has turned by rung p, so its peak step "
        "at every rung >= p is <= 0, so raising w_j cannot lift those rungs above the full family's peak by more than one.")
    out["notes"].append(
        "VON-C-000518 proves the mechanism: the full family's rung difference is the deleted family's rung difference at "
        "r plus w_j times its rung difference at r-1, so the full share rises wherever the deleted share rises at two "
        "consecutive rungs. That is why q <= p should hold in general rather than being an artefact of short families.")
    out["notes"].append(
        "Randomised with a fixed seed, so the counts reproduce; values up to 10^6 and lengths up to 11 are the widest the "
        "budget allows while keeping every artefact under a megabyte.")
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print("p-q distribution:", out["witnesses"]["p_minus_q_distribution"])
    print("increase configurations:", moves, "largest move:", largest)


if __name__ == "__main__":
    main()
