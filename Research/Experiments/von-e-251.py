#!/usr/bin/env python3
"""von-e-251 — Does the reciprocal-sum drop criterion characterise anything but the top rung?

QUESTION. `esymm_drop_iff_recip` (`Von/GraphTheory/CodeLevel.lean:3182`) states

    esymmSeq w k (k+1) >= esymmSeq w (k+1) (k+1)  <->  1 <= sum_{j <= k} 1/w_j ,

i.e. for the `(k+1)`-WEIGHT PREFIX the top rung does not rise. A paraphrase that drops the prefix
qualifier -- "`e_k >= e_{k+1}` iff `1 <= sum_{j<=k} 1/w_j`" -- reads as a statement about any family.
An earlier record of this programme carried exactly that paraphrase.

CLAIM TESTED, two parts.

  (A) TOP RUNG. For every family and every `m >= 1`, the `m`-prefix satisfies
          `e_{m-1} >= e_m`  <->  `1 <= sum_{j<m} 1/w_j`.
      Expected: ZERO violations. Reason: `e_m * sum_{j<m} 1/w_j = e_{m-1}` (the reciprocal identity
      `VON-C-000555`: `e_{m-1}/e_m` IS the reciprocal sum), so the two sides are the same inequality
      scaled by the positive `e_m`. This part is the theorem.

  (B) INTERIOR RUNGS. For a family of `h` weights and an interior `k` with `k+1 < h`, does the SAME
      comparison hold with `e_k, e_{k+1}` taken on the whole `h`-family?
      Expected: many violations, i.e. the criterion is top-rung-only and does not transfer to longer
      families. Each violation is a counterexample to the paraphrase.

ENUMERATION. Weights drawn from `1..MAXW`, families of size `2..MAXH`. Exact rational arithmetic
(`fractions.Fraction`). Deterministic: no randomness, no clocks.

ARTEFACT. Counts, violation rates, and the smallest interior counterexample by (h, max weight).
"""
from __future__ import annotations

import itertools
import json
import math
import pathlib
from fractions import Fraction

MAXW = 6
MAXH = 5


def esymm(ws, k):
    """Elementary symmetric function of a tuple of positive ints."""
    if k < 0 or k > len(ws):
        return 0
    return sum(math.prod(c) for c in itertools.combinations(ws, k))


def recip_sum(ws, m):
    """sum_{j < m} 1/w_j as an exact rational."""
    return sum(Fraction(1, w) for w in ws[:m])


def main() -> int:
    top_checked = 0
    top_violations = 0
    interior_checked = 0
    interior_violations = 0
    worst = None          # smallest interior counterexample seen, keyed by (h, max weight, weights)
    per_h = {}

    for h in range(2, MAXH + 1):
        h_int_checked = 0
        h_int_viol = 0
        for fam in itertools.product(range(1, MAXW + 1), repeat=h):
            # (A) every prefix's top rung
            for m in range(1, h + 1):
                lhs = esymm(fam[:m], m - 1) >= esymm(fam[:m], m)
                rhs = recip_sum(fam, m) >= 1
                top_checked += 1
                if lhs != rhs:
                    top_violations += 1
            # (B) interior rungs of the full h-family
            for k in range(0, h - 1):
                lhs = esymm(fam, k) >= esymm(fam, k + 1)
                rhs = recip_sum(fam, k + 1) >= 1
                interior_checked += 1
                h_int_checked += 1
                if lhs != rhs:
                    interior_violations += 1
                    h_int_viol += 1
                    key = (h, max(fam), fam, k)
                    if worst is None or key[:2] < worst[:2]:
                        worst = key
        per_h[str(h)] = {
            "interior_checked": h_int_checked,
            "interior_violations": h_int_viol,
            "violation_rate": round(h_int_viol / h_int_checked, 6) if h_int_checked else 0.0,
        }

    out = {
        "experiment": "von-e-251",
        "question": "does the reciprocal-sum drop criterion characterise anything but the top rung?",
        "parameters": {"max_weight": MAXW, "max_height": MAXH,
                       "families": sum(MAXW ** h for h in range(2, MAXH + 1))},
        "top_rung": {
            "checked": top_checked,
            "violations": top_violations,
            "verdict": "holds" if top_violations == 0 else "FAILS",
            "reason": "e_m * recipSum = e_{m-1} (VON-C-000555), so the two sides are one inequality scaled",
        },
        "interior_rungs": {
            "checked": interior_checked,
            "violations": interior_violations,
            "verdict": "criterion is top-rung-only" if interior_violations else "transfers",
            "violation_rate": round(interior_violations / interior_checked, 6) if interior_checked else 0.0,
        },
        "per_height": per_h,
        "smallest_interior_witness": None if worst is None else {
            "height": worst[0], "weights": list(worst[2]), "k": worst[3],
            "e_k": esymm(worst[2], worst[3]),
            "e_k_plus_1": esymm(worst[2], worst[3] + 1),
            "recip_sum_to_k": str(recip_sum(worst[2], worst[3] + 1)),
        },
    }
    path = pathlib.Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(out, indent=2) + "\n")

    print(f"von-e-251: {out['parameters']['families']} families, weights 1..{MAXW}, height 2..{MAXH}")
    print(f"  (A) top rung:     {top_checked} checks, {top_violations} violations -> {out['top_rung']['verdict']}")
    print(f"  (B) interior rung:{interior_checked} checks, {interior_violations} violations "
          f"({out['interior_rungs']['violation_rate']:.4f}) -> {out['interior_rungs']['verdict']}")
    for hh, d in per_h.items():
        print(f"      h={hh}: {d['interior_violations']}/{d['interior_checked']} "
              f"= {d['violation_rate']:.4f}")
    w = out["smallest_interior_witness"]
    if w:
        print(f"  smallest witness: weights {w['weights']} at k={w['k']}: "
              f"e_k={w['e_k']} < e_k+1={w['e_k_plus_1']} but recip_sum={w['recip_sum_to_k']} >= 1")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
