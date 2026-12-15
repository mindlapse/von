#!/usr/bin/env python3
"""von-e-254 — The ratio bound behind the criterion's one-directional failure.

QUESTION. `von-e-251` showed the interior drop criterion fails in exactly one direction. The explanation offered in
`VON-C-000566` was a ratio bound: for a family of `h` weights,

    e_k(h) / e_{k+1}(h)  ≤  Σ_{j≤k} 1/w_j ,

with equality exactly at the top rung `k = h−1` (where it is the reciprocal identity `e_{h−1}/e_h = Σ_{j<h} 1/w_j`). That
figure was produced inline and never registered, so the paper could not cite an instrument for it. This is the instrument.

CLAIM TESTED. For every family and every `k` with `e_{k+1} > 0`:
  (i)  `e_k/e_{k+1} ≤ Σ_{j≤k} 1/w_j`;
  (ii) equality holds **only** at `k = h−1` (no interior equality).

WHY IT MATTERS. (i) with `e_k ≥ e_{k+1}` immediately gives `1 ≤ Σ_{j≤k} 1/w_j` — the one-directional implication `von-e-251`
measured at 15,711-vs-0. So this bound is the mechanism behind that measurement, and (ii) says the top rung is the equality case
rather than a special fact.

TRUST BASE. Exact rational arithmetic; exhaustive over the stated grid. Deterministic: no randomness, no clocks.

ARTEFACT. Checks, violations, interior-equalities, and the extremal (largest) ratio observed relative to its bound.
"""
from __future__ import annotations

import itertools
import json
import math
import pathlib
from fractions import Fraction

MAXW = 7
MAXH = 6


def esymm(ws, k):
    if k < 0 or k > len(ws):
        return 0
    return sum(math.prod(c) for c in itertools.combinations(ws, k))


def main() -> int:
    checked = 0
    violations = 0
    interior_equal = 0
    top_equalities = 0
    first_violation = None
    slack_sum = Fraction(0)

    for h in range(2, MAXH + 1):
        for fam in itertools.product(range(1, MAXW + 1), repeat=h):
            s = Fraction(0)
            for k in range(0, h):
                s += Fraction(1, fam[k])          # Σ_{j≤k} 1/w_j, built incrementally
                ek, ek1 = esymm(fam, k), esymm(fam, k + 1)
                if ek1 == 0:
                    continue
                ratio = Fraction(ek, ek1)
                checked += 1
                if ratio > s:
                    violations += 1
                    if first_violation is None:
                        first_violation = {"weights": list(fam), "k": k}
                elif ratio == s:
                    if k == h - 1:
                        top_equalities += 1
                    else:
                        interior_equal += 1
                slack_sum += s - ratio

    out = {
        "experiment": "von-e-254",
        "question": "is e_k/e_{k+1} <= sum_{j<=k} 1/w_j, with equality only at the top rung?",
        "parameters": {"max_weight": MAXW, "max_height": MAXH},
        "checked": checked,
        "violations": violations,
        "verdict": "holds" if violations == 0 else "FAILS",
        "first_violation": first_violation,
        "equalities": {
            "top_rung": top_equalities,
            "interior": interior_equal,
            "verdict": "equality only at the top" if interior_equal == 0 else "interior equality occurs",
        },
        "mean_slack": float(slack_sum / checked) if checked else 0.0,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")

    print(f"von-e-254: weights 1..{MAXW}, heights 2..{MAXH}")
    print(f"  checks {checked}, violations {violations} -> {out['verdict']}")
    print(f"  equality cases: top rung {top_equalities}, interior {interior_equal} "
          f"-> {out['equalities']['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
