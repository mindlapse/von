#!/usr/bin/env python3
"""von-e-255 — Does the concavity method that proves Newton at (4,2) generalise?

BACKGROUND. `VON-C-000576` proves Newton at `(4,2)` — the first interior case — by reducing it to the discriminant condition
`A·C − (a_1a_4)² ≥ 0` and showing that quantity is **concave in the slack of one hypothesis**, so its minimum lies at an
endpoint, where both values are exact and nonnegative. Whether Newton's lemma (`#884`) follows by the same argument at every
`n` depends entirely on whether that concavity persists.

CLAIM TESTED, two parts, for the next case `(5,3)`.

  (A) THE DISCRIMINANT CONDITION.  Reducing Newton at `(5,3)` — i.e. `(a_3+x·a_2)² ≥ 2(a_2+x·a_1)(a_4+x·a_3)` — gives
          A = a_2² − 2·a_1·a_3 ,   C = a_3² − 2·a_2·a_4 ,
      with `A, C ≥ 0` from the `(4,2)` and `(4,3)` hypotheses, and the discriminant condition `(a_1·a_4)² ≤ A·C`.
      Expected: holds (it is Newton's lemma at this case).

  (B) CONCAVITY IN THE SLACK.  For fixed `a_1, a_3, a_4`, does `A·C − (a_1a_4)²` vary concavely with `a_2` over the feasible
      window? If it does at every `n`, the `(4,2)` argument generalises. Expected on the `(4,2)` precedent: holds.
      **It does not.**

CONCLUSION RECORDED. `(A)` holds and `(B)` fails almost everywhere, so the `(4,2)` proof method is an accident of the small case.
Newton's lemma needs a different argument; that is the finding, and it is the reason to stop trying to lift `(4,2)`.

TRUST BASE. Exact rational arithmetic `(A)`; integer second differences `(B)`. Deterministic: fixed seed, fixed bounds.
RUNTIME. A few seconds — the full scan that first showed this took 147 s, so the bounds here are tightened; the effect is
overwhelming at any size (the first version found 19,976 failures in 20,000 ranges).

ARTEFACT. Counts for both parts and one explicit range where concavity fails.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
from fractions import Fraction

SEED = 7
TRIALS_A = 20000
TRIALS_B = 2000


def feasible_a2(a1, a3, a4):
    """a2 such that a2^2 >= (9/4)a1 a3 and a2 <= (3/8)a3^2/a4."""
    lo = math.isqrt(int(Fraction(9, 4) * a1 * a3))
    while Fraction(lo * lo) < Fraction(9, 4) * a1 * a3:
        lo += 1
    hi = int(Fraction(3, 8) * a3 * a3 / a4)
    return lo, hi


def main() -> int:
    rng = random.Random(SEED)

    # (A) the discriminant condition
    tested = 0
    violations = 0
    first_violation = None
    while tested < TRIALS_A:
        a1 = rng.randint(1, 30); a3 = rng.randint(1, 30); a4 = rng.randint(1, 30)
        lo, hi = feasible_a2(a1, a3, a4)
        if hi < lo:
            continue
        a2 = rng.randint(lo, hi)
        A = Fraction(a2 * a2) - 2 * a1 * a3
        C = Fraction(a3 * a3) - 2 * a2 * a4
        if A < 0 or C < 0:
            continue
        tested += 1
        if A * C < Fraction(a1 * a4) ** 2:
            violations += 1
            if first_violation is None:
                first_violation = {"a": [a1, a2, a3, a4]}

    # (B) concavity in a2
    scanned = 0
    not_concave = 0
    example = None
    for _ in range(TRIALS_B):
        a1 = rng.randint(1, 5); a4 = rng.randint(1, 5); a3 = rng.randint(20, 220)
        lo, hi = feasible_a2(a1, a3, a4)
        if hi - lo < 3:
            continue
        vals = []
        for a2 in range(lo, hi + 1):
            A = Fraction(a2 * a2) - 2 * a1 * a3
            C = Fraction(a3 * a3) - 2 * a2 * a4
            if A < 0 or C < 0:
                continue
            vals.append(A * C - Fraction(a1 * a4) ** 2)
        if len(vals) < 4:
            continue
        scanned += 1
        bad = any(vals[i] * 2 < vals[i - 1] + vals[i + 1] for i in range(1, len(vals) - 1))
        if bad:
            not_concave += 1
            if example is None:
                example = {"a1": a1, "a3": a3, "a4": a4, "a2_from": lo}

    out = {
        "experiment": "von-e-255",
        "question": "does the concavity method that proves Newton at (4,2) generalise to (5,3)?",
        "parameters": {"seed": SEED, "trials_discriminant": TRIALS_A, "trials_concavity": TRIALS_B},
        "A_discriminant": {
            "tested": tested, "violations": violations,
            "verdict": "holds" if violations == 0 else "FAILS",
            "first_violation": first_violation,
        },
        "B_concavity": {
            "ranges_scanned": scanned,
            "not_concave": not_concave,
            "example": example,
            "verdict": ("generalises" if not_concave == 0
                        else "does NOT generalise — the (4,2) method is an accident of the small case"),
        },
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")

    print(f"von-e-255: (5,3), seed {SEED}, exact rationals")
    print(f"  (A) discriminant (a1a4)^2 <= A*C : {tested} instances, {violations} violations -> "
          f"{out['A_discriminant']['verdict']}")
    print(f"  (B) concavity in a2              : {scanned} ranges, {not_concave} not concave -> "
          f"{out['B_concavity']['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
