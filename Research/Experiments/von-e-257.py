#!/usr/bin/env python3
"""von-e-257 — Is Newton's inequality at k = 2 self-inductive?

BACKGROUND. `VON-C-000580` proves Newton at `k = 2` — the mathematical content of `#849` — as a two-family sum of squares.
`#890` is its Lean formalisation. The tempting shortcut is an induction on `n`: the recurrence
`e_k^(n) = e_k^(n-1) + w·e_{k-1}^(n-1)` turns the statement into a quadratic in the new weight `w`, so if the `(n-1)` statement
implied the `n` statement, every step would be `nlinarith` and no sum of squares would be needed.

CLAIM TESTED. That

    2(n-3)·e_2^2  >=  3(n-2)·e_1·e_3        implies        2(n-2)·(e_2 + w·e_1)^2  >=  3(n-1)·(e_1 + w)·(e_3 + w·e_2)

for all `e_1, e_2, e_3 >= 0` satisfying the premise and all `w >= 0` — where the `e`'s range over *all* non-negative triples, not
only those realisable as elementary symmetric functions of positive reals.

EXPECTED. It fails. The counterexamples are then not realisable from positive reals (already `e_2 <= e_1^2/3` is violated), which is
the point: the statement is not self-inductive on the relaxed domain, so an `nlinarith` induction cannot close it and the sum of
squares is doing real work.

METHOD. Exact `Fraction` arithmetic, fixed seed, bounded search. For each `n`, draw `(e_1, e_2, e_3)` from `[0,60]` and `w` from
`[0,40]`; keep the instances satisfying the premise; check the conclusion.

RUNTIME. A few seconds. Deterministic (fixed seed and bounds).

ARTEFACT. Per-`n` counts of instances tested and conclusions failing, plus the first counterexample.
"""
from __future__ import annotations

import json
import pathlib
import random
from fractions import Fraction

SEED = 11
NS = [4, 5, 6, 8]
DRAWS = 200000


def main() -> int:
    rng = random.Random(SEED)
    out = {}
    for n in NS:
        tested = 0
        fails = 0
        first = None
        for _ in range(DRAWS):
            e1 = Fraction(rng.randint(0, 60))
            e2 = Fraction(rng.randint(0, 60))
            e3 = Fraction(rng.randint(0, 60))
            if not (2 * (n - 3) * e2 * e2 >= 3 * (n - 2) * e1 * e3):
                continue
            w = Fraction(rng.randint(0, 40))
            E1 = e1 + w
            E2 = e2 + w * e1
            E3 = e3 + w * e2
            tested += 1
            if not (2 * (n - 2) * E2 * E2 >= 3 * (n - 1) * E1 * E3):
                fails += 1
                if first is None:
                    first = {"e1": int(e1), "e2": int(e2), "e3": int(e3), "w": int(w)}
        # is the first counterexample realisable from positive reals at n-1?
        realisable = None
        if first is not None:
            e1f = Fraction(first["e1"])
            e2f = Fraction(first["e2"])
            realisable = {"e2_le_e1_sq_over_3": bool(e2f <= e1f * e1f / 3) if e1f > 0 else False}
        out[str(n)] = {
            "premise_instances": tested,
            "conclusion_failures": fails,
            "failure_fraction": round(fails / tested, 4) if tested else None,
            "first_counterexample": first,
            "first_counterexample_maclaurin_ok": None if realisable is None else realisable["e2_le_e1_sq_over_3"],
        }

    refuted = all(v["conclusion_failures"] > 0 for v in out.values())
    artefact = {
        "experiment": "von-e-257",
        "question": "is Newton at k=2 self-inductive on the relaxed domain of non-negative triples?",
        "parameters": {"seed": SEED, "draws_per_n": DRAWS, "n": NS},
        "result": out,
        "verdict": ("NOT self-inductive: the (n-1) statement does not imply the n one for arbitrary non-negative triples, so the "
                    "sum-of-squares identity is necessary and an nlinarith induction cannot close #890"
                    if refuted else "self-inductive on the sampled domain"),
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(artefact, indent=2) + "\n")

    print(f"von-e-257: Newton k=2 self-inductivity, seed {SEED}, exact rationals")
    for n in NS:
        v = out[str(n)]
        print(f"  n={n}: {v['premise_instances']} premise instances, {v['conclusion_failures']} failures "
              f"({v['failure_fraction']})  first={v['first_counterexample']}  "
              f"maclaurin-ok={v['first_counterexample_maclaurin_ok']}")
    print(f"  verdict: {artefact['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
