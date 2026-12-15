#!/usr/bin/env python3
"""von-e-253 — What hypothesis does Newton's induction step need?

QUESTION. `von-e-252` established that the step "Newton at size `m` ⟹ Newton at size `m+1`", via
`b_k = a_k + x·a_{k−1}`, holds on every `(n−1)`-family tested — so `#849` needs no analysis. But it fed the step only sequences
that **arise from families**, where every `e_k > 0` for positive weights. Stated of an *arbitrary* sequence satisfying the
quadratic condition, is the step true?

CLAIM TESTED, two parts.

  (A) UNRESTRICTED. For any nonnegative sequence `a` of length `m+1` satisfying
          (a_k/C(m,k))² ≥ (a_{k−1}/C(m,k−1))·(a_{k+1}/C(m,k+1))     for 1 ≤ k ≤ m−1
      and any `x ≥ 0`, does `b_k = a_k + x·a_{k−1}` satisfy the same at `m+1`?
      Expected: **false** — zeros in the interior break it.

  (B) STRICTLY POSITIVE. Same, restricted to `a_k ≥ 1` and `x ≥ 1`.
      Expected: **holds** — this is the hypothesis families actually supply, since `e_k > 0` for positive weights.

WHY IT MATTERS. A formal statement of Newton's lemma must carry the hypothesis the step needs. Stating it of arbitrary sequences
would be a false theorem; stating it with positivity is the version that induction can use. This is hypothesis minimisation run in
the direction that matters — not "can I weaken it" but "what must I keep".

TRUST BASE. Exact rational arithmetic. Deterministic: fixed seed, fixed enumeration order; the counts reported are of a fixed
sample and the artefact records the seed.

ARTEFACT. Counts for both parts, and an explicit counterexample to the unrestricted form.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
from fractions import Fraction

TRIALS = 20000
SEEDS = (3, 12, 60)


def newton_ok(a, n):
    for k in range(1, n):
        if Fraction(a[k], math.comb(n, k)) ** 2 < (
                Fraction(a[k - 1], math.comb(n, k - 1)) * Fraction(a[k + 1], math.comb(n, k + 1))):
            return False
    return True


def step(a, x, m):
    ext = list(a) + [0]
    return [ext[k] + x * (ext[k - 1] if k >= 1 else 0) for k in range(m + 2)]


def run(positive, trials, hi, seed):
    rng = random.Random(seed)
    tested = failures = 0
    first = None
    for _ in range(trials):
        m = rng.randint(2, 6)
        lo = 1 if positive else 0
        a = [rng.randint(lo, hi) for _ in range(m + 1)]
        if positive and min(a) < 1:
            continue
        if not newton_ok(a, m):
            continue
        x = rng.randint(1 if positive else 0, hi)
        b = step(a, x, m)
        tested += 1
        if not newton_ok(b, m + 1):
            failures += 1
            if first is None:
                first = {"a": a, "x": x, "m": m}
    return tested, failures, first


def main() -> int:
    unrestricted = {}
    positive = {}
    ex = None
    for hi in SEEDS:
        t, f, first = run(False, TRIALS, hi, 5)
        unrestricted[str(hi)] = {"tested": t, "failures": f}
        if ex is None and first:
            ex = first
        t, f, _ = run(True, TRIALS, hi, 5)
        positive[str(hi)] = {"tested": t, "failures": f}

    ut = sum(v["tested"] for v in unrestricted.values())
    uf = sum(v["failures"] for v in unrestricted.values())
    pt = sum(v["tested"] for v in positive.values())
    pf = sum(v["failures"] for v in positive.values())

    out = {
        "experiment": "von-e-253",
        "question": "what hypothesis does Newton's induction step need?",
        "parameters": {"trials_per_seed": TRIALS, "weight_bounds": list(SEEDS), "seed": 5},
        "A_unrestricted": {
            "tested": ut, "failures": uf,
            "verdict": "FALSE without positivity" if uf else "holds",
            "counterexample": ex,
        },
        "B_strictly_positive": {
            "tested": pt, "failures": pf,
            "verdict": "holds" if pf == 0 else "FAILS",
        },
        "per_bound": {"unrestricted": unrestricted, "positive": positive},
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")

    print(f"von-e-253: {TRIALS} draws per bound {list(SEEDS)}, seed 5, exact rationals")
    print(f"  (A) unrestricted:  {ut} Newton-satisfying sequences, {uf} failures -> "
          f"{out['A_unrestricted']['verdict']}")
    if ex:
        print(f"      counterexample: a={ex['a']} with x={ex['x']} (m={ex['m']})")
    print(f"  (B) strictly positive (a_k >= 1, x >= 1): {pt} sequences, {pf} failures -> "
          f"{out['B_strictly_positive']['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
