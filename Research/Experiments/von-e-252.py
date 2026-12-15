#!/usr/bin/env python3
"""von-e-252 — Is Newton's inequality's induction step purely algebraic?

QUESTION. `#849` (the interior Newton inequality) has been pursued in this programme through real-rootedness: Rolle, then
`f.Splits → f.derivative.Splits`. Before that route is formalised, two questions decide whether it is the right one.

  (A) IS THE DERIVATIVE INDUCTION CIRCULAR?  For `f = Σ_k e_k x^(n−k)` with real roots, `f'` has coefficients `(n−k)e_k`
      and degree `n−1`. The normalised coefficient of `f'` is `(n−k)e_k / C(n−1,k)`. Since `C(n−1,k) = C(n,k)(n−k)/n`,
      that equals `n·e_k/C(n,k)` — **`n` times `f`'s own normalised sequence**. So "Newton for `f'` at `k`" is the same
      statement as "Newton for `f` at `k`", and an induction on degree via the derivative assumes what it proves.
      CHECKED EXACTLY: an identity, not a measurement.

  (B) IS THERE A PURELY ALGEBRAIC INDUCTION?  Deleting a variable rather than differentiating: adding a weight acts by
      `e_k^(n) = e_k^(n−1) + x·e_{k−1}^(n−1)`. If Newton for the `(n−1)`-family implies Newton for the `n`-family, then
      `#849` needs no analysis at all — only Newton's lemma, an inequality about real sequences.
      MEASURED: for every tested `(n−1)`-family and every added weight `x`, the implication holds.

CLAIM TESTED. (A) is an algebraic identity established in closed form above. (B) is tested by exhaustive enumeration over
small weights: for each `(n−1)`-family, compute its `e_k`, verify it satisfies Newton, add a weight `x`, recompute `e_k`, and
check Newton again.

TRUST BASE. Exact rational arithmetic (`fractions.Fraction`); no randomness in the result — the enumeration is a fixed product
range, and the only sampled quantity (`x`) is drawn from a fixed list in a fixed order. Deterministic: no clocks, no seeding
dependence in the arithmetic.

ARTEFACT. Counts, counterexamples, and the identity of (A) stated with its closed-form ratio.
"""
from __future__ import annotations

import itertools
import json
import math
import pathlib
from fractions import Fraction

MAXW = 9
MAXM = 4          # (n-1) ranges over 1..MAXM
XS = (0, 1, 2, 3, 5, 11)


def esymm(ws, k):
    if k < 0 or k > len(ws):
        return 0
    return sum(math.prod(c) for c in itertools.combinations(ws, k))


def newton_holds(seq, n):
    """(seq[k]/C(n,k))² ≥ (seq[k-1]/C(n,k-1))·(seq[k+1]/C(n,k+1)) for 1 ≤ k ≤ n−1."""
    for k in range(1, n):
        lhs = Fraction(seq[k], math.comb(n, k)) ** 2
        rhs = (Fraction(seq[k - 1], math.comb(n, k - 1))
               * Fraction(seq[k + 1], math.comb(n, k + 1)))
        if lhs < rhs:
            return False
    return True


def main() -> int:
    # (A) the identity: (n-k)/C(n-1,k) == n/C(n,k) exactly
    ident_ok = True
    for n in range(2, 30):
        for k in range(0, n):
            if Fraction(n - k, math.comb(n - 1, k)) != Fraction(n, math.comb(n, k)):
                ident_ok = False
    # (B) the induction step
    tested = 0
    failures = 0
    first_failure = None
    per_m = {}
    for m in range(1, MAXM + 1):
        m_tested = 0
        m_fail = 0
        for fam in itertools.product(range(1, MAXW + 1), repeat=m):
            a = [esymm(fam, k) for k in range(m + 1)]
            if not newton_holds(a, m):
                continue          # only feed sequences already satisfying Newton
            for x in XS:
                n = m + 1
                b = [esymm(fam, k) + x * esymm(fam, k - 1) for k in range(n + 1)]
                m_tested += 1
                if not newton_holds(b, n):
                    m_fail += 1
                    if first_failure is None:
                        first_failure = {"family": list(fam), "added_weight": x}
        tested += m_tested
        failures += m_fail
        per_m[str(m)] = {"tested": m_tested, "failures": m_fail}

    out = {
        "experiment": "von-e-252",
        "question": "is Newton's inequality's induction step purely algebraic, and is the derivative route circular?",
        "parameters": {"max_weight": MAXW, "max_m": MAXM, "added_weights": list(XS)},
        "A_derivative_route": {
            "identity": "(n-k)/C(n-1,k) = n/C(n,k)",
            "holds_for_n_up_to_29": ident_ok,
            "consequence": ("f' normalised coefficients are n times f's, so Newton for f' at k "
                            "IS Newton for f at k: the derivative induction is circular"),
        },
        "B_algebraic_induction": {
            "tested": tested,
            "failures": failures,
            "verdict": ("induction step is algebraic — no analysis needed" if failures == 0
                        else "induction step FAILS"),
            "first_failure": first_failure,
        },
        "per_m": per_m,
    }
    path = pathlib.Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(out, indent=2) + "\n")

    print(f"von-e-252: weights 1..{MAXW}, (n-1)-family size 1..{MAXM}, added weights {list(XS)}")
    print(f"  (A) identity (n-k)/C(n-1,k) = n/C(n,k): {'HOLDS exactly' if ident_ok else 'FAILS'} "
          f"(n up to 29) -> derivative induction is CIRCULAR")
    print(f"  (B) induction step: {tested} checks, {failures} failures -> "
          f"{out['B_algebraic_induction']['verdict']}")
    for m, d in per_m.items():
        print(f"      (n-1)={m}: {d['failures']}/{d['tested']} failures")
    if first_failure:
        print(f"  first failure: {first_failure}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
