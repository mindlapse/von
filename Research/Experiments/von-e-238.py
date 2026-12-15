#!/usr/bin/env python3
"""von-e-238 -- Unimodality is Newton's inequality; the peak's POSITION is not.

QUESTION. `VON-C-000516` proved that a family with `1 < Σ 1/w_j` at every prefix has unimodal elementary symmetric
coefficients, by an elementary argument on the peak-step recursion. Is unimodality a result of this programme, or is it
classical? And if it is classical, what is left?

WHAT IS MEASURED.

  (a) unimodality of `e_1,…,e_n` for ARBITRARY positive integer families (not just `σ > 1` ones), by random search;
  (b) Newton's inequalities `(e_r / C(n,r))² ≥ (e_{r−1}/C(n,r−1))·(e_{r+1}/C(n,r+1))` on the same population -- the
      classical statement that implies log-concavity of the normalised sequence, hence unimodality;
  (c) whether the normalised sequence is itself unimodal, as the classical route requires.

WHY IT MATTERS.  If (a) holds for arbitrary families, then unimodality has nothing to do with the drop condition, and a
statement proved here by a `σ > 1` argument is a weaker route to a classical theorem. The programme's own rule is that
novelty is never claimed from absence in Mathlib, and the honest response to finding Newton underneath is to credit him
and ask what is actually new. What is new is the **position** of the peak, which unimodality does not determine: Newton
says the sequence rises then falls, not where.

RESULT to the sibling .json.
"""
import json
import pathlib
import random
from fractions import Fraction
from math import comb

SEED = 20261214
TRIALS = 6000


def esymm(w):
    e = [1]
    for x in w:
        e = [a + x * b for a, b in zip(e + [0], [0] + e)]
    return e


def sign_changes(seq):
    s = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
    nz = [x for x in s if x != 0]
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))


def main():
    out = {"claims": {}, "witnesses": {}, "notes": []}
    rng = random.Random(SEED)

    families = []
    for _ in range(TRIALS):
        n = rng.randint(3, 9)
        families.append([rng.randint(1, 80) for _ in range(n)])

    # (a) unimodality of e_1..e_n
    bad = [w for w in families if sign_changes(esymm(w)[1:]) > 1]
    out["claims"]["coefficients_unimodal_for_arbitrary_positive_families"] = len(bad) == 0
    out["witnesses"]["families_tested"] = len(families)
    out["witnesses"]["unimodality_counterexamples"] = bad[:5]

    # (b) Newton's inequalities
    triples = 0
    newton_bad = []
    for w in families:
        n = len(w)
        e = esymm(w)
        for r in range(1, n):
            lhs = Fraction(e[r], comb(n, r)) ** 2
            rhs = Fraction(e[r - 1], comb(n, r - 1)) * Fraction(e[r + 1], comb(n, r + 1))
            triples += 1
            if lhs < rhs:
                newton_bad.append({"w": w, "r": r})
    out["claims"]["newton_inequalities_hold_on_every_triple"] = len(newton_bad) == 0
    out["witnesses"]["newton_triples_tested"] = triples
    out["witnesses"]["newton_violations"] = newton_bad[:5]

    # (c) the normalised sequence is unimodal
    norm_bad = []
    for w in families:
        n = len(w)
        e = esymm(w)
        norm = [Fraction(e[r], comb(n, r)) for r in range(1, n + 1)]
        if sign_changes(norm) > 1:
            norm_bad.append(w)
    out["claims"]["normalised_sequence_unimodal"] = len(norm_bad) == 0
    out["witnesses"]["normalised_counterexamples"] = norm_bad[:5]

    out["notes"].append(
        "Newton's inequalities (1707) state that the normalised elementary symmetric functions of positive reals are "
        "log-concave, which implies unimodality of both the normalised and the unnormalised sequence. Unimodality of "
        "`e_r` is therefore CLASSICAL. The proof in VON-C-000516 is a different route -- an elementary recursion in `ℕ` "
        "under the hypothesis `1 < Σ 1/w_j` -- and must be presented as such, not as new mathematics.")
    out["notes"].append(
        "Mathlib contains Newton's IDENTITIES (Mathlib/RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean) but not "
        "Newton's INEQUALITIES, and no unimodality statement for `esymm`. So the ℕ-valued version with an explicit "
        "hypothesis is an upstream-contribution candidate even though the mathematics is three centuries old.")
    out["notes"].append(
        "What unimodality does NOT give is the peak's position, and every result of this arc that is not classical is "
        "about position: the ladder's peak at the top at every length, the monotonicity of the position in each weight, "
        "and the interior threshold as a shorter sequence's peak step. Newton says the sequence rises and falls; it does "
        "not say where the turn is.")
    out["notes"].append(
        "The search is randomised with a fixed seed, so the counts are reproducible but not exhaustive; the point is the "
        "absence of counterexamples over a wide population, which is what distinguishes 'probably classical' from "
        "'probably false'.")

    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["claims"], indent=1))
    print("families", len(families), "unimodality counterexamples", len(bad))
    print("newton triples", triples, "violations", len(newton_bad))


if __name__ == "__main__":
    main()
