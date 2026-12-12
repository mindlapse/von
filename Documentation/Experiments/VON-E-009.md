# VON-E-009 — the width formula and where it fails

**Script:** `Research/Experiments/von-e-009.py` (deterministic, exhaustive below rank 5)
**Output:** `Research/Experiments/von-e-009.json`
**Lean statements checked:** `Von.card_tc_eq_succ_of_transitive`, `Von.card_tc_eq_succ_iff_transitive`

## Question

`|tc x| = |x| + 1` holds for transitive sets by definition of transitivity. Does it hold for anything else?

## Answer

No. Across all 65 536 hereditarily finite sets of rank below 5 (of which **4 131 are transitive**):

* the formula holds on **every** transitive set — 0 violations;
* it holds on **no** non-transitive set — 0 exceptions;
* the smallest failure is code `2` = `{{∅}}`: width 3, cardinality 1.

So the formula is equivalent to transitivity, which is `Von.card_tc_eq_succ_iff_transitive`.

## Why the run mattered

Two of the four Lean lemmas in `VON-C-000051` were *suggested by this data*, not by the proof attempt: I set out to
prove only that transitive sets satisfy the formula, and the total absence of non-transitive hits is what made the
converse worth proving. This is the second consecutive experiment to change the theorem rather than confirm it
(cf. `VON-E-008`, where the absence of tightness forced `rank x + 1` down to `rank x`).

## Reproduce

    python3 Research/Experiments/von-e-009.py

## Method note

`VON-E-008` taught: uniform extremality across every rank is usually a theorem. This run adds the dual: **a
predicate that matches a structural condition on 100% of a full enumeration is a candidate characterisation.**
"0 non-transitive hits out of 61 405" is a much stronger signal than "all transitive sets satisfy it", and it is
the half that was free to compute.
