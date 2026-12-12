# VON-E-008 — what the root-free closure costs in rank

**Script:** `Research/Experiments/von-e-008.py` (deterministic, exhaustive)
**Output:** `Research/Experiments/von-e-008.json`
**Lean statement checked:** `Von.rank_transClos_le`, `Von.rank_transClos_eq`

## Question

`transClos x` is the least transitive superset of `x` (`VON-C-000049`). How much rank does that cost?

## Answer

Nothing. `rank (transClos x) = rank x` at every one of the 65 559 sets of rank below 5.

## What the run refuted

The original claim was `rank (transClos x) ≤ rank x + 1` with `x = {{∅}}` offered as a tightness witness ("rank 1,
closure rank 2"). Both wrong:

* `{{∅}}` is code `2`, rank **2** — the witness was asserted, never computed;
* no set below rank 5 takes the `+1` slack at all.

The absence of any tight case turned out to be the tell: equality everywhere means the other inequality holds too,
and it does, because each member of `x` is a member of the closure. The sharp statement is an equality.

## Reproduce

    python3 Research/Experiments/von-e-008.py

Codes below rank `r` enumerate exactly `T(r) = 1, 2, 4, 16, 65536, …` sets, matching `Von.card_hfRankLt`.

## Method note

A uniform result across every rank — here "tight everywhere" — is usually a theorem, not a boundary case. The
first `VON-E-007` run had the same signature with the opposite meaning: a uniform *discrepancy* indicts the
computation, a uniform *extremality* indicts the conjecture.
