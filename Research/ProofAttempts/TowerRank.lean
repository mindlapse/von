/-
`Research/ProofAttempts/TowerRank.lean` — ARCHIVED

Promoted to `Von/SetTheory/RankTower.lean`: `EncTower`, `EncTower_mono`, `EncTower_le_enc_aux`,
`EncTower_le_enc`, `chain`, `chain_rank`, `enc_singleton`, `chain_enc`, `EncTower_rank_tight`.

Two things worth remembering before attacking anything similar:

* Induct on the *code*, not the rank.  Membership strictly decreases `enc`; the element witnessing
  `rank x ≥ 1` has rank `≥ rank x - 1` but possibly much larger, so an induction on the rank cannot
  reach it.  Same lesson as the Ackermann bijection.
* A rewrite whose motive contains a *proof* of the rewritten term fails ("motive is not type correct").
  `enc`'s finiteness witness is such a proof, so `rw [∅ ∪ {x} = {x}]` is rejected; use `enc_congr` to
  transport the witness instead.

No code is kept here; a second copy would drift.
-/
