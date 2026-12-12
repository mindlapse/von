/-
`Research/ProofAttempts/TowerUpper.lean` — ARCHIVED

Promoted to `Von/SetTheory/RankTower.lean`: `sum_range_two_pow`, `enc_lt_EncTower_succ_aux`,
`EncTower_le_enc_lt`, `rank_eq_largest`.

The route that worked, after a false start with `bitIndices` and `Finset.sum_le_sum_of_subset_of_nonneg`:
`Von.enc_eq_sum_codes` already writes the code as a sum of `2 ^ i` over the *finite set* `codes hx`, and
`Von.mem_codes` characterises its members.  So "every set bit is small" becomes a `Finset.range` inclusion
and the bound is `Σ_{i < N} 2^i = 2^N - 1`.  Trying to do the same through `List.bitIndices` costs an
extra List→Finset translation and an unrelated `Nodup` obligation.

Lesson: the library already had the sum-over-the-code-set form; search for it before rebuilding it from
`bitIndices`.
-/
