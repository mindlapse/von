/-
This file was a proof attempt and has been **partly promoted** to the public library.

Promoted: `Von.card_le_tower_of_rank_le`, `Von.finset_chain_card_le` (now in `Von/SetTheory/RankTower.lean`).

**Not** promoted, and deliberately left unstated: the assembled ZFSet-level theorem "a `⊆`-chain inside `V_{k+1}`
has at most `T k + 1` members".  The mathematical proof is complete (compose the two promoted lemmas with the
chain's cardinality map), and `VON-E-007` confirms the resulting height `T (r−1) + 1` at every level up to `r=5`
— but the formal composition needs a transport from `Finset ZFSet` to `Finset (Finset ZFSet)` through
`ZFSet.elems`, and the per-element finiteness witnesses are dependent, so the map is not function-extensional
without a `Classical.choice` wrapper.  Recorded as `VON-C-000047`'s open half rather than forced through with
`sorry`.
-/
