/-
This file was a proof attempt and has been **promoted** to the public library.

The finished content — `Von.elems_subset_of_subset`, `Von.elems_card_lt_of_ssubset`, `Von.chain_card_le` — now
lives in `Von/SetTheory/RankTower.lean`.

The obstruction recorded in `VON-C-000047` turned out not to need a `Classical.choice` wrapper: `Finset.attach`
carries each element's membership proof, so every set in the family brings its own finiteness witness and the
cardinality map is an ordinary function after all.  See `VON-C-000047`, now PROVED for the upper bound.
-/
