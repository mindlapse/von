/-
# ATTEMPT — `vNum n = (n : Ordinal).toZFSet` (deferred). See `VON-C-000135`.

Would bridge `vNum` to Mathlib's ordinal tower, making `Von.exists_vNum_iff_isOrdinal` a corollary of
`ZFSet.IsOrdinal ↔ x ∈ Set.range toZFSet` plus finiteness of the numerals.

Plan:
1. `toZFSet_succ_ordinal : (Order.succ o).toZFSet = insert o.toZFSet o.toZFSet` by `ext x` + `Ordinal.mem_toZFSet_iff` +
   `Order.lt_succ_iff` (the two branches are `a < o` and `a = o`).
2. `vNum_eq_ordinal : vNum n = (n : Ordinal).toZFSet` by induction, unfolding `vNum (k+1) = insert (vNum k) (vNum k)`
   explicitly (it is not definitional for `rw`), then `ih` and step 1.

**Errors met in two rounds (mechanical, not mathematical):**
- `Ordinal.mem_toZFSet_iff.mp` inside a `rcases` pattern produced a `Quot.lift` term that would not destruct;
  needs `obtain ⟨a, ha, rfl⟩ := ...` on a named hypothesis instead of an inline pattern.
- `Order.lt_succ_self` and `Order.lt_succ_of_lt` **do not exist** (`Order.lt_succ_iff` does — see the note in
  `RESEARCH_FRONTIER`); the `o < succ o` and `a < o → a < succ o` steps need `Order.succ_le_iff`-style lemmas or
  `le_of_lt`+`Order.lt_of_lt_of_le`.
- `rw [ih]` on `vNum (k+1)` fails: the successor is not definitionally transparent to `rw`, so a `show`/`conv` unfolding step is
  needed first.

Deferred: the result is a convenience bridge, not a frontier advance, and the four theorems of `VON-C-000134` already give the
ordinal characterisation without it.
-/
