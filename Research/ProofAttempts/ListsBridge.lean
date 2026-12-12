/-
`Research/ProofAttempts/ListsBridge.lean` — ARCHIVED

Everything this file was developed for is now proved and promoted to the public library:
`Von/SetTheory/ListsBridge.lean` contains `Lists'.toZFSet`, `Lists'.mem_toZFSet`, `subset_mem`,
`bridge`, `Finsets.toZFSet`, `Finsets.toZFSet_hf`, `Finsets.toZFSet_surjective_on_hf`, and the
`rankNat` measure lemmas.

The obstruction that kept it here for several iterations — `Lists.Equiv` and `Lists'.Subset` are
declared in a `mutual` block, so `induction` on them is refused and after `cases` their constructor
implicit arguments are inaccessible — is written up in `Research/Conjectures/VON-C-000013.md`, which is
the record to read before attempting anything similar with Mathlib's `Lists`.

No code is kept here: a second copy would drift from the library.
-/
