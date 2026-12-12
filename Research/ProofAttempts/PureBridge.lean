/-
`Research/ProofAttempts/PureBridge.lean` — ARCHIVED

Promoted in full to `Von/SetTheory/ListsBridge.lean`: `subset_ofList`, `subset_of_forall`, `inj_aux`,
`finsets_injective_pe`, and the headline `finsetsEquivHF : Finsets PEmpty ≃ {x // HF x}`.

Two transferable lessons, both already in the public module's docstrings:

* A `Subset` derivation is easier to *construct* than to destruct.  `subset_ofList` builds one by
  recursion on the element list, which is why the mutual-inductive obstruction never arises here even
  though `Lists.Equiv`/`Lists'.Subset` are declared in a `mutual` block.
* `PEmpty` is load-bearing.  With no atoms, `Lists' PEmpty false` is uninhabited and `cases` closes it,
  so a `Sigma`-typed prelist can be used where a `true`-indexed one is required.  For general `α` the
  equivalence is false: an `atom a` is `Equiv` only to itself, so `f a` may coincide with a set
  buildable without atoms.

No code is kept here; a second copy would drift.
-/