module

public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

/-!
# The cardinality of a sigma-type Finset

Mathlib has `Finset.sigma`, `Finset.mem_sigma`, `Finset.sigma_eq_biUnion` and
`Finset.pairwiseDisjoint_map_sigmaMk`, but **not** the cardinality identity

    (s.sigma t).card = Σ i ∈ s, (t i).card

which is the double-counting step behind every "count the pairs" argument.  It follows from `sigma_eq_biUnion` and
`card_biUnion` given the pairwise disjointness of the fibres, which Mathlib does provide.

**Upstream candidate (§13).** This lemma is generic combinatorics with nothing set-theoretic in it; it belongs in
`Mathlib.Data.Finset.Sigma` next to `sigma_eq_biUnion`, and should be offered there.
-/

open Finset

namespace Finset

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]

/-- **The cardinality of a sigma-type Finset**: the fibres are counted and summed. -/
public theorem card_sigma' (s : Finset ι) (t : ∀ i, Finset (α i)) [∀ i, DecidableEq (α i)]
    [DecidableEq (Σ i, α i)] :
    (s.sigma t).card = ∑ i ∈ s, (t i).card := by
  rw [sigma_eq_biUnion, card_biUnion (pairwiseDisjoint_map_sigmaMk)]
  simp

end Finset
