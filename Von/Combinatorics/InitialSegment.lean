module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

set_option autoImplicit false

/-!
# A finite downward-closed subset of `ℕ` is an initial segment

    Finset.eq_range_of_downwardClosed :
        (∀ i ∈ S, ∀ j, j < i → j ∈ S) → S = Finset.range S.card

The last piece of infrastructure needed for : in a totally comparable closure each vertex's index set is downward
closed, and this lemma identifies it with `range |S|`.

**Upstream candidate (§13).** Nothing set-theoretic; it belongs with the `Finset`/`range` material in Mathlib.
-/

open Finset

namespace Finset

/-- **A finite downward-closed subset of `ℕ` is an initial segment.** -/
public theorem eq_range_of_downwardClosed {S : Finset ℕ}
    (h : ∀ i ∈ S, ∀ j, j < i → j ∈ S) : S = Finset.range S.card := by
  have hsub : S ⊆ Finset.range S.card := by
    intro i hi
    rw [Finset.mem_range]
    have hr : Finset.range (i + 1) ⊆ S := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hji : j = i
      · rw [hji]; exact hi
      · exact h i hi j (by omega)
    have hcard := Finset.card_le_card hr
    rw [Finset.card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

end Finset
