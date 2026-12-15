module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false

/-!
# Double counting: a sum of filtered cardinalities is a filtered product

The identity behind every "count the pairs" argument:

    ∑ a ∈ s, #(s.filter (r a)) = #((s ×ˢ s).filter (fun p => r p.1 p.2))

The right-hand side is the number of pairs `(a,b)` in `s × s` satisfying `r`; the left-hand side counts them one `a` at a
time.  Mathlib has neither this nor the sigma version (`Finset.card_sigma'`, in `Von/Combinatorics/SigmaCard.lean`), and
their absence is what makes cardinality arguments over dependent structures painful.

**Upstream candidates (§13).** Both this and `card_sigma'` are generic combinatorics and belong in
`Mathlib.Data.Finset.Prod` / `Mathlib.Data.Finset.Sigma`.
-/

open Finset

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- **Double counting**: summing the cardinalities of the `r`-fibres over `s` counts the `r`-pairs in `s × s`. -/
public theorem sum_card_filter_eq_card_filter_product (s : Finset α) (r : α → α → Prop)
    [DecidableRel r] :
    (∑ a ∈ s, (s.filter (r a)).card) = ((s.product s).filter (fun p => r p.1 p.2)).card := by
  have hinner : ∀ a ∈ s, (s.filter (r a)).card = ∑ b ∈ s, (if r a b then 1 else 0 : ℕ) := by
    intro a _
    rw [← sum_filter]
    simp [Finset.sum_const]
  calc (∑ a ∈ s, (s.filter (r a)).card)
      = ∑ a ∈ s, ∑ b ∈ s, (if r a b then 1 else 0 : ℕ) := Finset.sum_congr rfl hinner
    _ = ∑ p ∈ s.product s, (if r p.1 p.2 then 1 else 0 : ℕ) := (Finset.sum_product s s (fun p => (if r p.1 p.2 then 1 else 0 : ℕ))).symm
    _ = ((s.product s).filter (fun p => r p.1 p.2)).card := by
        rw [← sum_filter]
        simp [Finset.sum_const]

end Finset
