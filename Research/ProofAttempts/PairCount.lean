import Mathlib
import Von.Combinatorics.PowersetSum

open Finset

theorem card_subset_pairs {α : Type*} [DecidableEq α] (s : Finset α) :
    ((s.powerset.product s.powerset).filter (fun p => p.1 ⊆ p.2)).card = 3 ^ s.card := by
  rw [Finset.card_filter]
  change (∑ p ∈ s.powerset ×ˢ s.powerset, if p.1 ⊆ p.2 then (1 : ℕ) else 0) = 3 ^ s.card
  rw [Finset.sum_product, Finset.sum_comm]
  have hinner : ∀ y ∈ s.powerset, (∑ x ∈ s.powerset, if x ⊆ y then (1 : ℕ) else 0) = 2 ^ y.card := by
    intro y hy
    have hy' : y ⊆ s := Finset.mem_powerset.mp hy
    rw [← Finset.card_filter]
    have hfil : s.powerset.filter (fun x => x ⊆ y) = y.powerset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hy', h⟩⟩
    rw [hfil, Finset.card_powerset]
  rw [Finset.sum_congr rfl hinner]
  exact Von.sum_two_pow_card_powerset s
