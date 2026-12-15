/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.Combinatorics.PowersetSum

set_option autoImplicit false

/-!
# Layer cake: a sum is the integral of its level sets

For a finset `s` and a function `f : α → ℕ`, the identity

    Σ_{a ∈ s} f a = Σ_{j < sup f} #{a ∈ s : j + 1 ≤ f a}

is the discrete layer-cake (or "sum of an integer is the sum of its superlevel counts") identity. It is the tool behind every
`Σ = Σ_j #{… ≥ j}` argument in the counting programme, and it is completely general: nothing about codes, trees or sets enters.

The reason it matters here is `VON-P-018` §9's proof debt: the upper bound for the fibre `(1,1,2,k,1)` is
`Σ_i |kids v_i| ≤ Σ_j min(k, #{admissible subsets of size ≥ j})`, where the left side is layer cake over the `k` nodes at the repeated
level and the right side caps each layer by `k` — so the "uncapped" identity is the half that needs no case analysis, and the cap is
`min_le_left` plus distinctness.
-/

@[expose] public section

namespace Von

/-- The superlevel set of `f` at height `j + 1` is a filter, so the layer sums are filter cardinalities. -/
public theorem card_filter_le_of_le_sup {α : Type*} (s : Finset α) (f : α → ℕ) {a : α} (ha : a ∈ s) :
    (Finset.range (s.sup f)).filter (fun j => j + 1 ≤ f a) = Finset.range (f a) := by
  have hle : f a ≤ s.sup f := Finset.le_sup (f := f) ha
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h2⟩
    omega
  · intro h
    exact ⟨by omega, by omega⟩

/-- **Layer cake.**  A sum of natural numbers is the sum, over heights, of the number of elements reaching that height. -/
public theorem sum_eq_sum_card_filter_superlevel {α : Type*} (s : Finset α) (f : α → ℕ) :
    s.sum f = ∑ j ∈ Finset.range (s.sup f), (s.filter (fun a => j + 1 ≤ f a)).card := by
  calc s.sum f
      = s.sum (fun a => ((Finset.range (s.sup f)).filter (fun j => j + 1 ≤ f a)).card) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [card_filter_le_of_le_sup s f ha, Finset.card_range]
    _ = s.sum (fun a => ∑ j ∈ Finset.range (s.sup f), if j + 1 ≤ f a then 1 else 0) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.sum_boole]
        simp
    _ = ∑ j ∈ Finset.range (s.sup f), s.sum (fun a => if j + 1 ≤ f a then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range (s.sup f), (s.filter (fun a => j + 1 ≤ f a)).card := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.sum_boole]
        simp

/-- **The capped form**: a family of `k` sets inside an ambient family `t` has total size at most the layer sums capped by `k`.
This is the inequality that bounds a repeated level's contribution in `VON-P-018` §9: the `k` nodes at the repeated level are distinct
admissible subsets, so their sizes are capped both by `k` (there are `k` of them) and by how many admissible subsets reach each height. -/
public theorem sum_card_le_sum_min_card_filter {α : Type*} {t u : Finset (Finset α)} (hu : u ⊆ t) :
    u.sum Finset.card
      ≤ ∑ j ∈ Finset.range (u.sup Finset.card),
          min u.card ((t.filter (fun S => j + 1 ≤ S.card)).card) := by
  rw [sum_eq_sum_card_filter_superlevel (s := u) (f := Finset.card)]
  refine Finset.sum_le_sum (fun j hj => ?_)
  refine le_min ?_ ?_
  · exact Finset.card_filter_le _ _
  · exact Finset.card_le_card (fun S hS => Finset.mem_filter.mpr
      ⟨hu (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩)

/-- The same bound with the range extended by one, which is the form `VON-P-018` §9 uses. -/
public theorem sum_card_le_sum_min_card_filter_succ {α : Type*} {t u : Finset (Finset α)} (hu : u ⊆ t) :
    u.sum Finset.card
      ≤ ∑ j ∈ Finset.range (u.sup Finset.card + 1),
          min u.card ((t.filter (fun S => j + 1 ≤ S.card)).card) := by
  refine le_trans (sum_card_le_sum_min_card_filter hu) ?_
  rw [Finset.sum_range_succ]
  exact Nat.le_add_right _ _

end Von
