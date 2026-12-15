/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.SetSideDefect

set_option autoImplicit false

/-!
# The defect has a floor: one omission per repeated level

`VON-C-000379` says the profile bound's slack is the cross-level non-edge count, and `VON-C-000380` that the slack is positive off the
chain profiles. This module gives the first *quantitative* lower bound on it, and it depends on the profile alone:

    #{h : 2 ≤ profile t h} ≤ codeNonEdges t

The argument is extensionality. Two distinct nodes at the same level must differ in their children, and children always lie strictly below,
so one of them omits a node it could have contained — one defect per repeated level, and distinct levels give distinct defects (the upper
vertex's level separates them). Hence

    edgeSum t + #{h : 2 ≤ profile t h} ≤ profileBound t,

a strict refinement of the profile bound wherever the profile has a repeated level. It is *not* sharp: the fibre `(1,1,2,6,1)` has two
repeated levels and a measured gap of seven (`VON-E-203`), so this is a floor and not a formula.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The levels with a repeated node. -/
public noncomputable def repeatedLevels (t : ℕ) : Finset ℕ :=
  (Finset.range (H t + 1)).filter (fun h => 2 ≤ profile t h)

/-- **The defect's floor**: every repeated level forces at least one omission, so the defect dominates the number of repeated levels. -/
public theorem card_repeatedLevels_le_codeNonEdges (t : ℕ) : (repeatedLevels t).card ≤ codeNonEdges t := by
  classical
  have hex : ∀ h ∈ repeatedLevels t, ∃ p : ℕ × ℕ, p.1 ∈ closure t ∧ H p.1 = h ∧
      p.2 ∈ closure t ∧ H p.2 < h ∧ p.2 ∉ kids p.1 := by
    intro h hh
    have h2 : 2 ≤ ((closure t).filter (fun c => H c = h)).card := by
      rw [← profile_eq]
      exact (Finset.mem_filter.mp hh).2
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < ((closure t).filter (fun c => H c = h)).card)
    obtain ⟨huA, huH⟩ := Finset.mem_filter.mp hu
    obtain ⟨hwA, hwH⟩ := Finset.mem_filter.mp hw
    have hne : kids u ≠ kids w := by
      intro heq
      exact huw (by rw [← code_kids u, ← code_kids w]; exact congrArg code heq)
    by_cases hsub : kids u ⊆ kids w
    · have hsub2 : ¬ kids w ⊆ kids u := fun h2' => hne (Finset.Subset.antisymm hsub h2')
      obtain ⟨b, hbw, hbu⟩ := Finset.not_subset.mp hsub2
      refine ⟨(u, b), huA, huH, kids_subset_closure hwA hbw, ?_, hbu⟩
      have hlt : H b < H w := locallyFiniteHeight_lt hbw
      rw [hwH] at hlt
      exact hlt
    · obtain ⟨b, hbu, hbw⟩ := Finset.not_subset.mp hsub
      refine ⟨(w, b), hwA, hwH, kids_subset_closure huA hbu, ?_, hbw⟩
      have hlt : H b < H u := locallyFiniteHeight_lt hbu
      rw [huH] at hlt
      exact hlt
  choose q hq using hex
  let F : ℕ → ℕ × ℕ := fun h => if hh : h ∈ repeatedLevels t then q h hh else (0, 0)
  have hF : ∀ h (hh : h ∈ repeatedLevels t), F h = q h hh := by
    intro h hh
    simp only [F, dif_pos hh]
  have hmaps : ∀ h ∈ repeatedLevels t, F h ∈
      ((closure t).product (closure t)).filter (fun p => H p.2 < H p.1 ∧ p.2 ∉ kids p.1) := by
    intro h hh
    rw [hF h hh]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq h hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h3⟩, ⟨?_, h5⟩⟩
    rw [h2]
    exact h4
  have hinj : Set.InjOn F ↑(repeatedLevels t) := by
    intro h₁ h₁S h₂ h₂S he
    have hhe : q h₁ h₁S = q h₂ h₂S := by
      rw [← hF h₁ h₁S, ← hF h₂ h₂S]
      exact he
    obtain ⟨-, hH1, -, -, -⟩ := hq h₁ h₁S
    obtain ⟨-, hH2, -, -, -⟩ := hq h₂ h₂S
    have hfst : (q h₁ h₁S).1 = (q h₂ h₂S).1 := by rw [hhe]
    rw [← hH1, hfst, hH2]
  rw [codeNonEdges]
  calc (repeatedLevels t).card
      = ((repeatedLevels t).image F).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

/-- **The refined bound**: the profile bound minus one per repeated level is still an upper bound for the edge count. -/
public theorem edgeSum_add_repeatedLevels_le_profileBound (t : ℕ) :
    edgeSum t + (repeatedLevels t).card ≤ profileBound t := by
  have h1 := codeNonEdges_add_edgeSum t
  have h2 := card_repeatedLevels_le_codeNonEdges t
  omega

end Von
