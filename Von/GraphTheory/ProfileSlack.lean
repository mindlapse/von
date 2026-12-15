/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ProfileBoundConverse

set_option autoImplicit false

/-!
# The slack has a name: the cross-level non-edge count

The profile bound `E ≤ Σ_h p_h (Σ_{j<h} p_j)` is attained only by the numerals (`VON-C-000378`).  The obvious next question is what
the *slack* is.  It is not an anonymous residue: it is a count of pairs.  For each closure member `a`, the nodes of lower level that
`a` does *not* contain are exactly the missing edges the bound allows for, so

    codeNonEdges t + edgeSum t = profileBound t

where `codeNonEdges t` counts the pairs `(a, b)` with `H b < H a` and `b ∉ kids a`.  This refines both directions of the
characterisation into one quantitative identity: attainment is the vanishing of a genuine defect, not the failure of an inequality.

It also shows that the "rank bound" and the "profile bound" are the same inequality: the right-hand side depends on the heights only
through the counts of levels below, so grouping pairs by height and grouping them by level size produce the identical number
(`sum_crossLevel_eq_profile_bound`).  That is worth stating, because it is the reason no separate rank-based bound exists to find.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The profile bound as a named function, so that statements about it read as equalities of invariants. -/
@[expose] public noncomputable def profileBound (t : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j)

public theorem profileBound_eq (t : ℕ) :
    profileBound t = ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j) := rfl

/-- **The defect**: pairs of closure members of different levels where the higher does not contain the lower. -/
@[expose] public noncomputable def codeNonEdges (t : ℕ) : ℕ :=
  (((closure t).product (closure t)).filter (fun p => H p.2 < H p.1 ∧ p.2 ∉ kids p.1)).card

/-- **The identity**: edges plus cross-level non-edges is the profile bound.  So the bound's slack is a count of omissions, not an
error term. -/
public theorem codeNonEdges_add_edgeSum (t : ℕ) :
    codeNonEdges t + edgeSum t = profileBound t := by
  have h1 : codeNonEdges t + edgeSum t
      = (closure t).sum (fun a => ((closure t).filter (fun b => H b < H a)).card) := by
    simpa [codeNonEdges, edgeSum] using card_crossPairs_add_edges t
  have h2 : (closure t).sum (fun a => ((closure t).filter (fun b => H b < H a)).card) = profileBound t := by
    rw [profileBound_eq, ← sum_levels_eq_profile_bound]
    exact Finset.sum_congr rfl (fun v _ => card_filter_height_lt t (H v))
  rw [h1, h2]

/-- The rank form and the profile form of the bound are the same number. -/
public theorem sum_crossLevel_eq_profile_bound (t : ℕ) :
    (closure t).sum (fun a => ((closure t).filter (fun b => H b < H a)).card) = profileBound t := by
  rw [profileBound_eq, ← sum_levels_eq_profile_bound]
  exact Finset.sum_congr rfl (fun v _ => card_filter_height_lt t (H v))

/-- Attainment of the bound **is** the vanishing of the defect. -/
public theorem edgeSum_eq_profileBound_iff (t : ℕ) :
    edgeSum t = profileBound t ↔ codeNonEdges t = 0 := by
  have h := codeNonEdges_add_edgeSum t
  constructor <;> intro h' <;> omega

/-- **The defect vanishes exactly at the numerals** — the characterisation of `VON-C-000378` restated as a statement about the
cross-level non-edge count, which is the same defect `crossNonEdges` measures on the set side in `VON-C-000137`'s split. -/
public theorem codeNonEdges_eq_zero_iff (t : ℕ) :
    codeNonEdges t = 0 ↔ ∃ n, t = numCode n := by
  rw [← edgeSum_eq_profileBound_iff, profileBound_eq, edgeSum_eq_profile_bound_iff]

/-- A member of the closure either contains a lower node or contributes a defect. -/
public theorem card_le_of_codeNonEdges_eq_zero {t : ℕ} (h : codeNonEdges t = 0) {a b : ℕ}
    (ha : a ∈ closure t) (hb : b ∈ closure t) (hH : H b < H a) : b ∈ kids a := by
  by_contra hcon
  have : 0 < codeNonEdges t := by
    rw [codeNonEdges]
    refine Finset.card_pos.mpr ⟨(a, b), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ⟨hH, hcon⟩⟩
  omega

end Von
