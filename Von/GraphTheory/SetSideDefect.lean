/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.DefectTransport


universe u
set_option autoImplicit false

/-!
# The defect and the profile, on sets

`VON-C-000382` transported the defect across the bridge. Two corollaries make the arc readable from the set side alone:

* `2 * edgeCount x + |crossNonEdges x| = 2 * profileBound (enc x)` — the set layer's edge count plus its defect is a function of the level
  profile, with no division by two needed (the factor is cleared instead);
* `profile (enc x) h = #{v ∈ tc x : rank v = h}` — the code layer's level fibre *is* the set layer's rank fibre, so the profile is a
  set-theoretic invariant (a rank profile), not an artefact of the encoding. This is the last piece of `VON-P-009`'s profile that was
  stated only in the code representation.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- **The set-side identity**: edge count plus defect is twice the profile bound. No division, so no parity side condition. -/
public theorem two_mul_edgeCount_add_crossNonEdges {x : ZFSet.{u}} (hx : ZFSet.HF x) :
    2 * ZFSet.edgeCount x hx + (crossNonEdges x hx).card = 2 * profileBound (enc x hx) := by
  have h1 := codeNonEdges_add_edgeSum (enc x hx)
  have h2 := two_mul_codeNonEdges_enc hx
  have h3 := edgeSum_enc (x := x) hx
  omega

/-- **The profile is a rank profile.**  A code's level fibre is the set's rank fibre. -/
public theorem profile_enc {x : ZFSet.{u}} (hx : ZFSet.HF x) (h : ℕ) :
    profile (enc x hx) h
      = ((ZFSet.tc x hx).filter (fun v => ZFSet.rank v = (h : Ordinal.{u}))).card := by
  classical
  rw [profile_eq, closure_enc_eq_image, Finset.filter_image]
  rw [Finset.card_image_of_injOn
    (s := (ZFSet.tc x hx).attach.filter
      (fun a => H (enc a.1 (ZFSet.HF.of_mem_tc hx a.2)) = h))
    (fun a _ b _ hab => Subtype.ext (enc_injective _ _ hab))]
  refine Finset.card_bij (fun (a : {v : ZFSet.{u} // v ∈ ZFSet.tc x hx}) _ => a.1) ?_ ?_ ?_
  · intro a ha
    obtain ⟨-, hH⟩ := Finset.mem_filter.mp ha
    have haHF : ZFSet.HF a.1 := ZFSet.HF.of_mem_tc hx a.2
    obtain ⟨ra, hra⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega haHF)
    have := height_enc_of_rank haHF hra
    rw [this] at hH
    refine Finset.mem_filter.mpr ⟨a.2, ?_⟩
    rw [hra, hH]
  · intro a₁ _ a₂ _ heq
    exact Subtype.ext heq
  · intro v hv
    obtain ⟨hvtc, hrank⟩ := Finset.mem_filter.mp hv
    have hvHF : ZFSet.HF v := ZFSet.HF.of_mem_tc hx hvtc
    obtain ⟨rv, hrv⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega hvHF)
    have hHv : H (enc v (ZFSet.HF.of_mem_tc hx hvtc)) = rv := height_enc_of_rank hvHF hrv
    refine ⟨⟨v, hvtc⟩, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    rw [hHv]
    have hcast : (rv : Ordinal.{u}) = (h : Ordinal.{u}) := by rw [← hrv]; exact hrank
    exact_mod_cast hcast

end Von
