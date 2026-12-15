/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.HeightRank
public import Von.GraphTheory.ProfileSlack
public import Von.SetTheory.VNumCharacterisation


universe u
set_option autoImplicit false

/-!
# Transporting the defect to sets

`VON-C-000379` proves in the code layer that the profile bound's slack is the cross-level non-edge count:
`codeNonEdges t + E(t) = profileBound t`. The set side (`VON-C-000137`) counts the same defect as `ZFSet.crossNonEdges`, a *symmetric*
pair set (both orientations), so the transport is

    2 * codeNonEdges (enc x hx) = (crossNonEdges x hx).card.

The ingredients are all in place: `height_enc_of_rank` (codes' levels are sets' ranks), `mem_kids_enc` (children are members),
`filter_crossNonEdges_rank_lt` (the oriented half of the set-side defect) and `card_crossNonEdges_eq_two_mul` (its symmetry).
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- Membership of a code among a code's children is membership of the set in the set. -/
public theorem enc_mem_kids_enc_iff {x : ZFSet.{u}} (hx : ZFSet.HF x) {y : ZFSet.{u}} (hy : ZFSet.HF y) :
    enc y hy ∈ kids (enc x hx) ↔ y ∈ x := by
  rw [mem_kids_enc]
  constructor
  · rintro ⟨z, hz, hz', he⟩
    rwa [enc_injective hz' hy he] at hz
  · intro hyx
    exact ⟨y, hyx, hy, rfl⟩

/-- The code defect as a sum of per-node omissions, with the *higher* node as the outer index. -/
public theorem codeNonEdges_eq_sum (t : ℕ) :
    codeNonEdges t
      = (closure t).sum (fun a => ((closure t).filter (fun b => H b < H a ∧ b ∉ kids a)).card) := by
  rw [codeNonEdges, ← Finset.sum_card_filter_eq_card_filter_product (s := closure t)
    (r := fun a b => H b < H a ∧ b ∉ kids a)]

/-- The same sum with the *lower* node as the outer index — the orientation the set side counts. -/
public theorem codeNonEdges_eq_sum_low (t : ℕ) :
    codeNonEdges t
      = (closure t).sum (fun a => ((closure t).filter (fun b => H a < H b ∧ a ∉ kids b)).card) := by
  rw [codeNonEdges_eq_sum,
    Finset.sum_card_filter_eq_card_filter_product (s := closure t) (r := fun a b => H b < H a ∧ b ∉ kids a),
    Finset.sum_card_filter_eq_card_filter_product (s := closure t) (r := fun a b => H a < H b ∧ a ∉ kids b)]
  refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hprod, hcond⟩ := Finset.mem_filter.mp hp
    have hsw : Prod.swap p ∈ (closure t).product (closure t) :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hprod).2, (Finset.mem_product.mp hprod).1⟩
    exact Finset.mem_filter.mpr ⟨hsw, by simpa [Prod.swap] using hcond⟩
  · intro p₁ _ p₂ _ h
    have := congrArg Prod.swap h
    simpa [Prod.swap_swap] using this
  · intro q hq
    refine ⟨Prod.swap q, ?_, by simp⟩
    obtain ⟨hprod, hcond⟩ := Finset.mem_filter.mp hq
    have hsw : Prod.swap q ∈ (closure t).product (closure t) :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hprod).2, (Finset.mem_product.mp hprod).1⟩
    exact Finset.mem_filter.mpr ⟨hsw, by simpa [Prod.swap] using hcond⟩

/-- **The set-side defect is twice the code-side one.** -/
public theorem two_mul_codeNonEdges_enc {x : ZFSet.{u}} (hx : ZFSet.HF x) :
    2 * codeNonEdges (enc x hx) = (crossNonEdges x hx).card := by
  classical
  -- (1) the set side, as an oriented pair count and then a sum
  have hset : (crossNonEdges x hx).card
      = 2 * ((ZFSet.tc x hx).sum
          (fun a => ((ZFSet.tc x hx).filter (fun b => ZFSet.rank a < ZFSet.rank b ∧ a ∉ b)).card)) := by
    rw [card_crossNonEdges_eq_two_mul hx, filter_crossNonEdges_rank_lt hx]
    have hprod : (ZFSet.tc x hx ×ˢ ZFSet.tc x hx) = (ZFSet.tc x hx).product (ZFSet.tc x hx) := rfl
    rw [hprod, ← Finset.sum_card_filter_eq_card_filter_product (s := ZFSet.tc x hx)
      (r := fun a b => ZFSet.rank a < ZFSet.rank b ∧ a ∉ b)]
  -- (2) the code side, same orientation
  have hcode : codeNonEdges (enc x hx)
      = (closure (enc x hx)).sum
          (fun a => ((closure (enc x hx)).filter (fun b => H a < H b ∧ a ∉ kids b)).card) :=
    codeNonEdges_eq_sum_low _
  -- (3) the sums agree, termwise, along the encoding
  have hsum : (ZFSet.tc x hx).sum
        (fun a => ((ZFSet.tc x hx).filter (fun b => ZFSet.rank a < ZFSet.rank b ∧ a ∉ b)).card)
      = (closure (enc x hx)).sum
          (fun a => ((closure (enc x hx)).filter (fun b => H a < H b ∧ a ∉ kids b)).card) := by
    rw [← Finset.sum_attach (f := fun a => ((ZFSet.tc x hx).filter
      (fun b => ZFSet.rank a < ZFSet.rank b ∧ a ∉ b)).card)]
    rw [closure_enc_eq_image]
    have hinj : Set.InjOn (fun v : {v : ZFSet.{u} // v ∈ ZFSet.tc x hx} =>
        enc v.1 (ZFSet.HF.of_mem_tc hx v.2)) ↑(ZFSet.tc x hx).attach :=
      fun a _ b _ hab => Subtype.ext (enc_injective _ _ hab)
    have himg : (∑ c ∈ (ZFSet.tc x hx).attach.image (fun v => enc v.1 (ZFSet.HF.of_mem_tc hx v.2)),
          (((ZFSet.tc x hx).attach.image (fun v => enc v.1 (ZFSet.HF.of_mem_tc hx v.2))).filter
            (fun b => H c < H b ∧ c ∉ kids b)).card)
        = ∑ a ∈ (ZFSet.tc x hx).attach,
          (((ZFSet.tc x hx).attach.image (fun v => enc v.1 (ZFSet.HF.of_mem_tc hx v.2))).filter
            (fun b => H (enc a.1 (ZFSet.HF.of_mem_tc hx a.2)) < H b
              ∧ enc a.1 (ZFSet.HF.of_mem_tc hx a.2) ∉ kids b)).card :=
      Finset.sum_image hinj
    rw [himg]
    refine Finset.sum_congr rfl (fun (a : {v : ZFSet.{u} // v ∈ ZFSet.tc x hx}) _ => ?_)
    · -- termwise: a card bijection along `enc`
      have haHF : ZFSet.HF a.1 := ZFSet.HF.of_mem_tc hx a.2
      obtain ⟨ra, hra⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega haHF)
      have hHa : H (enc a.1 (ZFSet.HF.of_mem_tc hx a.2)) = ra := height_enc_of_rank haHF hra
      refine Finset.card_bij
        (fun (b : ZFSet.{u}) (hb : b ∈ (ZFSet.tc x hx).filter
            (fun b => ZFSet.rank a.1 < ZFSet.rank b ∧ a.1 ∉ b)) =>
          enc b (ZFSet.HF.of_mem_tc hx (Finset.mem_filter.mp hb).1)) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbtc, hrank, hnotmem⟩ := Finset.mem_filter.mp hb
        have hbHF : ZFSet.HF b := ZFSet.HF.of_mem_tc hx hbtc
        obtain ⟨rb, hrb⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega hbHF)
        have hHb : H (enc b (ZFSet.HF.of_mem_tc hx hbtc)) = rb := height_enc_of_rank hbHF hrb
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · exact Finset.mem_image.mpr
            ⟨⟨b, hbtc⟩, Finset.mem_attach _ _, enc_proof_irrel _ _⟩
        · rw [hHa, hHb]
          have : (ra : Ordinal.{u}) < (rb : Ordinal.{u}) := by rw [← hra, ← hrb]; exact hrank
          exact_mod_cast this
        · rw [enc_mem_kids_enc_iff (x := b) hbHF haHF]
          exact hnotmem
      · intro b₁ hb₁ b₂ hb₂ he
        exact enc_injective _ _ he
      · intro c hc
        obtain ⟨hcl, hlt, hnotmem⟩ := Finset.mem_filter.mp hc
        obtain ⟨⟨b, hbtc⟩, -, hbc⟩ := Finset.mem_image.mp hcl
        obtain ⟨rb, hrb⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega (ZFSet.HF.of_mem_tc hx hbtc))
        have hHb : H (enc b (ZFSet.HF.of_mem_tc hx hbtc)) = rb := height_enc_of_rank _ hrb
        refine ⟨b, Finset.mem_filter.mpr ⟨hbtc, ?_, ?_⟩, ?_⟩
        · rw [← hbc, hHa, hHb] at hlt
          have : (ra : Ordinal.{u}) < (rb : Ordinal.{u}) := by exact_mod_cast hlt
          rw [hra, hrb]
          exact this
        · intro hmem
          exact hnotmem (hbc ▸ (enc_mem_kids_enc_iff (x := b) (ZFSet.HF.of_mem_tc hx hbtc)
            (ZFSet.HF.of_mem_tc hx a.2)).mpr hmem)
        · exact hbc
  rw [hset, hcode, hsum]

end Von
