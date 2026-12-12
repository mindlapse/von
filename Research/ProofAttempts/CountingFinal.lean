import Von.LinearAlgebra.MatrixEdgeCount

namespace Von
open Classical
variable {x : ZFSet.{u}}

theorem card_lt_add_card_eq {h : ZFSet.HF x} (r : ℕ) :
    Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})}
      + Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} := by
  classical
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (f :=
    { toFun := fun s => match s with
        | Sum.inl a => ⟨a.1, le_of_lt a.2⟩
        | Sum.inr b => ⟨b.1, le_of_eq b.2⟩
      invFun := fun v => if h : (v.1 : ZFSet.{u}).rank < (r : Ordinal.{u}) then Sum.inl ⟨v.1, h⟩
                        else Sum.inr ⟨v.1, le_antisymm v.2 (not_lt.mp h)⟩
      left_inv := by
        intro s
        rcases s with a | b
        · simp [a.2]
        · have h1 : ¬ ((b.1 : ZFSet.{u}).rank < (r : Ordinal.{u})) := by
            rw [b.2]; exact not_lt.mpr le_rfl
          simp [h1]
      right_inv := by
        intro v
        by_cases h : (v.1 : ZFSet.{u}).rank < (r : Ordinal.{u})
        · simp [h]
        · have h2 : (v.1 : ZFSet.{u}).rank = (r : Ordinal.{u}) := le_antisymm v.2 (not_lt.mp h)
          simp [h, h2] })

/-- **Counting bound, assembled**: with no repeated level above `r`, `|level r| ≤ nullity(A)`. -/
public theorem card_level_le_finrank_ker (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w) :
    Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}
      ≤ Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) := by
  classical
  let f : ↥(vanishAbove x h r) →ₗ[ℚ]
      ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ) :=
    (Tlow x h r).comp (vanishAbove x h r).subtype
  have hfib : Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin)
      = Module.finrank ℚ (LinearMap.ker f) := by
    rw [ker_eq_inf h r hrep, LinearMap.ker_comp]
    refine LinearEquiv.finrank_eq ?_
    exact { toFun := fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩,
            invFun := fun c => ⟨c.1.1, c.1.2, c.2⟩,
            left_inv := fun c => rfl,
            right_inv := fun c => rfl,
            map_add' := fun a b => rfl,
            map_smul' := fun k a => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hW := finrank_vanishAbove h r
  have hcod : Module.finrank ℚ
      ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ)
      = Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} :=
    Module.finrank_fintype_fun_eq_card ℚ
  have hrle : Module.finrank ℚ (LinearMap.range f)
      ≤ Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} := by
    have hmono : Module.finrank ℚ (LinearMap.range f)
        ≤ Module.finrank ℚ (⊤ : Submodule ℚ
            ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ)) :=
      Submodule.finrank_mono le_top
    rw [finrank_top, hcod] at hmono
    exact hmono
  have hsplit := card_lt_add_card_eq (h := h) r
  rw [hfib]
  omega

end Von