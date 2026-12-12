import Von.LinearAlgebra.MatrixEdgeCount

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)

/-- The **truncated multiplication map**: `c ↦ (A *ᵥ c)` read only at the rows of rank `< r`. -/
public noncomputable def truncMulVec :
    (tcVerts x h → ℚ) →ₗ[ℚ] ({a : tcVerts x h // (a : ZFSet.{u}).rank < (r : Ordinal.{u})} → ℚ) where
  toFun c a := (memMatrixTC x h ℚ).mulVec c a.1
  map_add' c d := by ext a; simp [Matrix.mulVec_add]
  map_smul' k c := by ext a; simp [Matrix.mulVec_smul]

/-- **Kernel decomposition, step 1 of the counting-bound assembly.** Under "no repeated level above `r`", a vector is killed by `A`
exactly when it is supported below level `r` and its truncated image vanishes. -/
public theorem ker_eq_vanishAbove_inf_ker_truncMulVec
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → (v : ZFSet.{u}).rank = (s : Ordinal.{u}) →
      (w : ZFSet.{u}).rank = (s : Ordinal.{u}) → v = w) :
    LinearMap.ker (memMatrixTC x h ℚ).mulVecLin
      = vanishAbove x h r ⊓ LinearMap.ker (truncMulVec (x := x) h r) := by
  classical
  refine le_antisymm ?_ ?_
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    refine Submodule.mem_inf.mpr ⟨ker_le_vanishAbove h r hrep hc, ?_⟩
    rw [LinearMap.mem_ker]
    ext a
    exact congrFun hc a.1
  · intro c hc
    obtain ⟨hcW, hcK⟩ := Submodule.mem_inf.mp hc
    rw [LinearMap.mem_ker] at hcK ⊢
    funext a
    by_cases hlt : (a : ZFSet.{u}).rank < (r : Ordinal.{u})
    · exact congrFun hcK ⟨a, hlt⟩
    · refine mulVec_eq_zero_of_rank_ge h r ?_ (not_lt.mp hlt)
      intro v hv
      exact hcW v hv

end

end Von