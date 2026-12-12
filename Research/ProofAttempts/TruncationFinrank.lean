import Von.LinearAlgebra.MatrixEdgeCount

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)

/-- **The truncation identity, in finrank form.** Under "no repeated level above `r`", the nullity of `A` plus the rank of the
truncated multiplication map on the low part equals the dimension of that low part:

    finrank (ker A) + finrank (range of (A·) restricted to levels ≤ r, read at levels < r) = #{v // rank v ≤ r}

This is the Lean content of the truncation theorem: the kernel of `A` is accounted for entirely inside the levels `≤ r`. -/
public theorem finrank_ker_add_finrank_range_truncMulVec
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → (v : ZFSet.{u}).rank = (s : Ordinal.{u}) →
      (w : ZFSet.{u}).rank = (s : Ordinal.{u}) → v = w) :
    Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin)
        + Module.finrank ℚ (((truncMulVec (x := x) h r).comp (vanishAbove x h r).subtype).range)
      = Module.finrank ℚ (vanishAbove x h r) := by
  classical
  set W : Submodule ℚ (tcVerts x h → ℚ) := vanishAbove x h r
  set psi : W →ₗ[ℚ] ({a : tcVerts x h // (a : ZFSet.{u}).rank < (r : Ordinal.{u})} → ℚ) :=
    (truncMulVec (x := x) h r).comp W.subtype
  have hrn : Module.finrank ℚ ↥psi.range + Module.finrank ℚ ↥psi.ker = Module.finrank ℚ ↥W :=
    LinearMap.finrank_range_add_finrank_ker psi
  have hmap : Submodule.map W.subtype (LinearMap.ker psi) = LinearMap.ker (memMatrixTC x h ℚ).mulVecLin := by
    rw [ker_eq_vanishAbove_inf_ker_truncMulVec h r hrep]
    ext c
    constructor
    · intro hc
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc
      exact Submodule.mem_inf.mpr ⟨w.2, hw⟩
    · intro hc
      obtain ⟨hcW, hcK⟩ := Submodule.mem_inf.mp hc
      exact Submodule.mem_map.mpr ⟨⟨c, hcW⟩, hcK, rfl⟩
  have hfk : Module.finrank ℚ ↥psi.ker
      = Module.finrank ℚ ↥(LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  rw [← hfk, add_comm]
  exact hrn

end

end Von
