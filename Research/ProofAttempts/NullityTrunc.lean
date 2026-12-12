import Von.LinearAlgebra.MatrixEdgeCount

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)

/-- **Nullity is unchanged by truncation** — the literal statement of `VON-C-000176`: the kernel of `A` and the kernel of the truncated map (rows of
rank `< r`, vectors supported at levels `≤ r`) have the same dimension. -/
public theorem finrank_ker_truncMulVec_eq
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → (v : ZFSet.{u}).rank = (s : Ordinal.{u}) →
      (w : ZFSet.{u}).rank = (s : Ordinal.{u}) → v = w) :
    Module.finrank ℚ (LinearMap.ker ((truncMulVec (x := x) h r).comp (vanishAbove x h r).subtype))
      = Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) := by
  classical
  set W : Submodule ℚ (tcVerts x h → ℚ) := vanishAbove x h r
  set psi : W →ₗ[ℚ] ({a : tcVerts x h // (a : ZFSet.{u}).rank < (r : Ordinal.{u})} → ℚ) :=
    (truncMulVec (x := x) h r).comp W.subtype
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
  rw [← hmap, Submodule.finrank_map_subtype_eq]

end

end Von
