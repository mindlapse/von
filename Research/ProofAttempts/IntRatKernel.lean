-- DOES NOT COMPILE (VON-C-000219).  Kept as the record of where name-guessing failed: `rw [Matrix.mulVec, dotProduct]` does not match this build's
-- unfolding names.  Next attempt: probe `Matrix.mulVec_apply` and prefer `simp only [...]` over `rw` of unfoldings.
import Von.LinearAlgebra.MatrixEdgeCount

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x)

/-- **Integral and rational dependence coincide for the membership matrix.**  A `ℤ`-vector is killed by `A` over `ℤ` iff its image is killed by `A`
over `ℚ`.  This is what lets the kernel-lattice statements of `VON-C-000165` (coefficients bounded by 3) be read as statements about the rational
kernel: every rational kernel vector with integer coordinates is an integral kernel vector. -/
public theorem mulVec_int_eq_zero_iff {c : tcVerts x h → ℤ} :
    (memMatrixTC x h ℤ).mulVec c = 0 ↔
      (memMatrixTC x h ℚ).mulVec (fun i => ((c i : ℤ) : ℚ)) = 0 := by
  classical
  constructor
  · intro hc
    funext i
    have hi : (memMatrixTC x h ℤ).mulVec c i = 0 := congrFun hc i
    rw [Matrix.mulVec, dotProduct] at hi ⊢
    simp only [Pi.zero_apply] at hi ⊢
    rw [← hi, map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [memMatrixTC_apply_gen, memMatrixTC_apply_gen]
    split <;> split <;> simp
  · intro hc
    funext i
    have hi : (memMatrixTC x h ℚ).mulVec (fun i => ((c i : ℤ) : ℚ)) i = 0 := congrFun hc i
    rw [Matrix.mulVec, dotProduct] at hi ⊢
    simp only [Pi.zero_apply] at hi ⊢
    have hcast : ((∑ j, memMatrixTC x h ℤ i j * c j : ℤ) : ℚ)
        = ∑ j, (memMatrixTC x h ℚ i j * ((c j : ℤ) : ℚ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [memMatrixTC_apply_gen, memMatrixTC_apply_gen]
      split <;> split <;> simp
    rw [← hcast, hi]
    simp

end

end Von