-- DOES NOT COMPILE? (VON-C-000220) — probe-first attempt per VON-C-000219's recipe
import Von.LinearAlgebra.MatrixEdgeCount

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x)

/-- **Integral and rational dependence coincide for the membership matrix.** -/
public theorem mulVec_int_eq_zero_iff {c : tcVerts x h → ℤ} :
    (memMatrixTC x h ℤ).mulVec c = 0 ↔
      (memMatrixTC x h ℚ).mulVec (fun i => ((c i : ℤ) : ℚ)) = 0 := by
  classical
  have hcast : (fun i => (((memMatrixTC x h ℤ).mulVec c i : ℤ) : ℚ))
      = (memMatrixTC x h ℚ).mulVec (fun i => ((c i : ℤ) : ℚ)) := by
    funext i
    simp only [Matrix.mulVec_apply, dotProduct, Pi.zero_apply]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp only
    rw [memMatrixTC_apply_gen (R := ℤ), memMatrixTC_apply_gen (R := ℚ)]
    by_cases hmem : ((i : ZFSet.{u}) ∈ (j : ZFSet.{u})) <;> simp [hmem]
  constructor
  · intro hc
    rw [← hcast, hc]
    funext i
    simp
  · intro hc
    have h2 : (fun i => (((memMatrixTC x h ℤ).mulVec c i : ℤ) : ℚ)) = 0 := by rw [hcast, hc]
    funext i
    have hi := congrFun h2 i
    simpa using hi

end

end Von