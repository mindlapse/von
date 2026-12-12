import Von.LinearAlgebra.MatrixEdgeCount
import Von.LinearAlgebra.MatrixCast

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x)

/-- The `ℤ` and `ℚ` membership entries agree under the cast. -/
public theorem memMatrixTC_apply_int_cast (a b : tcVerts x h) :
    (memMatrixTC x h ℚ) a b = ((memMatrixTC x h ℤ) a b : ℚ) := by
  rw [memMatrixTC_apply_gen (R := ℚ), memMatrixTC_apply_gen (R := ℤ)]
  by_cases hp : ((a : ZFSet.{u}) ∈ (b : ZFSet.{u})) <;> simp [hp]

/-- **The membership matrix over `ℚ` is the cast of the one over `ℤ`.** -/
public theorem memMatrixTC_eq_int_cast :
    (memMatrixTC x h ℚ) = (memMatrixTC x h ℤ).map (fun z => (z : ℚ)) := by
  ext i j
  exact memMatrixTC_apply_int_cast h i j

/-- **Integral and rational dependence coincide** for the membership matrix. -/
public theorem mulVec_int_eq_zero_iff {c : tcVerts x h → ℤ} :
    (memMatrixTC x h ℤ).mulVec c = 0 ↔
      (memMatrixTC x h ℚ).mulVec (fun i => ((c i : ℤ) : ℚ)) = 0 := by
  have hmat := memMatrixTC_eq_int_cast h
  rw [hmat, map_mulVec_intCast]
  constructor <;> intro hc
  · funext i
    have hi : ((memMatrixTC x h ℤ).mulVec c i : ℚ) = 0 := by simpa using congrFun hc i
    simpa using Int.cast_eq_zero.mp hi
  · funext i
    have hi : ((memMatrixTC x h ℤ).mulVec c i : ℚ) = 0 := by simpa using congrFun hc i
    simpa using Int.cast_eq_zero.mp hi

end

end Von