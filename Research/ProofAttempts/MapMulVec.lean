import Von.LinearAlgebra.MatrixEdgeCount

open Matrix

namespace Von

/-- Casting a matrix and a vector commutes with `mulVec`: `(M.map (↑·)) *ᵥ (↑· ∘ v) = ↑· ∘ (M *ᵥ v)`.  Mathlib has no `Matrix.map_mulVec`, so this
is the bridge `VON-C-000219` needs. -/
public theorem map_mulVec_intCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (v : ι → ℤ) :
    (M.map (fun x => (x : ℚ))) *ᵥ (fun i => ((v i : ℤ) : ℚ))
      = fun i => (((M *ᵥ v) i : ℤ) : ℚ) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.map, Int.cast_sum, Int.cast_mul]
  simp only [Matrix.of_apply, Matrix.row]

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x)

/-- **Integral and rational dependence coincide for the membership matrix.**  A `ℤ`-vector is killed by `A` over `ℤ` iff its image is killed over `ℚ` —
so the integral kernel vectors of `VON-C-000165` (coefficients ≤ 3) are exactly the rational kernel evaluated at integer points. -/
public theorem mulVec_int_eq_zero_iff {c : tcVerts x h → ℤ} :
    (memMatrixTC x h ℤ).mulVec c = 0 ↔
      (memMatrixTC x h ℚ).mulVec (fun i => ((c i : ℤ) : ℚ)) = 0 := by
  classical
  have hmat : (memMatrixTC x h ℚ) = (memMatrixTC x h ℤ).map (fun x => (x : ℚ)) := by
    ext i j
    simp only [Matrix.map]
    rw [memMatrixTC_apply_gen (R := ℚ), memMatrixTC_apply_gen (R := ℤ)]
    by_cases hp : ((i : ZFSet.{u}) ∈ (j : ZFSet.{u})) <;> simp [hp]
  rw [hmat, map_mulVec_intCast]
  constructor
  · intro hc
    funext i
    have hi : ((memMatrixTC x h ℤ).mulVec c i : ℚ) = 0 := by simpa using congrFun hc i
    exact Int.cast_eq_zero.mp hi
  · intro hc
    rw [hc]
    funext i
    simp

end

end Von