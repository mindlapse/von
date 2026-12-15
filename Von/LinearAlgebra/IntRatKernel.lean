module

public import Von.LinearAlgebra.MatrixEdgeCount
public import Von.LinearAlgebra.MatrixCast


universe u
set_option autoImplicit false

/-!
# Integral and rational dependence of the membership matrix

A `ℤ`-vector is killed by the membership matrix over `ℤ` iff its image is killed over `ℚ`.  This makes the integral kernel vectors of
`VON-C-000165` (coefficients bounded by 3) exactly the rational kernel evaluated at integer points.
-/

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

/-- **The integral kernel of the membership matrix is non-trivial.**  The indicator of the empty set — which no vertex contains — kills `A` over `ℤ`
exactly as it does over `ℚ`, and it is a genuine integer vector.  This is the integral companion of `memMatrixTC_mulVec_single_empty`, obtained from the
cast bridge rather than by repeating the argument over `ℤ`. -/
public theorem exists_int_kernel_vector_ne_zero :
    ∃ c : tcVerts x h → ℤ, c ≠ 0 ∧ (memMatrixTC x h ℤ).mulVec c = 0 := by
  classical
  haveI : Nonempty (tcVerts x h) := ⟨⟨x, ZFSet.self_mem_tc h⟩⟩
  have ha : (∅ : ZFSet.{u}) ∈ ZFSet.tc x h := empty_mem_tc h
  let c : tcVerts x h → ℤ := Pi.single ⟨∅, ha⟩ 1
  refine ⟨c, ?_, ?_⟩
  · intro hc
    have : c ⟨∅, ha⟩ = 0 := by rw [hc]; rfl
    simp [c] at this
  · have hcast : (fun i => ((c i : ℤ) : ℚ)) = Pi.single (⟨∅, ha⟩ : tcVerts x h) (1 : ℚ) := by
      funext i
      by_cases hi : i = ⟨∅, ha⟩
      · subst hi; simp [c]
      · simp [c, Pi.single_apply, hi]
    rw [mulVec_int_eq_zero_iff h, hcast]
    exact memMatrixTC_mulVec_single_empty h

end

end Von
