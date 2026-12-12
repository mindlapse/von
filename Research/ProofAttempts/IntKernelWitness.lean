import Von.LinearAlgebra.IntRatKernel

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x)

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