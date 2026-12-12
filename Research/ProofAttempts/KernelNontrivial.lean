import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe for step 1: the kernel of the membership matrix is nontrivial. -/

namespace Von

open Classical

variable {x : ZFSet.{u}}

/-- **The kernel is nontrivial**: the empty set's indicator is a nonzero kernel vector. -/
public theorem ker_memMatrixTC_ne_bot (h : ZFSet.HF x) :
    LinearMap.ker (memMatrixTC x h ℚ).mulVecLin ≠ ⊥ := by
  classical
  refine Submodule.ne_bot_iff _ |>.mpr
    ⟨Pi.single (⟨∅, empty_mem_tc h⟩ : tcVerts x h) (1 : ℚ), ?_, ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact memMatrixTC_mulVec_single_empty h
  · intro hzero
    have hval := congrFun hzero (⟨∅, empty_mem_tc h⟩ : tcVerts x h)
    rw [Pi.single_eq_same, Pi.zero_apply] at hval
    exact one_ne_zero hval

end Von
