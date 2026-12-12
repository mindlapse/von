import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe for : under rank-injectivity the kernel is exactly one-dimensional. -/

namespace Von

variable {x : ZFSet.{u}}

/-- **The kernel is one-dimensional when no rank repeats.** -/
public theorem finrank_ker_memMatrixTC_eq_one (h : ZFSet.HF x)
    (hinj : ∀ v w : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) = ZFSet.rank (w : ZFSet.{u}) → v = w) :
    Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) = 1 := by
  classical
  set i0 : tcVerts x h := ⟨∅, empty_mem_tc h⟩ with hi0
  set e : tcVerts x h → ℚ := Pi.single i0 (1 : ℚ) with he
  have hek : e ∈ LinearMap.ker (memMatrixTC x h ℚ).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, he, hi0]
    exact memMatrixTC_mulVec_single_empty h
  have hne : e ≠ 0 := by
    intro hz
    have := congrFun hz i0
    rw [he, Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  have hle : LinearMap.ker (memMatrixTC x h ℚ).mulVecLin ≤ Submodule.span ℚ {e} := by
    intro c hc
    have hc0 : (memMatrixTC x h ℚ).mulVec c = 0 := by
      have := LinearMap.mem_ker.mp hc
      rwa [Matrix.mulVecLin_apply] at this
    rw [Submodule.mem_span_singleton]
    refine ⟨c i0, ?_⟩
    funext v
    by_cases hv : v = i0
    · subst hv
      simp only [he, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · have hzero : c v = 0 := by
        by_contra hne'
        have hr := support_rank_zero_of_inj h hinj hc0 hne'
        have hveq : v = i0 := by
          refine Subtype.ext ?_
          rw [hi0]
          exact eq_empty_of_rank_eq_zero hr
        exact hv hveq
      simp only [he, Pi.smul_apply, Pi.single_eq_of_ne hv, smul_eq_mul, mul_zero, hzero]
  have hge : Submodule.span ℚ {e} ≤ LinearMap.ker (memMatrixTC x h ℚ).mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact hek
  rw [le_antisymm hle hge, finrank_span_singleton]
  exact hne

end Von
