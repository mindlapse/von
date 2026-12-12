import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe for : the truncation identity, coordinatewise. -/

namespace Von

variable {x : ZFSet.{u}}

/-- **Truncation identity, coordinatewise form.**  When no level above `r` is repeated, a vector is a kernel vector of `A` exactly when it
vanishes above level `r` and satisfies the constraints at vertices of rank `< r`.  This is `VON-C-000176` in Lean form without any
`submatrix` bookkeeping: the kernel of the whole matrix is determined by the rows below level `r` together with the vanishing condition. -/
public theorem mulVec_eq_zero_iff_truncated (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w)
    {c : tcVerts x h → ℚ} :
    (memMatrixTC x h ℚ).mulVec c = 0 ↔
      (∀ v : tcVerts x h, (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) → c v = 0) ∧
      (∀ a : tcVerts x h, ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u}) →
        (memMatrixTC x h ℚ).mulVec c a = 0) := by
  classical
  constructor
  · intro hc0
    refine ⟨?_, fun a _ => by rw [hc0]; rfl⟩
    intro v hv
    by_contra hne
    exact absurd (support_rank_le_of_no_repeat_above h r hrep hc0 hne) (not_le.mpr hv)
  · rintro ⟨hvanish, hlow⟩
    funext a
    by_cases ha : ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})
    · exact hlow a ha
    · simp only [not_lt] at ha
      exact mulVec_eq_zero_of_rank_ge h r hvanish ha

end Von
