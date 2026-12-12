import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe for step 2a: rows of rank `≥ r` are vacuous on vectors vanishing above `r`. -/

namespace Von

variable {x : ZFSet.{u}}

/-- **Vacuous rows.**  If `c` vanishes above level `r`, then the constraint at any vertex of rank `≥ r` is automatically satisfied: every
vertex containing it has strictly greater rank, hence zero weight.  This is the lemma that lets the counting argument discard all rows of
rank `≥ r`, and with `support_rank_le_of_no_repeat_above` it pins the kernel of `A` to the kernel of a truncated matrix. -/
public theorem mulVec_eq_zero_of_rank_ge (h : ZFSet.HF x) (r : ℕ)
    {c : tcVerts x h → ℚ}
    (hc : ∀ v : tcVerts x h, (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) → c v = 0)
    {a : tcVerts x h} (ha : (r : Ordinal.{u}) ≤ ZFSet.rank (a : ZFSet.{u})) :
    (memMatrixTC x h ℚ).mulVec c a = 0 := by
  classical
  rw [memMatrixTC_mulVec_apply h c a]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hg : tcGraph x h a v
  · have hmem : (a : ZFSet.{u}) ∈ (v : ZFSet.{u}) := (tcGraph_iff h a v).mp hg
    have hlt : ZFSet.rank (a : ZFSet.{u}) < ZFSet.rank (v : ZFSet.{u}) := ZFSet.rank_lt_of_mem hmem
    rw [if_pos hg, hc v (lt_of_le_of_lt ha hlt)]
  · rw [if_neg hg]

end Von
