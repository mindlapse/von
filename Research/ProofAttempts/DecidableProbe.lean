import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe for : the entrywise reduction that avoids `Decidable`-instance mismatches.

Finding: the mismatch is NOT between `propDecidable (tcGraph x h a b)` and `Decidable (a ∈ u)` as previously recorded — elaboration fails
earlier, at the STATEMENT, because `DecidableEq ZFSet` is not a global instance, so `Decidable (↑a ∈ ↑b)` cannot be synthesised at all.
With `Classical.propDecidable` as a LOCAL instance the statement elaborates, and the two forms of the proposition then coincide because
`tcGraph_iff` is `Iff.rfl`. -/

namespace Von

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}}

/-- Entrywise form of the canonical membership matrix. -/
theorem memMatrixTC_apply (h : ZFSet.HF x) (a b : tcVerts x h) :
    memMatrixTC x h ℚ a b = if (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) then 1 else 0 := by
  by_cases hp : (a : ZFSet.{u}) ∈ (b : ZFSet.{u})
  · have hg : tcGraph x h a b := (tcGraph_iff h a b).mpr hp
    simp only [memMatrixTC, adjMatrix, hg, hp]
  · have hg : ¬ tcGraph x h a b := fun hc => hp ((tcGraph_iff h a b).mp hc)
    simp only [memMatrixTC, adjMatrix, hg, hp]

end Von
