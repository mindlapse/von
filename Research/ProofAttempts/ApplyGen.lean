import Von.LinearAlgebra.MatrixEdgeCount

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

/-- **The membership entry, over an arbitrary `0/1`-valued coefficient type.**  The `ℚ` in the original statement was notation: `adjMatrix` needs only
`[Zero R] [One R]`.  The local classical instances above are what make the *statement* elaborate — `adjMatrix` wants `[DecidableRel (tcGraph x h)]`,
which is not synthesised at a statement position without them (`VON-C-000178`). -/
public theorem memMatrixTC_apply_gen {x : ZFSet.{u}} (h : ZFSet.HF x) {R : Type*} [Semiring R]
    (a b : tcVerts x h) :
    memMatrixTC x h R a b = if (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) then 1 else 0 := by
  classical
  by_cases hp : (a : ZFSet.{u}) ∈ (b : ZFSet.{u})
  · have hg : tcGraph x h a b := (tcGraph_iff h a b).mpr hp
    simp only [memMatrixTC, adjMatrix, hg, hp]
  · have hg : ¬ tcGraph x h a b := fun hc => hp ((tcGraph_iff h a b).mp hc)
    simp only [memMatrixTC, adjMatrix, hg, hp]

end

end Von