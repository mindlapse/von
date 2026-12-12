import Von.LinearAlgebra.MatrixEdgeCount
open Matrix

namespace Von

section
attribute [local instance] Classical.propDecidable Classical.decEq

#check @Fintype.card_le_one_iff

public theorem eq_of_card_level_le_one {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)
    (hc : Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} ≤ 1)
    {v w : tcVerts x h} (hv : ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u}))
    (hw : ZFSet.rank (w : ZFSet.{u}) = (r : Ordinal.{u})) : v = w := by
  classical
  rw [Nat.card_eq_fintype_card] at hc
  have hsub : (⟨v, hv⟩ : {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}) =
      ⟨w, hw⟩ := Fintype.card_le_one_iff.mp hc _ _
  exact congrArg Subtype.val hsub

end
end Von
