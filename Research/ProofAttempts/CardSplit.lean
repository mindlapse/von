import Von.LinearAlgebra.MatrixEdgeCount

namespace Von
open Classical
variable {x : ZFSet.{u}}

theorem card_lt_add_card_eq {h : ZFSet.HF x} (r : ℕ) :
    Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})}
      + Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} := by
  classical
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (f :=
    { toFun := fun s => match s with
        | Sum.inl a => ⟨a.1, le_of_lt a.2⟩
        | Sum.inr b => ⟨b.1, le_of_eq b.2⟩
      invFun := fun v => if h : (v.1 : ZFSet.{u}).rank < (r : Ordinal.{u}) then Sum.inl ⟨v.1, h⟩
                        else Sum.inr ⟨v.1, le_antisymm v.2 (not_lt.mp h)⟩
      left_inv := by
        intro s
        rcases s with a | b
        · simp [a.2]
        · have h1 : ¬ ((b.1 : ZFSet.{u}).rank < (r : Ordinal.{u})) := by
            rw [b.2]; exact not_lt.mpr le_rfl
          simp [h1]
      right_inv := by
        intro v
        by_cases h : (v.1 : ZFSet.{u}).rank < (r : Ordinal.{u})
        · simp [h]
        · have h2 : (v.1 : ZFSet.{u}).rank = (r : Ordinal.{u}) := le_antisymm v.2 (not_lt.mp h)
          simp [h, h2] })

end Von