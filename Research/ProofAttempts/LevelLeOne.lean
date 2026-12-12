import Von.LinearAlgebra.MatrixEdgeCount

open Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x)

/-- **Injectivity of rank bounds every level by one.**  The counting bound (`card_level_le_finrank_ker`) and the nullity-one theorem
(`finrank_ker_memMatrixTC_eq_one`) compose to give `|L_r| ≤ nullity A = 1` — the argument used informally since `VON-C-000187`, now a theorem. -/
public theorem card_level_le_one_of_inj
    (hinj : ∀ v w : tcVerts x h, (v : ZFSet.{u}).rank = (w : ZFSet.{u}).rank → v = w) (r : ℕ) :
    Nat.card {v : tcVerts x h // (v : ZFSet.{u}).rank = (r : Ordinal.{u})} ≤ 1 := by
  classical
  have hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → (v : ZFSet.{u}).rank = (s : Ordinal.{u}) →
      (w : ZFSet.{u}).rank = (s : Ordinal.{u}) → v = w := by
    intro v w s _ hv hw
    exact hinj v w (hv.trans hw.symm)
  have h1 := card_level_le_finrank_ker h r hrep
  have h2 := finrank_ker_memMatrixTC_eq_one h hinj
  rw [h2] at h1
  rwa [Nat.card_eq_fintype_card]

end

end Von