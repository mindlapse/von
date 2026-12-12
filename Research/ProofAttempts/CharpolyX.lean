import Von.LinearAlgebra.MatrixEdgeCount

open Polynomial Matrix

namespace Von

section

attribute [local instance] Classical.propDecidable Classical.decEq

/-- **The characteristic polynomial of the membership matrix is `X ^ width`.**  The matrix is nilpotent (`memMatrixTC_pow_eq_zero`), and a nilpotent
matrix's characteristic polynomial differs from `X ^ card` by a nilpotent polynomial, hence — the polynomial ring being reduced — by nothing. -/
public theorem charpoly_memMatrixTC_eq_X_pow {x : ZFSet.{u}} (h : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.rank x ≤ (k : Ordinal.{u})) :
    (memMatrixTC x h ℚ).charpoly = Polynomial.X ^ Fintype.card (tcVerts x h) := by
  have hnil : IsNilpotent (memMatrixTC x h ℚ) := ⟨k + 1, memMatrixTC_pow_eq_zero (x := x) (h := h) hk ℚ⟩
  have hd := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
  exact sub_eq_zero.mp hd.eq_zero

end

end Von