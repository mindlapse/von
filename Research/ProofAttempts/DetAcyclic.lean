import Von.LinearAlgebra.MatrixEdgeCount

/-! **Acyclic support plus vanishing diagonal forces zero determinant.** -/

namespace Von

open Matrix

/-- **Principal minors of an acyclic relation vanish.**  If `M i j ≠ 0` strictly increases a rank `r` with values in a linear order, and the diagonal of `M` is zero, then
`M.det = 0`.

This is the sharp form of the principal-minor statement (`VON-C-000196`, `VON-C-000203`): it is not that principal minors are unimodular, but that they
are **identically zero** from size 2 onward.  The mechanism: in `det = ∑ σ, sign σ • ∏ i, M (σ i) i`, a non-identity `σ` contributing a non-zero
product would make `r (σ y) < r y` for every `y`, impossible because `σ` is a bijection — so every non-zero product needs a fixed `y`, and the
identity's product is the product of the diagonal, which is `0`. -/
public theorem det_eq_zero_of_acyclic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : Type*} [LinearOrder α] (M : Matrix ι ι ℚ) (r : ι → α)
    (hlt : ∀ i j, M i j ≠ 0 → r i < r j) (hdiag : ∀ i, M i i = 0) :
    M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero ?_
  intro σ _
  have hex : ∃ i, M (σ i) i = 0 := by
    by_contra hcon
    push_neg at hcon
    have hstep : ∀ y, r (σ y) < r y := fun y => hlt (σ y) y (hcon y)
    obtain ⟨y₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι) r Finset.univ_nonempty
    exact absurd (hstep y₀) (not_lt.mpr (hmin (σ y₀) (Finset.mem_univ (σ y₀))))
  obtain ⟨i, hi⟩ := hex
  have hprod : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (s := Finset.univ) (i := i) (Finset.mem_univ i) hi
  rw [hprod, smul_zero]

attribute [local instance] Classical.propDecidable Classical.decEq

/-- **The membership matrix has zero determinant.**  `memMatrixTC` is square on `tcVerts x h`, its diagonal vanishes by irreflexivity, and its support
strictly increases ZFSet rank -- so `det_eq_zero_of_acyclic` applies with `r = ZFSet.rank`. -/
public theorem det_memMatrixTC_eq_zero {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℚ).det = 0 := by
  classical
  haveI : Nonempty (tcVerts x h) := ⟨⟨x, ZFSet.self_mem_tc h⟩⟩
  refine det_eq_zero_of_acyclic (α := Ordinal) (memMatrixTC x h ℚ) (fun v : tcVerts x h => ZFSet.rank v.val) ?_ ?_
  · intro i j hij
    rw [memMatrixTC_apply] at hij
    split at hij
    · next hmem => exact ZFSet.rank_lt_of_mem hmem
    · exact absurd hij (by norm_num)
  · intro i
    rw [memMatrixTC_apply]
    split
    · next hmem => exact absurd (ZFSet.rank_lt_of_mem hmem) (lt_irrefl _)
    · rfl

end Von