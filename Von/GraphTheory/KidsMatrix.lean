module

public import Von.GraphTheory.InternedTree
public import Von.LinearAlgebra.MatrixEdgeCount

set_option autoImplicit false

/-!
# The children matrix of a node family is singular

`VON-C-000355`.  The matrix `kidsMatrix k f` records whether `f i` is a child of `f m`.  It is acyclic — a child's code is strictly smaller than its
parent's (`kid_lt`), so the code itself is a ranking — and `det_eq_zero_of_acyclic` (written in the nilpotency programme, with no membership matrix in
mind) therefore gives `det = 0`.

This is the determinant half of "`m(A) = k` implies `det A = 0`": a minimal realisation has no spare nodes, so its pattern is a column selection of a
children matrix of this shape.
-/

namespace Von

/-- The **children matrix**: entry `(i, m)` records whether `f i` is a child of `f m`. -/
public noncomputable def kidsMatrix (k : ℕ) (f : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i m => if f i ∈ kids (f m) then 1 else 0

/-- The children matrix is acyclic: every nonzero entry strictly lowers the code. -/
public theorem kidsMatrix_acyclic (k : ℕ) (f : Fin k → ℕ) :
    ∀ i m, kidsMatrix k f i m ≠ 0 → f i < f m := by
  intro i m h
  by_contra hcon
  push_neg at hcon
  have hmem : f i ∈ kids (f m) := by
    by_contra hc
    rw [kidsMatrix, Matrix.of_apply, if_neg hc] at h
    exact h rfl
  exact absurd (kid_lt hmem) (not_lt.mpr hcon)

/-- **A children matrix is singular.** -/
public theorem det_kidsMatrix_eq_zero (k : ℕ) (hk : 0 < k) (f : Fin k → ℕ) :
    (kidsMatrix k f).det = 0 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact det_eq_zero_of_acyclic (kidsMatrix k f) f (kidsMatrix_acyclic k f)

/-- **`m(A) = k` implies `det A = 0`.**  If a pattern is realised on the minimum number of nodes, every column is a row (`exists_row_of_card`), so the
pattern is a column selection of a children matrix; a bijective selection changes the determinant by a sign (`det_permute'`) and a non-injective one
repeats a column (`det_zero_of_column_eq`).  Either way the determinant vanishes (`VON-C-000355`). -/
public theorem det_pattern_eq_zero_of_minimal {k : ℕ} (hk : 0 < k) {t : ℕ} (f g : Fin k → ℕ)
    (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ closure t) (hcard : (closure t).card = k)
    (hg : ∀ j, g j ∈ closure t) (A : Fin k → Fin k → Bool)
    (hA : ∀ i j, f i ∈ kids (g j) ↔ A i j = true) :
    (Matrix.of fun i j => if A i j then (1 : ℤ) else 0).det = 0 := by
  classical
  have hex : ∀ j, ∃ i, f i = g j := fun j => exists_row_of_card f hinj hmem hcard (hg j)
  choose σ hσ using hex
  have hMN : ∀ i j, (Matrix.of fun i j => if A i j then (1 : ℤ) else 0) i j = kidsMatrix k f i (σ j) := by
    intro i j
    by_cases h : A i j = true
    · have hm0 : f i ∈ kids (g j) := (hA i j).mpr h
      have hm : f i ∈ kids (f (σ j)) := by
        rw [hσ j]
        exact hm0
      simp [Matrix.of_apply, kidsMatrix, h, hm]
    · have hm0 : ¬ (f i ∈ kids (g j)) := fun hc => h ((hA i j).mp hc)
      have hm : ¬ (f i ∈ kids (f (σ j))) := by
        rw [hσ j]
        exact hm0
      simp [Matrix.of_apply, kidsMatrix, h, hm]
  by_cases hσinj : Function.Injective σ
  · have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
    let e : Equiv.Perm (Fin k) := Equiv.ofBijective σ hbij
    have hM : (Matrix.of fun i j => if A i j then (1 : ℤ) else 0) = (kidsMatrix k f).submatrix id e := by
      ext i j
      rw [hMN i j, Matrix.submatrix_apply]
      rfl
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    rw [hM, Matrix.det_permute' e, det_kidsMatrix_eq_zero k hk f, mul_zero]
  · simp only [Function.Injective] at hσinj
    push_neg at hσinj
    obtain ⟨a, b, heq, hab⟩ := hσinj
    refine Matrix.det_zero_of_column_eq hab ?_
    intro i
    rw [hMN i a, hMN i b, heq]

end Von
