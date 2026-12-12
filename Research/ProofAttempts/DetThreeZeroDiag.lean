import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe: the determinant of a 3x3 matrix with zero diagonal is the sum of its two 3-cycle products.

This is the algebraic core of `VON-C-000196` / `VON-C-000198`: for a **principal** 3x3 minor of the membership matrix the diagonal vanishes
(irreflexivity), so the determinant reduces to the two cyclic products and can be `2` only if both memberships 3-cycles are present -- which
well-foundedness of `∈` forbids. Formalising the formula here is the first step. -/

namespace Von

open Matrix

/-- **Principal 3×3 minors of a cycle-free `0/1` matrix are unimodular.**  Zero diagonal (irreflexivity) plus no membership 3-cycle in either
direction (well-foundedness) forces `det ∈ {0, 1}`. -/
public theorem det_fin_three_of_diag_zero_mem (M : Matrix (Fin 3) (Fin 3) ℚ)
    (h0 : M 0 0 = 0) (h1 : M 1 1 = 0) (h2 : M 2 2 = 0)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hcyc1 : ¬(M 0 1 = 1 ∧ M 1 2 = 1 ∧ M 2 0 = 1))
    (hcyc2 : ¬(M 0 2 = 1 ∧ M 1 0 = 1 ∧ M 2 1 = 1)) :
    M.det = 0 ∨ M.det = 1 := by
  rw [det_fin_three_of_diag_zero M h0 h1 h2]
  have hp : M 0 1 * M 1 2 * M 2 0 = 0 ∨ M 0 1 * M 1 2 * M 2 0 = 1 := by
    rcases hb 0 1 with x | x <;> rcases hb 1 2 with y | y <;> rcases hb 2 0 with z | z <;> simp [x, y, z]
  have hq : M 0 2 * M 1 0 * M 2 1 = 0 ∨ M 0 2 * M 1 0 * M 2 1 = 1 := by
    rcases hb 0 2 with x | x <;> rcases hb 1 0 with y | y <;> rcases hb 2 1 with z | z <;> simp [x, y, z]
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inl (by rw [hp, hq]; norm_num)
  · exact Or.inr (by rw [hp, hq]; norm_num)
  · exact Or.inr (by rw [hp, hq]; norm_num)
  · exfalso
    apply hcyc1
    rcases hb 0 1 with x | x <;> rcases hb 1 2 with y | y <;> rcases hb 2 0 with z | z <;>
      simp [x, y, z] at hp ⊢

end Von