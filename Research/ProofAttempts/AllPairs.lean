module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **Step 3 of `#890`, part (A): the sum over all ordered pairs.**

`VON-C-000584` split `2·B₂` into (all ordered pairs) minus (diagonal) and proved the diagonal. This file proves the other half:

    Σ_{i∈s} Σ_{j∈s} (x i)(x j)·((n−2)(p₂ − (x i)² − (x j)²) − (p₁ − x i − x j)²)
      =  −p₁⁴ + (n+2)p₁²p₂ − 2p₂² − 2(n−1)p₁p₃ .

With `c₁ = (n−2)p₂ − p₁²`, the inner sum is a cubic in `x i` with constant coefficients, so the outer sum extracts against
`p₁`, `p₂`, `p₃` directly. -/

/-- **The all-pairs sum.** -/
public theorem sum_all_pair_sq {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i) * (x j)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x j) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x j) ^ 2))
      = - (∑ k ∈ s, x k) ^ 4
        + ((s.card : ℤ) + 2) * (∑ k ∈ s, x k) ^ 2 * (∑ k ∈ s, (x k) ^ 2)
        - 2 * (∑ k ∈ s, (x k) ^ 2) ^ 2
        - 2 * ((s.card : ℤ) - 1) * (∑ k ∈ s, x k) * (∑ k ∈ s, (x k) ^ 3) := by
  -- the summand as a polynomial in `x i`, `x j` with constants only in `p₁`, `p₂`
  have hpt : ∀ i ∈ s, ∀ j ∈ s,
      (x i) * (x j)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x j) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x j) ^ 2)
      = ((x i) * (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2)) * (x j)
        - ((((s.card : ℤ) - 1) * (x i) ^ 3)) * (x j)
        - ((((s.card : ℤ) - 1) * (x i))) * (x j) ^ 3
        + (2 * (∑ k ∈ s, x k) * (x i) ^ 2) * (x j)
        + (2 * (∑ k ∈ s, x k) * (x i)) * (x j) ^ 2
        - (2 * (x i) ^ 2) * (x j) ^ 2 := by
    intro i _ j _
    ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hpt i hi j hj))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end Von
