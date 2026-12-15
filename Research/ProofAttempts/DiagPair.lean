module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **Step 3 of `#890`, decomposed: the diagonal sum.**

`VON-C-000582` gives `B_2`'s power-sum form and `VON-C-000583` names the obstacle: `B_2` sums over unordered pairs with an inner
`Σ_{j∈s.erase i}`, so a diagonal correction would have to be tracked through the whole expansion. `VON-C-000259`'s decomposition
removes it — compute the sum over *all* ordered pairs and subtract the diagonal afterwards, so neither piece mentions `erase`:

    (A)  Σ_i Σ_{j∈s} f(i,j)  =  −p₁⁴ + (n+2)p₁²p₂ − 2p₂² − 2(n−1)p₁p₃
    (B)  Σ_i f(i,i)          =  (n−2)p₂² − p₁²p₂ + 4p₁p₃ − 2n·p₄          ← this file
    (C)  (A) − (B)           =  −p₁⁴ + (n+3)p₁²p₂ − n·p₂² − 2(n+1)p₁p₃ + 2n·p₄  =  2·B₂

`(C)` is the factor-2 form, which is what `#890` needs over `ℤ` since `B_2` begins `−½p₁⁴`. -/

/-- **The diagonal term, summed.** -/
public theorem sum_diag_pair_sq {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, (x i) * (x i)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x i) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x i) ^ 2))
      = (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2) * (∑ k ∈ s, (x k) ^ 2)
        + 4 * (∑ k ∈ s, x k) * (∑ k ∈ s, (x k) ^ 3)
        - 2 * (s.card : ℤ) * (∑ k ∈ s, (x k) ^ 4) := by
  have hpt : ∀ i ∈ s, (x i) * (x i)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x i) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x i) ^ 2)
        = (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2) * (x i) ^ 2
          + (4 * (∑ k ∈ s, x k)) * (x i) ^ 3
          - (2 * (s.card : ℤ)) * (x i) ^ 4 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum s (fun i => (x i) ^ 2)
      (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2),
    ← Finset.mul_sum s (fun i => (x i) ^ 3) (4 * ∑ k ∈ s, x k),
    ← Finset.mul_sum s (fun i => (x i) ^ 4) (2 * (s.card : ℤ))]

end Von
