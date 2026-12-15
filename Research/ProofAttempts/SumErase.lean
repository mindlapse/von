module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **The pair sum over `s.erase i`, in closed form.**

`VON-C-000580` proves Newton's inequality at `k = 2` by the two-family sum of squares

    2(n−2)e_2² − 3(n−1)e_1e_3
      = Σ_i λ_i²·Σ_{j<k, j,k≠i}(λ_j−λ_k)² + Σ_{i<j} λ_iλ_j·Σ_{a<b, a,b∉{i,j}}(λ_a−λ_b)² ,

and `#890` is its formalisation. `VON-C-000582` gives the power-sum targets

    B_1 = −p₁²p₂ + (n−1)p₂² + 2p₁p₃ − n·p₄  ,
    B_2 = −½p₁⁴ + ((n+3)/2)p₁²p₂ − (n/2)p₂² − (n+1)p₁p₃ + n·p₄ .

This file starts the route: each inner pair sum runs over the complement of one index, which is exactly
`sum_sum_sq_sub` (`VON-C-000581`) applied to `s.erase i`. `Finset.sum_erase_eq_sub` then removes the
erased index from the two scalar sums, giving the `(n−1)(p₂−λ_i²) − (p₁−λ_i)²` shape the power-sum step needs. -/

/-- **The pair sum over an erased index, in closed form.** -/
public theorem sum_erase_sum_erase_sq_sub {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ)
    (i : α) (hi : i ∈ s) :
    (∑ j ∈ s.erase i, ∑ k ∈ s.erase i, (x j - x k) ^ 2)
      = 2 * (((s.card : ℤ) - 1) * ((∑ j ∈ s, (x j) ^ 2) - (x i) ^ 2)
              - ((∑ j ∈ s, x j) - x i) ^ 2) := by
  have hcard : ((s.erase i).card : ℤ) = (s.card : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem hi]
    have h1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [sum_sum_sq_sub, hcard,
    Finset.sum_erase_eq_sub (f := fun j => (x j) ^ 2) hi,
    Finset.sum_erase_eq_sub (f := fun j => x j) hi]

/-- **`B_1` in power sums.** The weighted sum `Σ_i (x i)²·T_i`, where `T_i` is the unordered pair sum over `s.erase i`
(`sum_erase_sum_erase_sq_sub` is twice it), equals `−p_1²p_2 + (n−1)p_2² + 2p_1p_3 − n·p_4` — the closed form `VON-C-000582`
verified symbolically and the first of the four targets `#890` needs. -/
public theorem sum_weighted_pair_sq {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, (x i) ^ 2 * (((s.card : ℤ) - 1) * ((∑ j ∈ s, (x j) ^ 2) - (x i) ^ 2)
                            - ((∑ j ∈ s, x j) - x i) ^ 2))
      = - ((∑ j ∈ s, x j) ^ 2 * (∑ j ∈ s, (x j) ^ 2))
        + (((s.card : ℤ) - 1) * (∑ j ∈ s, (x j) ^ 2) ^ 2
            + 2 * (∑ j ∈ s, x j) * (∑ j ∈ s, (x j) ^ 3))
        - (s.card : ℤ) * (∑ j ∈ s, (x j) ^ 4) := by
  have hpt : ∀ i ∈ s, (x i) ^ 2 * (((s.card : ℤ) - 1) * ((∑ j ∈ s, (x j) ^ 2) - (x i) ^ 2)
          - ((∑ j ∈ s, x j) - x i) ^ 2)
        = (((s.card : ℤ) - 1) * (∑ j ∈ s, (x j) ^ 2) * (x i) ^ 2
            - (∑ j ∈ s, x j) ^ 2 * (x i) ^ 2)
          + 2 * (∑ j ∈ s, x j) * (x i) ^ 3
          - (s.card : ℤ) * (x i) ^ 4 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [← Finset.mul_sum s (fun i => (x i) ^ 2) (((s.card : ℤ) - 1) * ∑ j ∈ s, (x j) ^ 2),
    ← Finset.mul_sum s (fun i => (x i) ^ 2) ((∑ j ∈ s, x j) ^ 2),
    ← Finset.mul_sum s (fun i => (x i) ^ 3) (2 * ∑ j ∈ s, x j),
    ← Finset.mul_sum s (fun i => (x i) ^ 4) (s.card : ℤ)]
  ring

end Von
