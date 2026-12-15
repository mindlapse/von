module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **The pair-difference identity over an arbitrary finset, unordered.**

`VON-C-000580` proves Newton's inequality at `k = 2` by the sum-of-squares identity

    2(n−2)e_2² − 3(n−1)e_1e_3
      = Σ_i λ_i²·Σ_{j<k, j,k≠i}(λ_j−λ_k)² + Σ_{i<j} λ_iλ_j·Σ_{a<b, a,b∉{i,j}}(λ_a−λ_b)² .

Formalising it needs each *inner* pair sum collapsed to `|s|·Σx² − (Σx)²` over a finset that is the complement
of one or two indices. The library's `sum_pair_sq_diff` is stated over `Finset.range h`, which cannot express an
erased index; the unordered form below can, because it never mentions an order.

`Σ_{i,j∈s}(x i − x j)² = 2·(|s|·Σx² − (Σx)²)` — every unordered pair appearing twice. No induction: the three
pieces are a constant sum, a constant sum after `sum_comm`, and a product of two sums. This is the natural
generality of `sum_pair_sq_diff`: an arbitrary finset rather than a contiguous range. -/

/-- **Pair-difference identity, unordered, over an arbitrary finset.** -/
public theorem sum_sum_sq_sub {α : Type*} (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2)
      = 2 * ((s.card : ℤ) * (∑ i ∈ s, (x i) ^ 2) - (∑ i ∈ s, x i) ^ 2) := by
  -- termwise expansion, then push the subtraction out of the inner sum
  have hpair : ∀ i ∈ s, (∑ j ∈ s, (x i - x j) ^ 2)
      = (∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2)) - ∑ j ∈ s, 2 * ((x i) * (x j)) := by
    intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the three pieces
  have hA : (∑ i ∈ s, ∑ j ∈ s, (x i) ^ 2) = (s.card : ℤ) * (∑ i ∈ s, (x i) ^ 2) := by
    have hinner : ∀ i ∈ s, (∑ j ∈ s, (x i) ^ 2) = (s.card : ℤ) * (x i) ^ 2 := by
      intro i _
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner,
      ← Finset.mul_sum s (fun i => (x i) ^ 2) (s.card : ℤ)]
  have hC : (∑ i ∈ s, ∑ j ∈ s, (x j) ^ 2) = (s.card : ℤ) * (∑ j ∈ s, (x j) ^ 2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ s, (∑ i ∈ s, (x j) ^ 2) = (s.card : ℤ) * (x j) ^ 2 := by
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner,
      ← Finset.mul_sum s (fun j => (x j) ^ 2) (s.card : ℤ)]
  have hB : (∑ i ∈ s, ∑ j ∈ s, (x i) * (x j)) = (∑ i ∈ s, x i) * (∑ j ∈ s, x j) := by
    have hinner : ∀ i ∈ s, (∑ j ∈ s, (x i) * (x j)) = (x i) * (∑ j ∈ s, x j) :=
      fun i _ => (Finset.mul_sum s (fun j => x j) (x i)).symm
    rw [Finset.sum_congr rfl hinner,
      ← Finset.sum_mul s (fun i => x i) (∑ j ∈ s, x j)]
  -- assemble
  have hsplit : (∑ i ∈ s, ∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2))
      = (∑ i ∈ s, ∑ j ∈ s, (x i) ^ 2) + (∑ i ∈ s, ∑ j ∈ s, (x j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have htwice : (∑ i ∈ s, ∑ j ∈ s, 2 * ((x i) * (x j)))
      = 2 * (∑ i ∈ s, ∑ j ∈ s, (x i) * (x j)) := by
    rw [Finset.mul_sum s (fun i => ∑ j ∈ s, (x i) * (x j)) 2]
    exact Finset.sum_congr rfl fun i _ =>
      (Finset.mul_sum s (fun j => (x i) * (x j)) 2).symm
  rw [Finset.sum_congr rfl hpair, Finset.sum_sub_distrib, hsplit, htwice, hA, hC, hB]
  ring

end Von
