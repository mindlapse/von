module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **`B₁ ≥ 0`: the first of the two content steps of `#890`.**

`VON-C-000587` §2 recorded the correction: step 4 of `#890` is *not* a `ring`, because a `ring` proves an equality while `#849`
needs an inequality, and `B₁`'s power-sum form `−p₁²p₂ + (n−1)p₂² + 2p₁p₃ − n·p₄` is not visibly non-negative. The non-negativity
lives in the sum-of-squares form, and this file establishes it.

`B₁ = Σ_i (x i)²·T_i` with `T_i = (n−1)(Σx² − (x i)²) − (Σx − x i)²`, and `2·T_i` is the pair sum over `s.erase i`
(`sum_erase_sum_erase_sq_sub`). Each of those terms is a square, so the pair sum is non-negative, hence `T_i ≥ 0`, hence every
summand of `B₁` is a square times a non-negative quantity. -/

/-- **`B₁` is non-negative.** -/
public theorem sum_weighted_pair_sq_nonneg (w : ℕ → ℕ) (h : ℕ) :
    0 ≤ ∑ i ∈ Finset.range h, (w i : ℤ) ^ 2
        * (((h : ℤ) - 1) * ((∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) - (w i : ℤ) ^ 2)
            - ((∑ j ∈ Finset.range h, (w j : ℤ)) - (w i : ℤ)) ^ 2) := by
  -- each `T_i` is half a sum of squares
  have hT : ∀ i ∈ Finset.range h,
      0 ≤ ((h : ℤ) - 1) * ((∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) - (w i : ℤ) ^ 2)
            - ((∑ j ∈ Finset.range h, (w j : ℤ)) - (w i : ℤ)) ^ 2 := by
    intro i hi
    have hcard : (((Finset.range h).card : ℤ) - 1) = (h : ℤ) - 1 := by
      rw [Finset.card_range]
    have h2 := sum_erase_sum_erase_sq_sub (Finset.range h) (fun j => (w j : ℤ)) i hi
    rw [hcard] at h2
    have hnn : 0 ≤ ∑ j ∈ (Finset.range h).erase i,
        ∑ k ∈ (Finset.range h).erase i, ((w j : ℤ) - (w k : ℤ)) ^ 2 := by
      refine Finset.sum_nonneg ?_
      intro j _
      refine Finset.sum_nonneg ?_
      intro k _
      exact sq_nonneg _
    rw [h2] at hnn
    omega
  refine Finset.sum_nonneg ?_
  intro i hi
  exact mul_nonneg (sq_nonneg _) (hT i hi)

/-- **`2·B₂` is non-negative.** Each summand is `(w i)(w j)·U_{ij}` with both weights non-negative and `U_{ij}` half a sum of
squares over the doubly-erased set. -/
public theorem sum_pair_pair_sq_nonneg (w : ℕ → ℕ) (h : ℕ) :
    0 ≤ ∑ i ∈ Finset.range h, ∑ j ∈ (Finset.range h).erase i,
        (w i : ℤ) * (w j : ℤ)
          * (((h : ℤ) - 2) * ((∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 - (w j : ℤ) ^ 2)
              - ((∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) - (w j : ℤ)) ^ 2) := by
  have hU : ∀ i ∈ Finset.range h, ∀ j ∈ (Finset.range h).erase i,
      0 ≤ (((h : ℤ) - 2) * ((∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 - (w j : ℤ) ^ 2)
            - ((∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) - (w j : ℤ)) ^ 2) := by
    intro i hi j hj
    -- `j` lies in the doubly-erased set, and `s.erase i` has `h − 1` elements
    have hmem : j ∈ (Finset.range h).erase i := hj
    have h2 := sum_erase_sum_erase_sq_sub ((Finset.range h).erase i) (fun k => (w k : ℤ)) j hmem
    have hci : i ∈ Finset.range h := hi
    have hcard : ((((Finset.range h).erase i).card : ℤ) - 1) = (h : ℤ) - 2 := by
      have h1 : 1 ≤ h := by
        have hpos : 0 < h := by
          have := Finset.card_pos.mpr ⟨i, hi⟩
          rwa [Finset.card_range] at this
        omega
      rw [Finset.card_erase_of_mem hci, Finset.card_range, Nat.cast_sub h1, Nat.cast_one]
      omega
    have hsq : (∑ k ∈ (Finset.range h).erase i, (w k : ℤ) ^ 2)
        = (∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 :=
      Finset.sum_erase_eq_sub (f := fun k => (w k : ℤ) ^ 2) hci
    have hsum : (∑ k ∈ (Finset.range h).erase i, (w k : ℤ))
        = (∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) :=
      Finset.sum_erase_eq_sub (f := fun k => (w k : ℤ)) hci
    rw [hcard, hsq, hsum] at h2
    have hnn : 0 ≤ ∑ a ∈ ((Finset.range h).erase i).erase j,
        ∑ b ∈ ((Finset.range h).erase i).erase j, ((w a : ℤ) - (w b : ℤ)) ^ 2 := by
      refine Finset.sum_nonneg ?_
      intro a _
      refine Finset.sum_nonneg ?_
      intro b _
      exact sq_nonneg _
    rw [h2] at hnn
    omega
  refine Finset.sum_nonneg ?_
  intro i hi
  refine Finset.sum_nonneg ?_
  intro j hj
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hU i hi j hj)

end Von
