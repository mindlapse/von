module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **`#849`: Newton's inequality at `k = 2`, all heights.**

`VON-C-000580` verified the two-family sum-of-squares identity symbolically; `-000581`…`-000589` built it in Lean. This file is the
last composition: `-000589`'s `newton_two_eight_eq` gives `8·D_h` in power sums, `-000588`'s two non-negativity lemmas give
`B₁ ≥ 0` and `2·B₂ ≥ 0` in their sum forms, and `-000583`/`-000585`/`-000584`/`-000586` bridge the two.

The composition itself is `linarith`: each monomial in the power sums is an atom to `linarith`, so the equalities transfer
non-negativity through, and then the sum of two non-negative terms is non-negative. -/

/-- **Newton's inequality at `k = 2` for all heights:** `2(h−2)·e₂² ≥ 3(h−1)·e₁·e₃`. -/
public theorem esymmSub_newton_two (w : ℕ → ℕ) (h : ℕ) :
    0 ≤ 8 * (2 * ((h : ℤ) - 2) * (esymmSub w 2 h : ℤ) ^ 2
          - 3 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (esymmSub w 3 h : ℤ)) := by
  -- the two non-negativity facts, in sum form
  have hpos1 := sum_weighted_pair_sq_nonneg w h
  have hpos2 := sum_pair_pair_sq_nonneg w h
  -- the four bridges to power sums
  have hB1 := sum_weighted_pair_sq (Finset.range h) (fun i => (w i : ℤ))
  have hA := sum_all_pair_sq (Finset.range h) (fun i => (w i : ℤ))
  have hD := sum_diag_pair_sq (Finset.range h) (fun i => (w i : ℤ))
  have hbr := sum_sum_erase (Finset.range h)
    (fun i j => (w i : ℤ) * (w j : ℤ)
      * ((((Finset.range h).card : ℤ) - 2)
          * ((∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 - (w j : ℤ) ^ 2)
          - ((∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) - (w j : ℤ)) ^ 2))
  simp only [Finset.card_range] at hB1 hA hD hbr
  -- `2·B₁` in power sums, non-negative
  have hp1 : 0 ≤ - ((∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2))
      + (((h : ℤ) - 1) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
          + 2 * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3))
      - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4) := by
    linarith [hpos1, hB1]
  -- `2·B₂` in power sums, non-negative
  have hp2 : 0 ≤ - (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 4
      + ((h : ℤ) + 3) * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2)
      - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
      - 2 * ((h : ℤ) + 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3)
      + 2 * (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4) := by
    linarith [hpos2, hbr, hA, hD]
  have hone : (esymmSub w 1 h : ℤ) = (∑ j ∈ Finset.range h, (w j : ℤ)) := by
    rw [esymmSub_one_eq_sum]
    push_cast
    ring
  rw [newton_two_eight_eq, hone]
  -- `8·D_h` is `8·P₁ + 4·P₂`, and both are non-negative
  have hcomb :
      -4 * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 4
      + 4 * ((h : ℤ) + 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2)
      + 4 * ((h : ℤ) - 2) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
      - 8 * ((h : ℤ) - 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3)
      = 8 * (- ((∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2))
        + (((h : ℤ) - 1) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2 + 2 * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3))
        - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4))
        + 4 * (- (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 4
        + ((h : ℤ) + 3) * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2)
        - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
        - 2 * ((h : ℤ) + 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3)
        + 2 * (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4)) := by
    ring
  linarith [hp1, hp2, hcomb]

/-- **Newton's inequality at `k = 2`, in the form `#849` states it.** -/
public theorem esymmSub_newton_two' (w : ℕ → ℕ) (h : ℕ) :
    3 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (esymmSub w 3 h : ℤ)
      ≤ 2 * ((h : ℤ) - 2) * (esymmSub w 2 h : ℤ) ^ 2 := by
  have := esymmSub_newton_two w h
  linarith

end Von
