module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **The equality chain of `#890`: `8·D_h` equals `4·(2·B₁) + 4·(2·B₂)`.**

`VON-C-000588` proved the content — `B₁ ≥ 0` and `2·B₂ ≥ 0` — from the sum-of-squares forms. This file supplies the last row of its
table: the identity relating `esymmSub` to the power sums. Multiplying `D_h = 2(h−2)e₂² − 3(h−1)e₁e₃` by `8` clears every fraction
once `2e₂ = e₁² − S₂` and `3e₃ = S₃ + 3e₁e₂ − e₁³` are substituted, and the difference is the explicit combination

    α·(2e₂ − (e₁²−S₂))  +  β·(3e₃ − (S₃ + 3e₁e₂ − e₁³))
      α = (8h−16)·e₂ + (4S₁² − 8h·S₁² + 8S₂ − 4h·S₂) ,   β = 8S₁(1−h) ,

which is `-000582`'s `B₁+B₂` row scaled by `8`. -/

/-- **The equality chain: `8·D_h` in power sums.** -/
public theorem newton_two_eight_eq (w : ℕ → ℕ) (h : ℕ) :
    8 * (2 * ((h : ℤ) - 2) * (esymmSub w 2 h : ℤ) ^ 2
          - 3 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (esymmSub w 3 h : ℤ))
      = -4 * (esymmSub w 1 h : ℤ) ^ 4
        + 4 * ((h : ℤ) + 1) * (esymmSub w 1 h : ℤ) ^ 2 * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2)
        + 4 * ((h : ℤ) - 2) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2) ^ 2
        - 8 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 3) := by
  have hone : (esymmSub w 1 h : ℤ) = ∑ i ∈ Finset.range h, (w i : ℤ) := by
    rw [esymmSub_one_eq_sum]
    push_cast
    ring
  have h2e2 : 2 * (esymmSub w 2 h : ℤ)
      = (esymmSub w 1 h : ℤ) ^ 2 - (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2) := by
    have := esymmSub_sq_eq w h
    push_cast at this
    linarith
  have h3e3 : 3 * (esymmSub w 3 h : ℤ)
      = (∑ i ∈ Finset.range h, (w i : ℤ) ^ 3) + 3 * (esymmSub w 1 h : ℤ) * (esymmSub w 2 h : ℤ)
        - (esymmSub w 1 h : ℤ) ^ 3 := by
    have := esymmSub_cube_eq w h
    push_cast at this
    linarith
  rw [hone] at h2e2 h3e3 ⊢
  linear_combination
    ((8 * (h : ℤ) - 16) * (esymmSub w 2 h : ℤ)
        + (4 * (∑ i ∈ Finset.range h, (w i : ℤ)) ^ 2
            - 8 * (h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ)) ^ 2
            + 8 * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2)
            - 4 * (h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2))) * h2e2
      + (8 * (∑ i ∈ Finset.range h, (w i : ℤ)) * (1 - (h : ℤ))) * h3e3

end Von
