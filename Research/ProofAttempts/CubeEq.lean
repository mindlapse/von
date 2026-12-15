module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **Newton's identity at degree three: `p₁³ + 3e₃ = p₃ + 3e₁e₂`, in `esymmSub` terms.**

`VON-C-000586` §3 identified this as the one lemma missing before `#890`'s assembly: `esymmSub_sq_eq` (`CodeLevel.lean:5746`) gives
`e₂`'s power-sum form, but nothing gives `e₃`'s. Written subtractively the identity is `p₃ = p₁³ − 3p₁e₂ + 3e₃`; this file states
the subtraction-free equivalent

    (∑ i ∈ range h, (w i) ^ 3) + 3·e₁·e₂  =  e₁³ + 3·e₃ ,

which avoids ℕ truncated subtraction and is the form `nlinarith` can use. -/

/-- **Newton's identity at degree three, in `esymmSub` terms.** -/
public theorem esymmSub_cube_eq (w : ℕ → ℕ) (h : ℕ) :
    (∑ i ∈ Finset.range h, (w i) ^ 3) + 3 * esymmSub w 1 h * esymmSub w 2 h
      = esymmSub w 1 h ^ 3 + 3 * esymmSub w 3 h := by
  induction h with
  | zero =>
    have h2z : esymmSub w 2 0 = 0 := esymmSub_succ_zero w 1
    have h3z : esymmSub w 3 0 = 0 := esymmSub_succ_zero w 2
    rw [Finset.range_zero, Finset.sum_empty, esymmSub_one_zero, h2z, h3z]
    norm_num
  | succ n ih =>
    have h1 : esymmSub w 1 (n + 1) = esymmSub w 1 n + w n := esymmSub_one_succ w n
    have h2 : esymmSub w 2 (n + 1) = esymmSub w 2 n + w n * esymmSub w 1 n := esymmSub_two_succ w n
    have h3 : esymmSub w 3 (n + 1) = esymmSub w 3 n + w n * esymmSub w 2 n :=
      esymmSub_succ_right w 2 n
    rw [h1, h2, h3, Finset.sum_range_succ]
    nlinarith [ih]

end Von
