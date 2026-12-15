module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **The erasure bridge: the last piece of `#890`.**

`VON-C-000583` and `VON-C-000584`–`-000585` give the two halves separately — `B₁` as a single sum, and `2·B₂` as the *difference*
of the all-pairs sum and the diagonal. To combine them into one expression, the `s.erase i` in `2·B₂` has to become an all-pairs sum
minus a correction, which is this lemma:

    Σ_{i∈s} Σ_{j∈s.erase i} g i j  =  Σ_{i∈s} Σ_{j∈s} g i j  −  Σ_{i∈s} g i i .

It is `Finset.sum_erase_eq_sub` applied inside a `Finset.sum` — nothing more. With it, `#890`'s step 3 becomes `(A) − (B)` from
`-000584`/`-000585` applied to `2·B₂` written out, and step 4 is the `ring` identity

    2·D_n  =  −p₁⁴ + (n+1)p₁²p₂ + (n−2)p₂² − 2(n−1)p₁p₃ ,

which is `-000582`'s `B₁+B₂` row doubled and was verified in `von-e-258`. -/

/-- **Double sum over an erased index.** -/
public theorem sum_sum_erase {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, g i j)
      = (∑ i ∈ s, ∑ j ∈ s, g i j) - ∑ i ∈ s, g i i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_erase_eq_sub (f := fun j => g i j) (a := i) hi

end Von
