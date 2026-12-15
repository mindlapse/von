module
public import Von.GraphTheory.CodeLevel

namespace Von

/-! **Erasing a whole finset: the infrastructure `#894` (Newton at `k = 3`) needs.**

`VON-C-000586`'s `sum_sum_erase` handles the case where the inner sum omits *one* index — the shape `B₂` of `k = 2` requires. The
`k = 3` families of `VON-C-000591`/`-000592` sum over `s \ S` for a **fixed** subset `S` of size up to four, so the one-index version
is the wrong generality.

This is that generalisation, and it is the same three lines: `Finset.sum_sdiff` gives
`Σ_{s\T} + Σ_T = Σ_s`, so the erased sum is the difference. **`sum_sum_erase` is the `T = {i}` case of a statement that never needed
the set to be a singleton** — the same over-specificity `-000581` §4 recorded for `range` and `-000583` for `erase`. -/

/-- **Double sum over `s \ T`, as an all-pairs sum minus the pairs touching `T`.** -/
public theorem sum_sum_sdiff {α : Type*} [DecidableEq α] (s T : Finset α) (g : α → α → ℤ)
    (hT : T ⊆ s) :
    (∑ i ∈ s, ∑ j ∈ s \ T, g i j)
      = (∑ i ∈ s, ∑ j ∈ s, g i j) - ∑ i ∈ s, ∑ j ∈ T, g i j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := Finset.sum_sdiff (s₁ := T) (s₂ := s) (f := fun j => g i j) hT
  linarith

end Von
