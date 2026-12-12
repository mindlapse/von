import Mathlib

/-- **Two adjacent rows.**  If two integer intervals are nonempty and their row-parameters satisfy both halves of
row intersection (`lo0 ≤ hi1` and `lo1 ≤ hi0`), then the union of the two *sum* intervals `[lo0,hi0]` and
`[lo1+1,hi1+1]` is again an integer interval.  This is the single step of the chain induction; both halves are
needed (counterexamples in `VON-E-107`). -/
theorem two_row_union (lo0 hi0 lo1 hi1 : ℕ)
    (h0 : lo0 ≤ hi0) (h1 : lo1 ≤ hi1)
    (hA : lo0 ≤ hi1) (hB : lo1 ≤ hi0) :
    Finset.Icc lo0 hi0 ∪ Finset.Icc (lo1 + 1) (hi1 + 1)
      = Finset.Icc (min lo0 (lo1 + 1)) (max hi0 (hi1 + 1)) := by
  ext w
  simp only [Finset.mem_union, Finset.mem_Icc, min_le_iff, le_max_iff]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨Or.inl a, Or.inl b⟩
    · exact ⟨Or.inr a, Or.inr b⟩
  · rintro ⟨hlo, hhi⟩
    by_cases hw : w ≤ hi0
    · by_cases hw2 : lo0 ≤ w
      · exact Or.inl ⟨hw2, hw⟩
      · push_neg at hw2
        have hl : lo1 + 1 ≤ w := by
          rcases hlo with h | h
          · omega
          · exact h
        exact Or.inr ⟨hl, by omega⟩
    · push_neg at hw
      rcases hhi with h | h
      · omega
      · exact Or.inr ⟨by omega, h⟩