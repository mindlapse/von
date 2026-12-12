import Mathlib

/-- **Union of two intersecting nonempty integer intervals.** -/
theorem two_intervals_union (a1 b1 a2 b2 : ℕ)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h12 : a1 ≤ b2) (h21 : a2 ≤ b1) :
    Finset.Icc a1 b1 ∪ Finset.Icc a2 b2 = Finset.Icc (min a1 a2) (max b1 b2) := by
  ext w
  simp only [Finset.mem_union, Finset.mem_Icc, min_le_iff, le_max_iff]
  constructor
  · rintro (⟨p, q⟩ | ⟨p, q⟩)
    · exact ⟨Or.inl p, Or.inl q⟩
    · exact ⟨Or.inr p, Or.inr q⟩
  · rintro ⟨hlo, hhi⟩
    by_cases hb : w ≤ b1
    · by_cases ha : a1 ≤ w
      · exact Or.inl ⟨ha, hb⟩
      · push_neg at ha
        -- w < a1 ≤ b2, so w ≤ b2 ; and w ≥ min a1 a2 with w < a1 forces a2 ≤ w
        have ha2 : a2 ≤ w := by rcases hlo with h | h <;> omega
        exact Or.inr ⟨ha2, by omega⟩
    · push_neg at hb
      rcases hhi with h | h
      · omega
      · have ha2 : a2 ≤ w := by rcases hlo with h' | h' <;> omega
        exact Or.inr ⟨ha2, h⟩