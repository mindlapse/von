module

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
public import Mathlib

set_option autoImplicit false

/-!
# Union of two adjacent integer intervals

The induction step of the chain lemma: two nonempty integer intervals whose row parameters satisfy **both** halves of
row intersection have *sum* intervals whose union is an integer interval. Both halves are necessary — see
`Research/Conjectures/VON-C-000255` and `VON-E-107` for two-row counterexamples to each half alone.
-/

namespace Von

/-- **Two adjacent rows.**  If two integer intervals are nonempty and their row-parameters satisfy both halves of
row intersection (`lo0 ≤ hi1` and `lo1 ≤ hi0`), then `[lo0,hi0] ∪ [lo1+1,hi1+1]` is again an integer interval. -/
public theorem two_row_union (lo0 hi0 lo1 hi1 : ℕ)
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

/-- **Union of two intersecting nonempty integer intervals.**  Given `a1 ≤ b1 ≤ …`-style nonempty intervals
`[a1,b1]`, `[a2,b2]` that intersect (both `a1 ≤ b2` and `a2 ≤ b1`), their union is the interval
`[min a1 a2, max b1 b2]`.  This is the form needed for the chain induction: the accumulated union is already an
interval, and each new row is an interval meeting it. -/
public theorem two_intervals_union (a1 b1 a2 b2 : ℕ)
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
        have ha2 : a2 ≤ w := by rcases hlo with h | h <;> omega
        exact Or.inr ⟨ha2, by omega⟩
    · push_neg at hb
      rcases hhi with h | h
      · omega
      · have ha2 : a2 ≤ w := by rcases hlo with h' | h' <;> omega
        exact Or.inr ⟨ha2, h⟩

end Von
