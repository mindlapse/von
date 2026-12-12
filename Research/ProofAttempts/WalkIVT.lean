import Mathlib

open Relation

/-- A discrete intermediate-value theorem: if every step of a relation moves
an integer-valued function by at most one, then along any walk the function
attains every value between its value at the start and its value at the end. -/
theorem exists_reflTransGen_eq_of_le_le {α : Type*} (r : α → α → Prop) (f : α → ℕ)
    (hstep : ∀ x y, r x y → f x ≤ f y + 1 ∧ f y ≤ f x + 1) {a b : α}
    (h : Relation.ReflTransGen r a b) {n : ℕ} (h1 : f a ≤ n) (h2 : n ≤ f b) :
    ∃ c, Relation.ReflTransGen r a c ∧ f c = n := by
  revert h1 h2
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro h1 h2
      exact ⟨_, Relation.ReflTransGen.refl, le_antisymm h1 h2⟩
  | head hab hbc ih =>
      rename_i a' c'
      intro h1 h2
      by_cases hcn : f c' ≤ n
      · obtain ⟨d, hd, hfd⟩ := ih hcn h2
        exact ⟨d, hd.head hab, hfd⟩
      · push_neg at hcn
        have hle : f c' ≤ f a' + 1 := (hstep a' c' hab).2
        have : f a' = n := by omega
        exact ⟨_, Relation.ReflTransGen.refl, this⟩
