import Mathlib

open Finset

/-- Two rows crossing `w` in the order below-then-above contradict (B). -/
theorem below_then_above_false {t lo' hiT w : ℕ}
    (h1 : t + hiT < w) (h2 : w < (t + 1) + lo') (h3 : lo' ≤ hiT) : False := by omega

/-- Two rows crossing `w` in the order above-then-below contradict (A). -/
theorem above_then_below_false {t loT hi' w : ℕ}
    (h1 : w < t + loT) (h2 : (t + 1) + hi' < w) (h3 : loT ≤ hi') : False := by omega

/-- A row is either entirely below `w` or starts above it. -/
theorem row_below_or_above {a b w : ℕ} (h : ¬ (b ≤ w ∧ w ≤ a)) : a < w ∨ w < b := by omega

/-- **Crossing pair.**  Over an interval `X`, a predicate and its negation that are both realised are realised
on *consecutive* elements: some `t` with `t, t+1 ∈ X`, one satisfying `P` and the other not. -/
theorem exists_crossing_pair {X : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z, x ≤ z → z ≤ y → z ∈ X)
    (hpos : ∃ x ∈ X, P x) (hneg : ∃ x ∈ X, ¬ P x) :
    ∃ t, t ∈ X ∧ t + 1 ∈ X ∧ ((P t ∧ ¬ P (t + 1)) ∨ (¬ P t ∧ P (t + 1))) := by
  classical
  obtain ⟨x, hxX, hxP⟩ := hpos
  obtain ⟨y, hyX, hyN⟩ := hneg
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · -- x < y : take the last P-element below y
    set T := X.filter (fun p => P p ∧ p < y) with hTdef
    have hTne : T.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxX, hxP, hxy⟩⟩
    have htT : T.max' hTne ∈ T := T.max'_mem hTne
    obtain ⟨htX, htP, hty⟩ := Finset.mem_filter.mp htT
    have ht1X : T.max' hTne + 1 ∈ X :=
      hX (T.max' hTne) htX y hyX (T.max' hTne + 1) (by omega) (by omega)
    have ht1le : T.max' hTne + 1 ≤ y := by omega
    have hnot : ¬ P (T.max' hTne + 1) := by
      intro hc
      rcases lt_or_eq_of_le ht1le with h | h
      · have hmem : T.max' hTne + 1 ∈ T := Finset.mem_filter.mpr ⟨ht1X, hc, h⟩
        have := Finset.le_max' T _ hmem
        omega
      · rw [h] at hc; exact hyN hc
    exact ⟨_, htX, ht1X, Or.inl ⟨htP, hnot⟩⟩
  · subst hxy; exact absurd hxP hyN
  · -- y < x : take the first P-element above y
    set T := X.filter (fun p => P p ∧ y < p) with hTdef
    have hTne : T.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxX, hxP, hxy⟩⟩
    obtain ⟨hsX, hsP, hsy⟩ := Finset.mem_filter.mp (T.min'_mem hTne)
    have h1 : T.min' hTne - 1 + 1 = T.min' hTne := Nat.sub_add_cancel (by omega)
    have hpred : T.min' hTne - 1 ∈ X := by
      rw [← h1]; exact hX y hyX _ hsX _ (by omega) (by omega)
    have hnot : ¬ P (T.min' hTne - 1) := by
      intro hc
      have hne : T.min' hTne - 1 ≠ y := by
        intro h; exact hyN (h ▸ hc)
      have hmem : T.min' hTne - 1 ∈ T := Finset.mem_filter.mpr ⟨hpred, hc, by omega⟩
      have := Finset.min'_le T _ hmem
      omega
    exact ⟨T.min' hTne - 1, hpred, by rw [h1]; exact hsX, Or.inr ⟨hnot, by rw [h1]; exact hsP⟩⟩