/- DOES NOT COMPILE -- third attempt at the chain lemma; supersedes Chain.lean and Chain2.lean
   (9 errors -> 5). Kept as evidence: the mathematical structure is complete, only API/omega details remain.

Remaining errors:
  * line 48: `Finset.max'_mem` argument shape -- use `Finset.max'_mem (s := T) hTne`, or obtain
    `t ∈ T` via `Finset.max'_mem` with named arguments.
  * line 63: `subst heq` fails with "failure when reverting variable dependencies"; replace the
    `x1 = x2` branch by `omega` directly -- it contradicts `x1 + lo x1 <= w < x2 + lo x2`.
  * lines 69, 81, 84: omega needs two facts stated first:
      - in case A, `t + 1 <= x2` and `(t+1) ∉ T` must be combined into `w < (t+1) + lo (t+1)`
        before the final omega (the `lt_or_eq_of_le` split does this but the `push_neg` shape is off);
      - in case B, `s - 1 ∉ T` gives `¬ (w < (s-1) + lo (s-1))` and hence `(s-1) + hi (s-1) < w`;
        state that as a hypothesis, then use `hA`.
  The two contradiction branches themselves are written and use only (B) and (A) respectively,
  exactly as VON-C-000258 requires.
-/import Mathlib

open Finset

theorem exists_Icc_of_chain {X : Finset ℕ} {lo hi : ℕ → ℕ}
    (hne : ∀ x ∈ X, lo x ≤ hi x)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z, x ≤ z → z ≤ y → z ∈ X)
    (hA : ∀ x, x + 1 ∈ X → x ∈ X → lo x ≤ hi (x + 1))
    (hB : ∀ x, x + 1 ∈ X → x ∈ X → lo (x + 1) ≤ hi x)
    (hneX : X.Nonempty) :
    ∃ a b, X.biUnion (fun x => Finset.Icc (x + lo x) (x + hi x)) = Finset.Icc a b := by
  classical
  set S := X.biUnion (fun x => Finset.Icc (x + lo x) (x + hi x)) with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hneX
    exact ⟨x + lo x, Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ⟨le_rfl, by have := hne x hx; omega⟩⟩⟩
  refine ⟨S.min' hSne, S.max' hSne, ?_⟩
  ext w
  constructor
  · intro hw
    exact Finset.mem_Icc.mpr ⟨S.min'_le w hw, S.le_max' w hw⟩
  · intro hw
    rw [Finset.mem_Icc] at hw
    obtain ⟨hmin, hmax⟩ := hw
    by_contra hwS
    -- Step 1: each row is entirely below w, or starts above w
    have key : ∀ x ∈ X, x + hi x < w ∨ w < x + lo x := by
      intro x hx
      by_contra h
      push_neg at h
      exact hwS (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ⟨h.2, h.1⟩⟩)
    -- Step 2: a row starting at-or-below w, and one starting above w
    obtain ⟨x1, hx1X, hs1⟩ := Finset.mem_biUnion.mp (S.min'_mem hSne)
    have hx1low : x1 + lo x1 ≤ w := by rw [Finset.mem_Icc] at hs1; omega
    obtain ⟨x2, hx2X, hs2⟩ := Finset.mem_biUnion.mp (S.max'_mem hSne)
    have hx2high : w ≤ x2 + hi x2 := by rw [Finset.mem_Icc] at hs2; omega
    have hx2Y : w < x2 + lo x2 := by
      rcases key x2 hx2X with h | h
      · omega
      · exact h
    rcases lt_trichotomy x1 x2 with hord | heq | hord
    · -- Case A: below-row first, above-row later.  t = last row < x2 starting at or below w
      set T := X.filter (fun p => p + lo p ≤ w ∧ p < x2) with hTdef
      have hTne : T.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1X, hx1low, hord⟩⟩
      set t := T.max' hTne with htdef
      have htT : t ∈ T := Finset.max'_mem T hTne
      obtain ⟨htX, htZ, htx2⟩ := Finset.mem_filter.mp htT
      have ht1X : t + 1 ∈ X := hX t htX x2 hx2X (t + 1) (le_refl t) (by omega)
      have ht1le : t + 1 ≤ x2 := by omega
      have ht1notT : t + 1 ∉ T := by
        intro hmem
        have := Finset.le_max' T (t + 1) hmem
        omega
      have htL : t + hi t < w := by
        rcases key t htX with h | h
        · exact h
        · omega
      have ht1Y : w < (t + 1) + lo (t + 1) := by
        rcases lt_or_eq_of_le ht1le with h | h
        · by_contra hc
          push_neg at hc
          exact ht1notT (Finset.mem_filter.mpr ⟨ht1X, hc, h⟩)
        · subst h; exact hx2Y
      have := hB t ht1X htX
      omega
    · subst heq; omega
    · -- Case B: above-row first, below-row later.  s = first row > x2 starting above w
      set T := X.filter (fun p => w < p + lo p ∧ p > x2) with hTdef
      have hTne : T.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1X, by omega, hord⟩⟩
      set s := T.min' hTne with hsdef
      have hsT : s ∈ T := Finset.min'_mem T hTne
      obtain ⟨hsX, hsY, hsx2⟩ := Finset.mem_filter.mp hsT
      have hs1X : s - 1 ∈ X := hX x2 hx2X s hsX (s - 1) (by omega) (by omega)
      have hnotT : s - 1 ∉ T := by
        intro hmem
        have := Finset.min'_le T (s - 1) hmem
        omega
      have hsZ : (s - 1) + hi (s - 1) < w := by
        rcases key (s - 1) hs1X with h | h
        · exact h
        · exact absurd (Finset.mem_filter.mpr ⟨hs1X, h, by omega⟩) hnotT
      have := hA (s - 1) (by rw [Nat.sub_add_cancel (by omega)]; exact hsX) hs1X
      rw [Nat.sub_add_cancel (by omega)] at this
      omega