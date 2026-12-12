/- DOES NOT COMPILE -- fourth attempt. Error counts across attempts: Chain 4, Chain2 9, Chain3 5, Chain4 6.
   The count stopped shrinking, which is the signal recorded in VON-C-000259: a monolithic proof of this shape
   should be factored into helper lemmas instead of patched again.

   Remaining errors (all `Finset` API / omega-context, no mathematics):
     * 46: `S.min'_mem hSne` argument shape (`(s := S)`).
     * 64, 67: omega lacks the inequality linking `T.max' hTne + 1` to `x2` after the `lt_or_eq_of_le` split.
     * 80, 81: `lt_or_eq_of_le` split plus `Nat.sub_add_cancel` rewrite order in case B.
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
    have key : ∀ x ∈ X, x + hi x < w ∨ w < x + lo x := by
      intro x hx
      by_contra h
      push_neg at h
      exact hwS (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ⟨h.2, h.1⟩⟩)
    obtain ⟨x1, hx1X, hs1⟩ := Finset.mem_biUnion.mp (S.min'_mem hSne)
    have hx1low : x1 + lo x1 ≤ w := by rw [Finset.mem_Icc] at hs1; omega
    obtain ⟨x2, hx2X, hs2⟩ := Finset.mem_biUnion.mp (S.max'_mem hSne)
    have hx2high : w ≤ x2 + hi x2 := by rw [Finset.mem_Icc] at hs2; omega
    have hx2Y : w < x2 + lo x2 := by
      rcases key x2 hx2X with h | h
      · omega
      · exact h
    rcases lt_trichotomy x1 x2 with hord | heq | hord
    · -- Case A: (B) contradicts
      set T := X.filter (fun p => p + lo p ≤ w ∧ p < x2) with hTdef
      have hTne : T.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1X, hx1low, hord⟩⟩
      have htT : T.max' hTne ∈ T := T.max'_mem hTne
      obtain ⟨htX, htZ, htx2⟩ := Finset.mem_filter.mp htT
      have ht1X : T.max' hTne + 1 ∈ X :=
        hX _ htX x2 hx2X _ (le_refl _) (by omega)
      have htL : T.max' hTne + hi (T.max' hTne) < w := by
        rcases key _ htX with h | h
        · exact h
        · omega
      have hnotT : T.max' hTne + 1 ∉ T := by
        intro hmem
        have hle := Finset.le_max' T _ hmem
        have h2 := (Finset.mem_filter.mp hmem).2.2
        omega
      have ht1Y : w < (T.max' hTne + 1) + lo (T.max' hTne + 1) := by
        rcases lt_or_eq_of_le (show T.max' hTne + 1 ≤ x2 by omega) with h | h
        · by_contra hc
          push_neg at hc
          exact hnotT (Finset.mem_filter.mpr ⟨ht1X, hc, h⟩)
        · rw [h]; exact hx2Y
      have := hB _ ht1X htX
      omega
    · omega
    · -- Case B: (A) contradicts
      set T := X.filter (fun p => w < p + lo p ∧ p > x2) with hTdef
      have hTne : T.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1X, by omega, hord⟩⟩
      have hsT : T.min' hTne ∈ T := T.min'_mem hTne
      obtain ⟨hsX, hsY, hsx2⟩ := Finset.mem_filter.mp hsT
      have hpredX : T.min' hTne - 1 ∈ X :=
        hX x2 hx2X _ hsX _ (by omega) (by omega)
      have hnotT : T.min' hTne - 1 ∉ T := by
        intro hmem
        have hle := Finset.min'_le T _ hmem
        have h2 := (Finset.mem_filter.mp hmem).2.2
        omega
      have hpredZ : (T.min' hTne - 1) + hi (T.min' hTne - 1) < w := by
        rcases key _ hpredX with h | h
        · exact h
        · exact absurd (Finset.mem_filter.mpr ⟨hpredX, h, by omega⟩) hnotT
      have hA' : lo (T.min' hTne - 1 + 1) ≤ hi (T.min' hTne - 1) := hA _ (by omega) hpredX
      rw [Nat.sub_add_cancel (by omega)] at hA'
      omega