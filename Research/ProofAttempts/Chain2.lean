/- DOES NOT COMPILE -- first formalisation attempt at VON-C-000258's crossing-pair proof. Kept as evidence.

The mathematics is settled (-000258); this file records exactly where the Lean work stands so the next
attempt starts from the error list rather than from scratch. Nine errors, in two groups:

MECHANICAL (API shape):
  * line 54: `Finset.exists_maximal` does not have the `⟨t, htT, htmax⟩` shape used; check its signature
    (`∃ a ∈ s, ∀ b ∈ s, a ≤ b → b = a`-style) and destructure accordingly.
  * line 64: invalid `▸` -- the `Nat.succ_le_of_lt ... ▸ ...` rewrite is malformed; state the goal
    `t + 1 < x2 ∨ t + 1 = x2` with `Nat.lt_or_eq_of_le` and handle both branches explicitly.

OMEGA (missing hypotheses, not missing arithmetic):
  * lines 55, 67, 69, 71: omega cannot close. In each case the needed fact is present but not yet in the
    local context as a hypothesis -- e.g. that `t + 1 ∉ T` implies `x2 ≤ t + 1` (from maximality within the
    filtered set) and that `t - 1 ∈ T` implies `x2 ≤ t - 1`. Extract those before calling omega.

The proof structure (Steps 1--4 of -000258) is unchanged and the two contradiction branches are already
written; what remains is bookkeeping around `Finset.filter`/`exists_maximal`/`exists_minimal`.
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
    -- Step 1
    have key : ∀ x ∈ X, (x + lo x ≤ w ∧ x + hi x < w) ∨ w < x + lo x := by
      intro x hx
      by_cases h : x + lo x ≤ w
      · left
        refine ⟨h, ?_⟩
        by_contra hc
        push_neg at hc
        exact hwS (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ⟨h, hc⟩⟩)
      · right; omega
    -- Step 2
    obtain ⟨x1, hx1X, hs1⟩ := Finset.mem_biUnion.mp (S.min'_mem hSne)
    have hx1low : x1 + lo x1 ≤ w := by rw [Finset.mem_Icc] at hs1; omega
    obtain ⟨x2, hx2X, hs2⟩ := Finset.mem_biUnion.mp (S.max'_mem hSne)
    have hx2high : w ≤ x2 + hi x2 := by rw [Finset.mem_Icc] at hs2; omega
    have hx2Y : w < x2 + lo x2 := by
      rcases key x2 hx2X with ⟨-, h⟩ | h
      · omega
      · exact h
    -- Step 3: crossing pair
    by_cases hord : x1 < x2
    · -- below then above: z = x1 ∈ Z, y = x2 ∈ Y; take t = last Z-element < x2
      set T := X.filter (fun p => p + lo p ≤ w ∧ p < x2) with hTdef
      have hTne : T.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1X, hx1low, hord⟩⟩
      obtain ⟨t, htT, htmax⟩ := Finset.exists_maximal (s := T) hTne
      obtain ⟨htX, htZ, htx2⟩ := Finset.mem_filter.mp htT
      have ht1X : t + 1 ∈ X := by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt htx2) with h | h
        · exact hX t htX x2 hx2X (t + 1) (le_refl _) (by omega)
        · omega
      have ht1notT : ¬ (t + 1 ∈ T) := by
        intro hmem
        have := htmax hmem (by omega)
        omega
      -- so t+1 starts above w, i.e. w < (t+1) + lo (t+1)
      have ht1Y : w < (t + 1) + lo (t + 1) := by
        by_contra hc
        push_neg at hc
        exact ht1notT (Finset.mem_filter.mpr ⟨ht1X, hc, Nat.lt_or_eq_of_le (Nat.succ_le_of_lt htx2) ▸ by omega⟩)
      -- contradiction via (B)
      have hB' := hB t ht1X htX
      omega
    · -- above then below
      have hlt : x2 < x1 := by omega
      set T := X.filter (fun p => w < p + lo p ∧ p > x2) with hTdef
      have hTne : T.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1X, by omega, hlt⟩⟩
      obtain ⟨t, htT, htmin⟩ := Finset.exists_minimal (s := T) hTne
      obtain ⟨htX, htY, htx2⟩ := Finset.mem_filter.mp htT
      -- t - 1 ∈ X
      have hpred : t - 1 ∈ X := by
        have := hX x2 hx2X t htX (t - 1) (by omega) (by omega)
        exact this
      have hprednotY : ¬ (w < (t - 1) + lo (t - 1)) := by
        intro hc
        have hmem : t - 1 ∈ T := Finset.mem_filter.mpr ⟨hpred, hc, by omega⟩
        have := htmin hmem
        omega
      have hpredZ : (t - 1) + hi (t - 1) < w := by
        rcases key (t - 1) hpred with ⟨-, h⟩ | h
        · exact h
        · exact absurd h hprednotY
      -- contradiction via (A)
      have hA' : lo t ≤ hi (t - 1) := by
        have := hA (t - 1) (by omega) hpred
        rwa [Nat.sub_add_cancel (by omega)] at this
      omega