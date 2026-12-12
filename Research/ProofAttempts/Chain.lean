/- DOES NOT COMPILE -- kept as obstruction evidence (VON-C-000257).

The partition proof of exists_Icc_of_chain is correct in outline but the formalisation ran into the
boundary cases min X and max X, where the "least row starting above w" may have no predecessor in X.
Four errors remain:
  1. line 33: push_neg produces `w <= x + hi x ∧ x + lo x <= w`, so the pair order is (h.2, h.1).
  2. line 55: `x1 < y` is NOT derivable -- y is minimal in Y, which says nothing about elements outside Y;
     x1 may lie above y. The proof needs the consecutive pair (z, z+1) with z ∈ L and z+1 ∈ R, whose
     existence needs a case split on whether y = min X.
  3. line 63: `Finset.exists_minimal` does not return the shape used here.
  4. line 70: omega cannot close the final step without the `≤ w` bound on row z.
The corrected argument (VON-C-000257) handles both boundary cases; the arithmetic in each is
`(z+1) + lo (z+1) <= z + hi z + 1` by (B), together with `z + hi z < w` or `w < z + lo z`.
-/import Mathlib

open Finset

/-- **Chain lemma**: nonempty row intervals over an interval of indices, with consecutive rows intersecting,
have an interval as their union.  Partition proof. -/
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
    -- every row is entirely below or entirely above w
    have key : ∀ x ∈ X, x + hi x < w ∨ w < x + lo x := by
      intro x hx
      by_contra h
      push_neg at h
      exact hwS (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ⟨h.1, h.2⟩⟩)
    -- a row starting at or below w exists
    obtain ⟨x1, hx1X, hs1⟩ := Finset.mem_biUnion.mp (S.min'_mem hSne)
    have hx1low : x1 + lo x1 ≤ w := by rw [Finset.mem_Icc] at hs1; omega
    -- a row starting above w exists
    obtain ⟨x2, hx2X, hs2⟩ := Finset.mem_biUnion.mp (S.max'_mem hSne)
    have hx2high : w ≤ x2 + hi x2 := by rw [Finset.mem_Icc] at hs2; omega
    have hx2R : w < x2 + lo x2 := by
      rcases key x2 hx2X with h | h
      · omega
      · exact h
    -- Y = rows starting above w
    set Y := X.filter (fun x => w < x + lo x) with hYdef
    have hYne : Y.Nonempty := ⟨x2, Finset.mem_filter.mpr ⟨hx2X, hx2R⟩⟩
    obtain ⟨y, hyY, hyMin⟩ := Finset.exists_minimal (s := Y) hYne
    obtain ⟨hyX, hyR⟩ := Finset.mem_filter.mp hyY
    have hx1notY : x1 ∉ Y := by
      intro h
      have := (Finset.mem_filter.mp h).2
      omega
    have hyne : y ≠ x1 := by
      intro h; rw [h] at hyR; omega
    have hlt : x1 < y := by omega
    -- predecessor
    have hpredX : y - 1 ∈ X := by
      sorry
    have hpredL : (y - 1) + hi (y - 1) < w := by
      have : y - 1 ∉ Y := by
        intro h
        have h2 := (Finset.mem_filter.mp h).2
        have h3 : y ≤ y - 1 := hyMin (Finset.mem_filter.mpr ⟨hpredX, h2⟩)
        omega
      rcases key (y - 1) hpredX with h | h
      · exact h
      · exact absurd (Finset.mem_filter.mpr ⟨hpredX, h⟩) this
    -- intersection + arithmetic
    have hB' : lo y ≤ hi (y - 1) := by
      have := hB (y - 1) (by omega) hpredX
      rwa [Nat.sub_add_cancel (by omega)] at this
    have : y + lo y ≤ (y - 1) + hi (y - 1) + 1 := by
      have : y + lo y ≤ y + hi (y - 1) := by omega
      omega
    omega