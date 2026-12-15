/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.Combinatorics.LayerCake

set_option autoImplicit false

/-!
# How far apart can consecutive levels be?

`VON-C-000394` measured that on a level family of height `n`, omitting the edge `j → h` from the full family leaves rung `r` unchanged
exactly when `h − j ≥ n − r + 3`, and explained why: a chain of `K` nodes has `K − 1` gaps, each at least `1`, so one huge gap cannot fit.
This module proves the arithmetic half of that explanation, in a form with no families, codes or ladders in it:

**if `s` is a set of `K` levels all `≤ n`, and `x < y` are *consecutive* members of `s`, then `y − x + K ≤ n + 2`** —
that is, `y − x ≤ n − K + 2`.

So a gap of `n − K + 3` or more is impossible between consecutive members of a `K`-element set of levels bounded by `n`: an edge that spans
such a gap lies on no chain of `K` nodes at all, which is why omitting it is inert (`VON-C-000394`).

The proof is a four-way partition — elements below `x`, the two endpoints, elements above `y`, and nothing strictly between — giving
`K = |{z < x}| + |{z > y}| + 2 ≤ x + (n − y) + 2`.
-/

@[expose] public section

namespace Von

/-- **The gap bound.** In a set of `K` levels bounded above by `n`, consecutive members differ by at most `n − K + 2`. -/
public theorem gap_add_card_le {s : Finset ℕ} {n K : ℕ} (hcard : s.card = K)
    (hmax : ∀ a ∈ s, a ≤ n) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hconsec : ∀ z ∈ s, x < z → z < y → False) :
    y - x + K ≤ n + 2 := by
  classical
  set A := s.filter (fun z => z < x) with hA
  set B := s.filter (fun z => y < z) with hB
  have hmemA : ∀ z, z ∈ A → z ∈ s ∧ z < x := by
    intro z hz
    rw [hA] at hz
    exact Finset.mem_filter.mp hz
  have hmemB : ∀ z, z ∈ B → z ∈ s ∧ y < z := by
    intro z hz
    rw [hB] at hz
    exact Finset.mem_filter.mp hz
  have hpart : A ∪ {x} ∪ {y} ∪ B = s := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (((hz | rfl) | rfl) | hz)
      · exact (hmemA z hz).1
      · exact hx
      · exact hy
      · exact (hmemB z hz).1
    · intro hz
      by_cases h1 : z < x
      · exact Or.inl (Or.inl (Or.inl (by rw [hA]; exact Finset.mem_filter.mpr ⟨hz, h1⟩)))
      · by_cases h2 : z = x
        · exact Or.inl (Or.inl (Or.inr h2))
        · by_cases h3 : z = y
          · exact Or.inl (Or.inr h3)
          · by_cases h4 : y < z
            · exact Or.inr (by rw [hB]; exact Finset.mem_filter.mpr ⟨hz, h4⟩)
            · exact (hconsec z hz (by omega) (by omega)).elim
  have hdisj3 : Disjoint A {x} := by
    rw [Finset.disjoint_left]
    intro z hz hzx
    have h1 := (hmemA z hz).2
    simp only [Finset.mem_singleton] at hzx
    omega
  have hdisj2 : Disjoint (A ∪ {x}) {y} := by
    rw [Finset.disjoint_left]
    intro z hz hzy
    simp only [Finset.mem_union, Finset.mem_singleton] at hz hzy
    rcases hz with hz | rfl
    · have h1 := (hmemA z hz).2
      omega
    · omega
  have hdisjB : Disjoint (A ∪ {x} ∪ {y}) B := by
    rw [Finset.disjoint_left]
    intro z hz hzB
    have hB2 := (hmemB z hzB).2
    simp only [Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with (hz | rfl) | rfl
    · have h1 := (hmemA z hz).2
      omega
    · omega
    · omega
  have hcardA : A.card ≤ x := by
    have hsub : A ⊆ Finset.range x := by
      intro z hz
      exact Finset.mem_range.mpr (hmemA z hz).2
    calc A.card ≤ (Finset.range x).card := Finset.card_le_card hsub
      _ = x := Finset.card_range x
  have hcardB : B.card ≤ n - y := by
    have hsub : B ⊆ Finset.Ioc y n := by
      intro z hz
      have h1 := (hmemB z hz).1
      have h2 := (hmemB z hz).2
      exact Finset.mem_Ioc.mpr ⟨h2, hmax z h1⟩
    calc B.card ≤ (Finset.Ioc y n).card := Finset.card_le_card hsub
      _ = n - y := Nat.card_Ioc y n
  have hc1 : (A ∪ {x}).card = A.card + 1 := by
    rw [Finset.card_union_of_disjoint hdisj3, Finset.card_singleton]
  have hc2 : (A ∪ {x} ∪ {y}).card = A.card + 1 + 1 := by
    rw [Finset.card_union_of_disjoint hdisj2, hc1, Finset.card_singleton]
  have hc3 : (A ∪ {x} ∪ {y} ∪ B).card = A.card + 1 + 1 + B.card := by
    rw [Finset.card_union_of_disjoint hdisjB, hc2]
  have hK : K = A.card + B.card + 2 := by
    have hs : s.card = A.card + 1 + 1 + B.card := by
      rw [← hpart]
      exact hc3
    omega
  have hyn : y ≤ n := hmax y hy
  have h1 : A.card + B.card ≤ x + (n - y) := by omega
  have h2 : y + (A.card + B.card) ≤ n + x := by omega
  omega

/-- **A large gap is impossible.** No set of `K` levels bounded by `n` has consecutive members `x < y` with `y − x + K ≥ n + 3`, i.e. with a
gap of `n − K + 3` or more. This is the form `VON-C-000394` uses: an edge spanning such a gap lies on no chain of `K` nodes. -/
public theorem not_gap_add_card_ge {s : Finset ℕ} {n K : ℕ} (hcard : s.card = K)
    (hmax : ∀ a ∈ s, a ≤ n) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hconsec : ∀ z ∈ s, x < z → z < y → False) (hgap : n + 3 ≤ y - x + K) : False := by
  have h := gap_add_card_le hcard hmax hx hy hxy hconsec
  omega

/-- **The converse: near gaps are realisable.** If `j < h ≤ n` and the gap fits — stated as `h + K ≤ n + j + 2`, equivalent to `h − j ≤ n − K + 2`
when `j < h` — then some set of `K` levels all `≤ n` has `j` and `h` as consecutive members. So the bound of `gap_add_card_le` is attained, not merely
valid, which is what makes `VON-C-000394`'s free-pair criterion an equality rather than an inequality. -/
public theorem exists_consecutive_of_gap {j h n K : ℕ} (hjh : j < h) (hhn : h ≤ n) (hK : 2 ≤ K)
    (hgap : h + K ≤ n + j + 2) :
    ∃ s : Finset ℕ, s.card = K ∧ (∀ a ∈ s, a ≤ n) ∧ j ∈ s ∧ h ∈ s ∧
      (∀ z ∈ s, j < z → z < h → False) := by
  classical
  set i := min j (K - 2) with hi
  have hile : i ≤ K - 2 := min_le_right j (K - 2)
  have hij : i ≤ j := min_le_left j (K - 2)
  have htop : h + (K - 2 - i) ≤ n := by
    by_cases hle : j ≤ K - 2
    · have hmin : i = j := by rw [hi]; exact min_eq_left hle
      rw [hmin]
      omega
    · have hmin : i = K - 2 := by
        rw [hi]
        exact min_eq_right (by omega)
      rw [hmin]
      omega
  refine ⟨Finset.Ico (j - i) j ∪ {j} ∪ {h} ∪ Finset.Ico (h + 1) (h + 1 + (K - 2 - i)),
    ?_, ?_, ?_, ?_, ?_⟩
  · have hdisj1 : Disjoint (Finset.Ico (j - i) j) {j} := by
      rw [Finset.disjoint_left]
      intro z hz hzj
      simp only [Finset.mem_Ico] at hz
      simp only [Finset.mem_singleton] at hzj
      omega
    have hdisj2 : Disjoint (Finset.Ico (j - i) j ∪ {j}) {h} := by
      rw [Finset.disjoint_left]
      intro z hz hzh
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hz hzh
      omega
    have hdisj3 : Disjoint (Finset.Ico (j - i) j ∪ {j} ∪ {h}) (Finset.Ico (h + 1) (h + 1 + (K - 2 - i))) := by
      rw [Finset.disjoint_left]
      intro z hz hzB
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hz hzB
      omega
    have hc1 : (Finset.Ico (j - i) j ∪ {j}).card = i + 1 := by
      rw [Finset.card_union_of_disjoint hdisj1, Nat.card_Ico, Finset.card_singleton]
      omega
    have hc2 : (Finset.Ico (j - i) j ∪ {j} ∪ {h}).card = i + 1 + 1 := by
      rw [Finset.card_union_of_disjoint hdisj2, hc1, Finset.card_singleton]
    rw [Finset.card_union_of_disjoint hdisj3, hc2, Nat.card_Ico]
    omega
  · intro a ha
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at ha
    rcases ha with ((ha | rfl) | rfl) | ha
    · omega
    · omega
    · exact hhn
    · omega
  · exact Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self j)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self h))
  · intro z hz h1 h2
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hz
    rcases hz with ((hz | rfl) | rfl) | hz
    · omega
    · omega
    · omega
    · omega

end Von
