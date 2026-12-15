/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ProfileBound

set_option autoImplicit false

/-!
# The converse: only the numerals attain the profile bound

`VON-E-202` measured that exactly five of the 65,536 trees of height `≤ 4` attain `edgeSum_le_profile_bound`, and that all five are
the von Neumann numerals `vNum 0..4` (codes `0, 1, 3, 11, 2059`).  This module proves the corresponding statement for every
hereditarily finite set:

    edgeSum t = Σ_h p_h · (Σ_{j<h} p_j)  ↔  ∃ n, t = numCode n

The mechanism: the bound is termwise (`|kids v| ≤ p_0 + … + p_{H v − 1}`), so equality of the totals forces equality of every term,
i.e. `kids v` is *all* of the levels below `v`.  That is strong enough to force the shape: two nodes of equal height would have equal
kid sets and hence equal codes, so each level has one node; every node then contains all lower levels, which is exactly
`kids (numCode n) = {numCode i : i < n}`.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The numeral's height is its argument: the level `n` is occupied and level `n + 1` is not.  Proved by induction on `n` — the
lower bound from `sup_kids` (the numeral of `n` is a child of the numeral of `n+1`), the upper bound from the profile being zero above
level `n`.  Neither direction may use `profile_pos_iff`, which would be circular here. -/
public theorem height_numCode : ∀ n : ℕ, H (numCode n) = n
  | 0 => by
      rw [numCode_zero]
      exact height_eq_zero_iff.mpr rfl
  | n + 1 => by
      have ih := height_numCode n
      have hprof : ∀ h, profile (numCode (n + 1)) h = if h ≤ n + 1 then 1 else 0 :=
        fun h => profile_of_mem_chainLevel (numCode_mem_chainLevel (n + 1)) h
      have hmem : numCode n ∈ kids (numCode (n + 1)) := by
        rw [kids_numCode]
        exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
      have hge : n + 1 ≤ H (numCode (n + 1)) := by
        have h1 := Finset.le_sup (f := fun c => H c + 1) hmem
        rw [sup_kids] at h1
        omega
      refine le_antisymm ?_ hge
      by_contra hcon
      have hgt : n + 1 < H (numCode (n + 1)) := Nat.lt_of_not_le hcon
      have hpos : 0 < profile (numCode (n + 1)) (H (numCode (n + 1))) := by
        rw [profile_pos_iff]
      rw [hprof (H (numCode (n + 1))), if_neg (by omega)] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)

/-- Every level up to the height is occupied, as a witness in the closure. -/
public theorem exists_mem_closure_height (t : ℕ) {h : ℕ} (hh : h ≤ H t) :
    ∃ w ∈ closure t, H w = h := by
  have hpos : 0 < profile t h := by
    rw [profile_pos_iff]
    exact hh
  rw [profile_eq] at hpos
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩

/-- **Equality in the profile bound is termwise**: `kids v` is exactly the set of closure members below `v`'s level. -/
public theorem kids_eq_filter_of_edgeSum_eq (t : ℕ)
    (hEq : edgeSum t = ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j))
    {v : ℕ} (hv : v ∈ closure t) :
    kids v = (closure t).filter (fun b => H b < H v) := by
  classical
  have hstep : ∀ w ∈ closure t, (kids w).card ≤ ∑ j ∈ Finset.range (H w), profile t j := by
    intro w hw
    refine le_trans (Finset.card_le_card (kids_subset_filter_lt hw)) ?_
    exact le_of_eq (card_filter_height_lt t (H w))
  have hsum : edgeSum t = (closure t).sum (fun w => ∑ j ∈ Finset.range (H w), profile t j) := by
    rw [hEq, ← sum_levels_eq_profile_bound]
  have hterms := (Finset.sum_eq_sum_iff_of_le hstep).mp ?_
  · have h1 : (kids v).card = ((closure t).filter (fun b => H b < H v)).card := by
      rw [hterms v hv, card_filter_height_lt]
    exact Finset.eq_of_subset_of_card_le (kids_subset_filter_lt hv) (le_of_eq h1.symm)
  · rw [edgeSum] at hsum
    exact hsum

/-- **Two nodes of equal height coincide**, under equality in the bound: both contain exactly the levels below, hence have equal
codes. -/
public theorem eq_of_eq_height_of_edgeSum_eq (t : ℕ)
    (hEq : edgeSum t = ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j))
    {u v : ℕ} (hu : u ∈ closure t) (hv : v ∈ closure t) (hH : H u = H v) : u = v := by
  have h1 : kids u = (closure t).filter (fun b => H b < H u) := kids_eq_filter_of_edgeSum_eq t hEq hu
  have h2 : kids v = (closure t).filter (fun b => H b < H v) := kids_eq_filter_of_edgeSum_eq t hEq hv
  have hku : code (kids u) = code (kids v) := by rw [h1, h2, hH]
  rwa [code_kids, code_kids] at hku

/-- **Every member of the closure is a numeral, and it is the numeral of its own height** — proved by strong induction on the
height, with the level-witness `exists_mem_closure_height` supplying the lower levels. -/
public theorem eq_numCode_of_profile_bound (t : ℕ)
    (hEq : edgeSum t = ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j)) :
    ∀ m, ∀ v ∈ closure t, H v = m → v = numCode m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro v hv hH
      have hkv : kids v = (closure t).filter (fun b => H b < m) := by
        rw [kids_eq_filter_of_edgeSum_eq t hEq hv, hH]
      have hvm : m ≤ H t := by
        rw [← hH]
        exact height_le_of_mem_closure hv
      have hset : (closure t).filter (fun b => H b < m) = (Finset.range m).image numCode := by
        refine Finset.ext fun b => ?_
        constructor
        · intro hb
          obtain ⟨hbA, hbH⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_image.mpr ⟨H b, Finset.mem_range.mpr hbH, (ih (H b) hbH b hbA rfl).symm⟩
        · intro hb
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          have hi' : i < m := Finset.mem_range.mp hi
          obtain ⟨w, hwA, hwH⟩ := exists_mem_closure_height t (le_trans (le_of_lt hi') hvm)
          have hw : w = numCode i := ih i hi' w hwA hwH
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [← hw]
            exact hwA
          · rw [height_numCode]
            exact hi'
      calc v = code (kids v) := (code_kids v).symm
        _ = code ((Finset.range m).image numCode) := by rw [hkv, hset]
        _ = numCode m := by
            rw [← kids_numCode m]
            exact code_kids (numCode m)

/-- **The profile bound is attained exactly by the von Neumann numerals.** The forward direction is the measurement `VON-E-202`
sharpened into a theorem; the backward direction is `edgeSum_numCode_eq_profile_bound`. -/
public theorem edgeSum_eq_profile_bound_iff (t : ℕ) :
    edgeSum t = ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j)
      ↔ ∃ n, t = numCode n := by
  constructor
  · intro hEq
    exact ⟨H t, eq_numCode_of_profile_bound t hEq (H t) t (mem_closure_iff.mpr (Subtree.self t)) rfl⟩
  · rintro ⟨n, rfl⟩
    rw [height_numCode]
    exact (edgeSum_numCode_eq_profile_bound n).symm

end Von
