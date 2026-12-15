/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.NumeralFibre

set_option autoImplicit false

/-!
# The profile bounds the edge count

`VON-P-009` studies the level profile `p_h = #{c ∈ closure t : H c = h}` and `VON-P-010` the edge count `E = Σ_v |kids v|`, as
separate invariants.  This module joins them: a child of a node of height `h` has height `< h`, so the children of a node are
confined to the levels below it and

    E ≤ Σ_h p_h · (p_0 + … + p_{h−1}),

which is `C(width,2)` when all the mass sits at the top (a chain profile) and much smaller for a deep, thin tree.  The bound is
sharp, and the von Neumann numeral attains it at every `n`.

No dependent types are involved: `closure t` is a `Finset ℕ`, the level fibres are `Finset.filter`s on it, and the regrouping is
`Finset.sum_fiberwise_of_maps_to`.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- A member of the closure never sits above the root (`height_subtree_le`, restated for `closure`). -/
public theorem height_le_of_mem_closure {v t : ℕ} (hv : v ∈ closure t) : H v ≤ H t :=
  height_subtree_le (mem_closure_iff.mp hv)

/-- **The levels below `h` are counted by the profile up to `h`**: the closure's members of height `< h` are the union of the level
fibres `0, …, h−1`. -/
public theorem card_filter_height_lt (t h : ℕ) :
    ((closure t).filter (fun b => H b < h)).card = ∑ j ∈ Finset.range h, profile t j := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hunion : (closure t).filter (fun b => H b < h + 1)
          = (closure t).filter (fun b => H b < h) ∪ (closure t).filter (fun b => H b = h) := by
        refine Finset.ext fun b => ?_
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h1, h3⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, by omega⟩
      rw [hunion, Finset.card_union_of_disjoint]
      · rw [profile_eq]
      · rw [Finset.disjoint_left]
        intro b hb hb'
        simp only [Finset.mem_filter] at hb hb'
        omega

/-- A child of `v` lies in the closure and strictly below `v`'s level. -/
public theorem kids_subset_filter_lt {v t : ℕ} (hv : v ∈ closure t) :
    kids v ⊆ (closure t).filter (fun b => H b < H v) := by
  intro b hb
  exact Finset.mem_filter.mpr ⟨kids_subset_closure hv hb, locallyFiniteHeight_lt hb⟩

/-- **The per-node allowance, summed**: the closure's total of `p_0 + … + p_{H v − 1}` over its members *is* the profile bound.
This is the identity that makes the bound an identity's two sides, and the converse (`edgeSum_eq_profile_bound_iff`) needs it as a
rewrite, so it is stated separately rather than inline. -/
public theorem sum_levels_eq_profile_bound (t : ℕ) :
    (closure t).sum (fun v => ∑ j ∈ Finset.range (H v), profile t j)
      = ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j) := by
  classical
  have hmaps : ∀ v ∈ closure t, H v ∈ Finset.range (H t + 1) := by
    intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (height_le_of_mem_closure hv))
  have hfib : (∑ h ∈ Finset.range (H t + 1),
        ∑ v ∈ (closure t).filter (fun v => H v = h), ∑ j ∈ Finset.range (H v), profile t j)
      = (closure t).sum (fun v => ∑ j ∈ Finset.range (H v), profile t j) :=
    Finset.sum_fiberwise_of_maps_to (s := closure t) (t := Finset.range (H t + 1))
      (g := fun v => H v) hmaps (fun v => ∑ j ∈ Finset.range (H v), profile t j)
  have hinner : ∀ h ∈ Finset.range (H t + 1),
      (∑ v ∈ (closure t).filter (fun v => H v = h), ∑ j ∈ Finset.range (H v), profile t j)
        = profile t h * (∑ j ∈ Finset.range h, profile t j) := by
    intro h _
    rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]), Finset.sum_const,
      smul_eq_mul, profile_eq]
  rw [← hfib]
  exact Finset.sum_congr rfl hinner

/-- **The profile bound**: the edge count is at most the number of level-below-level pairs the profile allows. -/
public theorem edgeSum_le_profile_bound (t : ℕ) :
    edgeSum t ≤ ∑ h ∈ Finset.range (H t + 1), profile t h * (∑ j ∈ Finset.range h, profile t j) := by
  classical
  have hstep : ∀ v ∈ closure t, (kids v).card ≤ ∑ j ∈ Finset.range (H v), profile t j := by
    intro v hv
    refine le_trans (Finset.card_le_card (kids_subset_filter_lt hv)) ?_
    exact le_of_eq (card_filter_height_lt t (H v))
  have hE : edgeSum t ≤ (closure t).sum (fun v => ∑ j ∈ Finset.range (H v), profile t j) := by
    rw [edgeSum]
    exact Finset.sum_le_sum hstep
  rw [sum_levels_eq_profile_bound] at hE
  exact hE

/-- **The bound is attained**: the von Neumann numeral has the chain profile, and both sides equal `(n+1).choose 2`. -/
public theorem edgeSum_numCode_eq_profile_bound (n : ℕ) :
    ∑ h ∈ Finset.range (n + 1), profile (numCode n) h * (∑ j ∈ Finset.range h, profile (numCode n) j)
      = edgeSum (numCode n) := by
  have hprof : ∀ h, profile (numCode n) h = if h ≤ n then 1 else 0 :=
    fun h => profile_of_mem_chainLevel (numCode_mem_chainLevel n) h
  have hterm : ∀ h ∈ Finset.range (n + 1),
      profile (numCode n) h * (∑ j ∈ Finset.range h, profile (numCode n) j) = h := by
    intro h hh
    have hle : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have h1 : profile (numCode n) h = 1 := by rw [hprof]; simp [hle]
    have h2 : (∑ j ∈ Finset.range h, profile (numCode n) j) = h := by
      rw [Finset.sum_congr rfl (fun j hj => ?_), Finset.sum_const, smul_eq_mul, mul_one]
      · simp
      · rw [hprof]
        have : j ≤ n := le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hle
        simp [this]
    rw [h1, h2, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_id, edgeSum_numCode, Nat.choose_two_right]

end Von
