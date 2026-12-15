/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.LevelChains

set_option autoImplicit false

/-!
# The level-relative full family, and the graded maximum

`VON-C-000405` observed that the ladder needs no order condition, and that `kids_lt` is used in exactly one place: to identify `full = range` as the maximum.
So a family graded by a *level function* (several nodes may share a level) is bounded not by `full` but by the family that gives each node every **lower-level**
node below it:

    levelFull lvl v = {u < v | lvl u < lvl v}.

That is a `LevelFamily` by construction — a filtered `range v`, so `kids_lt` is automatic — which means **no relabelling lemma is needed**: the graded maximum
is `total_le_levelFull`, proved by the same `total_mono` that gives `total_le_full`. With `lvl = id` its `kids` are `§F171`'s `full` (`levelFull_id_kids`), so the
graded statement generalises the chain-profile one rather than replacing it.

The hypothesis is the graded one: every child sits at a strictly lower level (`hlvl`). It says nothing about the numeric labelling, which is why the maximum is
taken over `u < v`: for a labelling that respects the level order this is exactly "every node on a lower level"; for one that does not, the labelling is what has
to change, not the theorem.
-/

@[expose] public section

namespace Von

/-- **The level-relative full family.** `v` contains every node below it whose level is lower. This is a `LevelFamily` because it is a filtered `range`. -/
public def levelFull (lvl : ℕ → ℕ) : LevelFamily where
  kids v := (Finset.range v).filter (fun u => lvl u < lvl v)
  kids_lt := by
    intro v u hu
    exact Finset.mem_range.mp (Finset.mem_of_mem_filter u hu)

@[simp] public theorem levelFull_kids (lvl : ℕ → ℕ) (v : ℕ) :
    (levelFull lvl).kids v = (Finset.range v).filter (fun u => lvl u < lvl v) := rfl

/-- **The identity level recovers `full`** (`VON-C-000393`), so the graded maximum is a genuine generalisation rather than a parallel definition. -/
public theorem levelFull_id_kids (v : ℕ) : (levelFull id).kids v = (LevelFamily.full).kids v := by
  simp [levelFull, LevelFamily.full_kids]

namespace LevelFamily

variable (F : LevelFamily)

/-- A family whose children sit at strictly lower levels is contained in its level-relative full family. -/
public theorem kids_subset_levelFull {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) (v : ℕ) :
    F.kids v ⊆ (levelFull lvl).kids v := by
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (F.kids_lt v u hu), hlvl v u hu⟩

/-- **The graded maximum.** If every child sits at a strictly lower level, the ladder is bounded by the level-relative full family's — the repeated-level analogue
of `total_le_full`, needing no relabelling. -/
public theorem total_le_levelFull {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) (r n : ℕ) :
    F.total r n ≤ (levelFull lvl).total r n :=
  total_mono (F := F) (G := levelFull lvl) (kids_subset_levelFull F hlvl) r n


/-- **Levels are bounded by the top's.** Along a chain of a family graded by `lvl`, every node's level is at most the top node's level. -/
public theorem chains_lvl_le {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) :
    ∀ {r h : ℕ} {s : Finset ℕ}, s ∈ F.chains r h → ∀ u ∈ s, lvl u ≤ lvl h := by
  intro r
  induction r with
  | zero =>
      intro h s hs u hu
      rw [chains_zero, Finset.mem_singleton] at hs
      subst hs
      rw [Finset.mem_singleton] at hu
      subst hu
      exact le_rfl
  | succ r ih =>
      intro h s hs u hu
      rw [chains_succ, Finset.mem_biUnion] at hs
      obtain ⟨j, hj, hs⟩ := hs
      rw [Finset.mem_image] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      have hjlt : lvl j < lvl h := hlvl h j hj
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact le_rfl
      · exact le_trans (ih hs' u hu') (le_of_lt hjlt)

/-- **Levels strictly increase along a chain**, so `lvl` is injective on it. This is what makes the level image of a chain a set of `r+1` distinct levels, to
which the arithmetic gap bound `Von.gap_add_card_le` applies. -/
public theorem chains_lvl_lt {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) :
    ∀ {r h : ℕ} {s : Finset ℕ}, s ∈ F.chains r h → ∀ u ∈ s, ∀ w ∈ s, u < w → lvl u < lvl w := by
  intro r
  induction r with
  | zero =>
      intro h s hs u hu w hw huw
      rw [chains_zero, Finset.mem_singleton] at hs
      subst hs
      rw [Finset.mem_singleton] at hu hw
      omega
  | succ r ih =>
      intro h s hs u hu w hw huw
      rw [chains_succ, Finset.mem_biUnion] at hs
      obtain ⟨j, hj, hs⟩ := hs
      rw [Finset.mem_image] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      have hjlt : lvl j < lvl h := hlvl h j hj
      have hble := chains_lvl_le (F := F) hlvl hs'
      -- numeric bounds for the members of s', and the numeric order `j < h`
      have hnum : ∀ a ∈ s', a ≤ j := (F.chains_card_mem hs').2.2
      have hjnum : j < h := F.kids_lt h j hj
      rcases Finset.mem_insert.mp hw with hwh | hw'
      · -- w = h
        rcases Finset.mem_insert.mp hu with hhu | hu'
        · rw [hhu, hwh] at huw
          exact absurd huw (lt_irrefl _)
        · rw [hwh]
          exact lt_of_le_of_lt (hble u hu') hjlt
      · -- w ∈ s'
        rcases Finset.mem_insert.mp hu with hhu | hu'
        · -- u = h is impossible numerically: u < w ≤ j < h
          rw [hhu] at huw
          have := hnum w hw'
          omega
        · exact ih hs' u hu' w hw' huw

/-- **The level gap of consecutive chain nodes is bounded.** If a chain of `r+1` nodes of a family graded by `lvl` is topped at `h` with `lvl h ≤ n`, then two
*consecutive* nodes of the chain differ in level by at most `n − r + 1` — because their levels are consecutive members of a set of `r+1` distinct levels all at
most `n`, and `Von.gap_add_card_le` says such a gap is at most `n − (r+1) + 2`.

This is the graded analogue of `VON-C-000395`: it is what makes a *far* level omission inert. -/
public theorem chains_lvl_gap_le {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) {r n h : ℕ}
    (hn : lvl h ≤ n) {s : Finset ℕ} (hs : s ∈ F.chains r h) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x < y) (hconsec : ∀ z ∈ s, x < z → z < y → False) :
    lvl y - lvl x + (r + 1) ≤ n + 2 := by
  classical
  have hinj : Set.InjOn lvl ↑s := by
    intro a ha b hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := chains_lvl_lt (F := F) hlvl hs a ha b hb hlt
      omega
    · have := chains_lvl_lt (F := F) hlvl hs b hb a ha hlt
      omega
  set T := s.image lvl with hT
  have hcard : T.card = r + 1 := by
    rw [hT, Finset.card_image_of_injOn hinj, (F.chains_card_mem hs).1]
  have hbound : ∀ t ∈ T, t ≤ n := by
    intro t ht
    rw [hT, Finset.mem_image] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    exact le_trans (chains_lvl_le (F := F) hlvl hs a ha) hn
  have hxT : lvl x ∈ T := by rw [hT]; exact Finset.mem_image_of_mem _ hx
  have hyT : lvl y ∈ T := by rw [hT]; exact Finset.mem_image_of_mem _ hy
  have hltT : lvl x < lvl y := chains_lvl_lt (F := F) hlvl hs x hx y hy hxy
  have hconsecT : ∀ z ∈ T, lvl x < z → z < lvl y → False := by
    intro z hz h1 h2
    rw [hT, Finset.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hxw : x < w := by
      rcases lt_or_ge x w with hlt | hge
      · exact hlt
      · have hle : lvl w ≤ lvl x := by
          rcases lt_or_eq_of_le hge with hlt' | heq'
          · exact le_of_lt (chains_lvl_lt (F := F) hlvl hs w hw x hx hlt')
          · rw [heq']
        omega
    have hwy : w < y := by
      rcases lt_or_ge w y with hlt | hge
      · exact hlt
      · have hle : lvl y ≤ lvl w := by
          rcases lt_or_eq_of_le hge with hlt' | heq'
          · exact le_of_lt (chains_lvl_lt (F := F) hlvl hs y hy w hw hlt')
          · rw [heq']
        omega
    exact hconsec w hw hxw hwy
  exact gap_add_card_le hcard hbound hxT hyT hltT hconsecT

/-- **Far level omissions are inert.** If every pair that the level-relative full family has and `F` lacks spans a level gap of at least `n − r + 2`, then the
two families have the same rung-`r` total — the graded analogue of `total_eq_full_iff`'s easy direction (`VON-C-000399`), with `n − r + 2` measured in **levels**.

The hypothesis `hle : ∀ v, lvl v ≤ v` is what bounds a chain's level image by `n`: a chain topped at `v ≤ n` has all its levels at most `lvl v ≤ n`, which is
what `chains_lvl_gap_le` needs. -/
public theorem total_eq_levelFull_of_far {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    (hle : ∀ v, lvl v ≤ v) {r n : ℕ}
    (hfar : ∀ v, v ≤ n → ∀ u, u ∈ (levelFull lvl).kids v → u ∉ F.kids v → n + 2 ≤ lvl v - lvl u + r) :
    F.total r n = (levelFull lvl).total r n := by
  classical
  have hfull_lvl : ∀ v u, u ∈ (levelFull lvl).kids v → lvl u < lvl v := by
    intro v u hu
    exact (Finset.mem_filter.mp hu).2
  have hchains : ∀ v ≤ n, F.chains r v = (levelFull lvl).chains r v := by
    intro v hv
    refine Finset.Subset.antisymm (chains_mono (kids_subset_levelFull F hlvl) r v) ?_
    intro s hs
    obtain ⟨hc, hmem, hch, hle'⟩ := (mem_chains_iff (levelFull lvl) (r := r) (h := v) (s := s)).mp hs
    refine (mem_chains_iff F (r := r) (h := v) (s := s)).mpr ⟨hc, hmem, ?_, hle'⟩
    intro x hx y hy hxy hconsec
    by_contra hmiss
    have hxy_full : x ∈ (levelFull lvl).kids y := hch x hx y hy hxy hconsec
    have hyv : y ≤ v := (chains_card_mem (F := levelFull lvl) hs).2.2 y hy
    have hfar' := hfar y (le_trans hyv hv) x hxy_full hmiss
    have hgap := chains_lvl_gap_le (F := levelFull lvl) hfull_lvl (le_trans (hle v) hv) hs hx hy hxy hconsec
    omega
  have hcount : ∀ v ≤ n, F.chainCount r v = (levelFull lvl).chainCount r v := by
    intro v hv
    rw [chainCount_eq_card_chains, chainCount_eq_card_chains, hchains v hv]
  rw [total, total]
  exact Finset.sum_congr rfl (fun v hvr => hcount v (by
    have := Finset.mem_range.mp hvr
    omega))

end LevelFamily

end Von
