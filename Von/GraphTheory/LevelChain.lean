/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.LevelEdge

set_option autoImplicit false

/-!
# Chains through a near omission in a levelled family

The last measured gap in the plateau programme is the **dead** case: an omission whose level gap is small but which lies on no chain, so adding it changes
nothing (`VON-C-000401`). The point of this module is that no repair is needed. `levelFull lvl` is the largest family on its node set, so a chain that
`levelFull lvl` has and `F` lacks already separates the totals strictly (`total_lt_levelFull_of_chain`, from the general `total_lt_of_mem_chains`). Deadness is
then irrelevant: the witnessing chain is built inside `levelFull lvl`, without asking anything of `F`.

Building that chain needs a node at every level, so the hypotheses are a label-monotone level function (`u < v → lvl u ≤ lvl v`), a `pick` selecting the *top* node
of each level, and a height bound `pick k ≤ n`:

* `lt_of_lvl_lt` — `lvl a < lvl b → a < b`;
* `pick_le_pick` — `pick` is monotone;
* **`pick_lt_iff`** — `pick k < a ↔ k < lvl a`;
* `pick_injOn_Ico` — `pick` is injective, so a level interval becomes a block of that many nodes.
-/

@[expose] public section

namespace Von

section LevelPick

variable {lvl pick : ℕ → ℕ}

/-- **Numeric order follows level order.** With `lvl` label-monotone, a strictly lower level means a strictly smaller node. -/
public theorem lt_of_lvl_lt (hmono : ∀ u v, u < v → lvl u ≤ lvl v) {a b : ℕ} (h : lvl a < lvl b) : a < b := by
  by_contra hcon
  have hle : b ≤ a := by omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · have := hmono b a hlt
    omega
  · rw [← heq] at h
    omega

/-- **`pick` is monotone**, as soon as it lands on consecutive levels. -/
public theorem pick_le_pick (hmono : ∀ u v, u < v → lvl u ≤ lvl v) (hpick : ∀ k, lvl (pick k) = k)
    {k l : ℕ} (h : k ≤ l) : pick k ≤ pick l := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (lt_of_lvl_lt hmono (by rw [hpick k, hpick l]; exact hlt))
  · rw [heq]

/-- **The translation lemma.** If `pick k` is the *top* node of level `k`, then `pick k < a` exactly when `k < lvl a`.

The "top of its level" hypothesis is needed: with several nodes at one level, an arbitrary node of that level can lie below a node of the *same* level, and the
equivalence then fails. This lemma is a true statement about occupied profiles and is kept for that reason, but the characterisation below does **not** use it:
`lt_of_lvl_lt` supplies every implication the construction needs, so no "top of its level" hypothesis appears in `total_eq_levelFull_iff`. -/
public theorem pick_lt_iff (hmono : ∀ u v, u < v → lvl u ≤ lvl v) (hpick : ∀ k, lvl (pick k) = k)
    (hmax : ∀ k a, lvl a = k → a ≤ pick k) {k a : ℕ} :
    pick k < a ↔ k < lvl a := by
  constructor
  · intro h
    by_contra hcon
    have hle : lvl a ≤ k := by omega
    have h1 : a ≤ pick (lvl a) := hmax (lvl a) a rfl
    have h2 : pick (lvl a) ≤ pick k := pick_le_pick hmono hpick hle
    omega
  · intro h
    by_contra hcon
    have hle : a ≤ pick k := not_lt.mp hcon
    have h1 : lvl a ≤ lvl (pick k) := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hmono a (pick k) hlt
      · rw [heq]
    rw [hpick k] at h1
    omega

/-- **`pick` is injective** — it recovers the level, and the level recovers the index. -/
public theorem pick_inj (hpick : ∀ k, lvl (pick k) = k) : Function.Injective pick := by
  intro k l heq
  have h := congrArg lvl heq
  rw [hpick k, hpick l] at h
  exact h

/-- **`pick` is injective on a level interval**, so an interval of `m` levels becomes a block of `m` nodes. -/
public theorem pick_injOn_Ico (hpick : ∀ k, lvl (pick k) = k) (a b : ℕ) :
    Set.InjOn pick ↑(Finset.Ico a b) :=
  fun _ _ _ _ heq => pick_inj hpick heq

end LevelPick

namespace LevelFamily

variable (F : LevelFamily)

/-- **A chain in the full family that `F` lacks separates the totals strictly.** No repair argument is needed: exhibit the chain, and `total_lt_of_mem_chains`
does the rest. -/
public theorem total_lt_levelFull_of_chain {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    {r n w : ℕ} (hwn : w ≤ n) {s : Finset ℕ} (hs : s ∈ (levelFull lvl).chains r w) (hns : s ∉ F.chains r w) :
    F.total r n < (levelFull lvl).total r n :=
  Von.LevelFamily.total_lt_of_mem_chains (kids_subset_levelFull F hlvl) hwn hs hns

/-- **A near omission costs something.** If `F` omits `u → v` with `lvl u < lvl v`, and the level gap is small enough that a chain of `r+1` nodes fits through
the pair, then `F`'s rung-`r` total lies *strictly* below the level maximum.

The witness is built level by level from `pick`: `i = min (lvl u) (r-1)` nodes below `u`, the pair `u, v` itself, and `r-1-i` nodes above `v`, where those two
blocks are the images of level intervals under `pick`. Every pair of nodes in the resulting set has increasing levels, so the whole set is a chain of
`levelFull lvl`; and it uses the missing edge, so it is not a chain of `F`.

The gap hypothesis is stated **additively** as `lvl v + r ≤ n + 1 + lvl u`, which is `lvl v - lvl u ≤ n - r + 1` without truncated subtraction — the fifth
occasion in this programme where the additive form was what `omega` could use.

The hypotheses are only three, all intrinsic to an occupied profile: `lvl` is label-monotone, `lvl a ≤ a`, and every level `k ≤ n` has a node `pick k` of that level
with `pick k ≤ n`. No "top of its level" condition survives — an earlier draft carried one because it went through `pick_lt_iff`, and replacing that by
`lt_of_lvl_lt` (which needs only monotonicity) removed it. -/
theorem total_lt_levelFull_of_near_omission {lvl pick : ℕ → ℕ} {r n u v : ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    (hmono : ∀ u v, u < v → lvl u ≤ lvl v) (hpick : ∀ k, lvl (pick k) = k)
    (hle : ∀ a, lvl a ≤ a) (hbnd : ∀ k, k ≤ n → pick k ≤ n)
    (hr : 1 ≤ r) (huv : lvl u < lvl v) (hvn : v ≤ n)
    (hgap : lvl v + r ≤ n + 1 + lvl u) (hmiss : u ∉ F.kids v) :
    F.total r n < (levelFull lvl).total r n := by
  classical
  have hlt_uv : u < v := lt_of_lvl_lt hmono huv
  obtain ⟨i, hi⟩ : ∃ i, i = min (lvl u) (r - 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = r - 1 - i := ⟨_, rfl⟩
  have hi_le : i ≤ r - 1 := by rw [hi]; exact min_le_right _ _
  have hi_le' : i ≤ lvl u := by rw [hi]; exact min_le_left _ _
  have hij : i + j = r - 1 := by rw [hj]; omega

  -- the two blocks of *levels* (not nodes), and the chain as `{u, v} ∪ pick '' L`
  obtain ⟨L, hL⟩ : ∃ t, t = (Finset.Ico (lvl u - i) (lvl u)) ∪ (Finset.Ico (lvl v + 1) (lvl v + 1 + j)) :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ t, t = insert u (insert v (L.image pick)) := ⟨_, rfl⟩
  have hmem_L : ∀ k, k ∈ L ↔ (lvl u - i ≤ k ∧ k < lvl u) ∨ (lvl v + 1 ≤ k ∧ k < lvl v + 1 + j) := by
    intro k
    rw [hL, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
  have hL_card : L.card = i + j := by
    rw [hL, Finset.card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
    · omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Ico] at hk1 hk2
      omega
  have hnotin : u ∉ L.image pick := by
    intro hcon
    rw [Finset.mem_image] at hcon
    obtain ⟨k, hk, hkp⟩ := hcon
    have hku : k = lvl u := by rw [← hpick k, hkp]
    rw [hmem_L] at hk
    rcases hk with ⟨-, hk⟩ | ⟨hk, -⟩ <;> omega
  have hnotin' : v ∉ L.image pick := by
    intro hcon
    rw [Finset.mem_image] at hcon
    obtain ⟨k, hk, hkp⟩ := hcon
    have hkv : k = lvl v := by rw [← hpick k, hkp]
    rw [hmem_L] at hk
    rcases hk with ⟨-, hk⟩ | ⟨hk, -⟩ <;> omega
  have hcard_img : (L.image pick).card = i + j := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => pick_inj hpick h), hL_card]
  have hu_notin : u ∉ insert v (L.image pick) := by
    rw [Finset.mem_insert]
    rintro (rfl | hu)
    · omega
    · exact hnotin hu
  have hcard_s : s.card = r + 1 := by
    rw [hs, Finset.card_insert_of_notMem hu_notin, Finset.card_insert_of_notMem hnotin', hcard_img]
    omega
  have hu_s : u ∈ s := by rw [hs]; exact Finset.mem_insert_self _ _
  have hv_s : v ∈ s := by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hs_mem : ∀ x, x ∈ s ↔ x = u ∨ x = v ∨ ∃ k ∈ L, pick k = x := by
    intro x
    rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
  have hlvl_mono_s : ∀ x ∈ s, ∀ y ∈ s, x < y → lvl x < lvl y := by
    intro x hx y hy hxy
    rw [hs_mem] at hx hy
    rcases hx with hxu | hxv | ⟨k, hk, hkp⟩
    · -- `x = u`
      cases hxu
      rcases hy with hyv | hyv | ⟨l, hl, hlp⟩
      · cases hyv; omega
      · cases hyv; exact huv
      · cases hlp
        rw [hmem_L] at hl
        rcases hl with ⟨-, hl⟩ | ⟨hl, -⟩
        · have h1 : pick l < u := lt_of_lvl_lt hmono (by rw [hpick l]; exact hl)
          omega
        · rw [hpick l]; omega
    · -- `x = v`
      cases hxv
      rcases hy with hyv | hyv | ⟨l, hl, hlp⟩
      · cases hyv; omega
      · cases hyv; omega
      · cases hlp
        rw [hmem_L] at hl
        rcases hl with ⟨-, hl⟩ | ⟨hl, -⟩
        · have h1 : pick l < u := lt_of_lvl_lt hmono (by rw [hpick l]; exact hl)
          omega
        · rw [hpick l]; omega
    · -- `x = pick k`
      cases hkp
      rcases hy with hyv | hyv | ⟨l, hl, hlp⟩
      · cases hyv
        rw [hpick k]; rw [hmem_L] at hk
        rcases hk with ⟨-, hk⟩ | ⟨hk, -⟩
        · exact hk
        · have h3 : v < pick k := lt_of_lvl_lt hmono (by rw [hpick k]; exact hk)
          omega
      · cases hyv
        rw [hpick k]; rw [hmem_L] at hk
        rcases hk with ⟨-, hk⟩ | ⟨hk, -⟩
        · omega
        · have h3 : v < pick k := lt_of_lvl_lt hmono (by rw [hpick k]; exact hk)
          omega
      · cases hlp
        have hkl : k < l := by
          have h1 : lvl (pick k) ≤ lvl (pick l) := hmono _ _ hxy
          rw [hpick k, hpick l] at h1
          have hne : k ≠ l := by
            intro heq
            rw [heq] at hxy
            exact absurd hxy (lt_irrefl _)
          omega
        rw [hpick k, hpick l]; exact hkl
  have hs_ne : s.Nonempty := ⟨u, hu_s⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s.max' hs_ne := ⟨_, rfl⟩
  have hw_s : w ∈ s := by rw [hw]; exact Finset.max'_mem _ _
  have hw_ge : ∀ x ∈ s, x ≤ w := by
    intro x hx; rw [hw]; exact Finset.le_max' _ x hx
  have hwn : w ≤ n := by
    rw [hs_mem] at hw_s
    rcases hw_s with hwu | hwv | ⟨k, hk, hkp⟩
    · cases hwu; have := hle u; omega
    · cases hwv; omega
    · cases hkp
      rw [hmem_L] at hk
      have hu_le : lvl u ≤ u := hle u
      have hv_le : lvl v ≤ v := hle v
      have hlvj : lvl v + j ≤ n := by
        rcases eq_or_lt_of_le hi_le' with heq | hlt
        · rw [heq] at hij; omega
        · have hi_eq : i = r - 1 := by omega
          rw [hi_eq] at hij
          have hj0 : j = 0 := by omega
          rw [hj0]
          omega
      have hk_le : k ≤ n := by
        rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩
        · omega
        · omega
      exact hbnd k hk_le
  have hmem : s ∈ (levelFull lvl).chains r w := by
    refine (mem_chains_iff (levelFull lvl) (r := r) (h := w) (s := s)).mpr
      ⟨hcard_s, hw_s, ?_, fun a ha => hw_ge a ha⟩
    intro x hx y hy hxy _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxy, hlvl_mono_s x hx y hy hxy⟩
  have hnotmem : s ∉ F.chains r w := by
    intro hmemF
    have hch := F.chains_isChainOn hmemF
    have hbetween : ∀ z ∈ s, u < z → z < v → False := by
      intro z hz h1 h2
      rw [hs_mem] at hz
      rcases hz with hzu | hzv | ⟨k, hk, hkp⟩
      · cases hzu; omega
      · cases hzv; omega
      · cases hkp
        rw [hmem_L] at hk
        rcases hk with ⟨-, hk⟩ | ⟨hk, -⟩
        · have h3 : pick k < u := lt_of_lvl_lt hmono (by rw [hpick k]; exact hk)
          omega
        · have h3 : v < pick k := lt_of_lvl_lt hmono (by rw [hpick k]; exact hk)
          omega
    exact hmiss (hch u hu_s v hv_s hlt_uv hbetween)
  exact total_lt_levelFull_of_chain F hlvl hwn hmem hnotmem

/-- **Attaining the level maximum forbids every near omission.** The contrapositive of `total_lt_levelFull_of_near_omission`: a family whose rung-`r` total equals
the level maximum omits only pairs of level gap at least `n - r + 2`. -/
public theorem far_of_total_eq {lvl pick : ℕ → ℕ} {r n : ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    (hmono : ∀ u v, u < v → lvl u ≤ lvl v) (hpick : ∀ k, lvl (pick k) = k)
    (hle : ∀ a, lvl a ≤ a) (hbnd : ∀ k, k ≤ n → pick k ≤ n)
    (hr : 1 ≤ r) (heq : F.total r n = (levelFull lvl).total r n) :
    ∀ v, v ≤ n → ∀ u, lvl u < lvl v → u ∉ F.kids v → n + 2 ≤ lvl v - lvl u + r := by
  intro v hvn u huv hmiss
  by_contra hcon
  have hgap : lvl v + r ≤ n + 1 + lvl u := by omega
  have hlt := F.total_lt_levelFull_of_near_omission hlvl hmono hpick hle hbnd hr huv hvn hgap hmiss
  omega

/-- **The plateau characterisation.** Under an occupied level profile, the rung-`r` total of `F` equals the level maximum exactly when every omitted pair spans a
level gap of at least `n - r + 2`. Both directions are proved: `total_eq_levelFull_of_far` gives the inert side, `far_of_total_eq` the strict side, and neither
needs any notion of a "live" or "dead" omission — the comparison family absorbs that distinction. -/
public theorem total_eq_levelFull_iff {lvl pick : ℕ → ℕ} {r n : ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    (hmono : ∀ u v, u < v → lvl u ≤ lvl v) (hpick : ∀ k, lvl (pick k) = k)
    (hle : ∀ a, lvl a ≤ a) (hbnd : ∀ k, k ≤ n → pick k ≤ n) (hr : 1 ≤ r) :
    F.total r n = (levelFull lvl).total r n ↔
      ∀ v, v ≤ n → ∀ u, lvl u < lvl v → u ∉ F.kids v → n + 2 ≤ lvl v - lvl u + r := by
  refine ⟨F.far_of_total_eq hlvl hmono hpick hle hbnd hr, ?_⟩
  intro hfar
  exact F.total_eq_levelFull_of_far hlvl hle (fun v hv u hu hmiss => by
    rw [levelFull_kids, Finset.mem_filter] at hu
    exact hfar v hv u hu.2 hmiss)


/-- **The maximiser form, which is how the plateau statement was measured.** `VON-C-000403`'s claim is about families that maximise the rung-`r` total *among all
families graded by `lvl`*, not about families equal to `levelFull lvl`. The two are the same thing: `levelFull lvl` is itself such a family, so maximality forces
equality with it on that rung, and `total_eq_levelFull_iff` then gives the near-omission conclusion. -/
public theorem far_of_maximal {lvl pick : ℕ → ℕ} {r n : ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    (hmaximal : ∀ G : LevelFamily, (∀ v u, u ∈ G.kids v → lvl u < lvl v) → G.total r n ≤ F.total r n)
    (hmono : ∀ u v, u < v → lvl u ≤ lvl v) (hpick : ∀ k, lvl (pick k) = k)
    (hle : ∀ a, lvl a ≤ a) (hbnd : ∀ k, k ≤ n → pick k ≤ n) (hr : 1 ≤ r) :
    ∀ v, v ≤ n → ∀ u, lvl u < lvl v → u ∉ F.kids v → n + 2 ≤ lvl v - lvl u + r := by
  have hfull_lvl : ∀ v u, u ∈ (levelFull lvl).kids v → lvl u < lvl v := by
    intro v u hu
    rw [levelFull_kids, Finset.mem_filter] at hu
    exact hu.2
  have hle_full : (levelFull lvl).total r n ≤ F.total r n := hmaximal (levelFull lvl) hfull_lvl
  have hge : F.total r n ≤ (levelFull lvl).total r n := total_le_levelFull F hlvl r n
  have heq : F.total r n = (levelFull lvl).total r n := le_antisymm hge hle_full
  exact F.far_of_total_eq hlvl hmono hpick hle hbnd hr heq

/-! ## The level structure of a chain

Two lemmas that this file has so far only used inline, promoted because they are the whole content of counting chains by
levels. `lvl_injOn_chains` says a chain meets each level **at most once**; `mem_chains_levelFull_iff` replaces the
"nothing between" edge condition of `IsChainOn` by a purely level-theoretic one, so that a full chain is a set whose levels
strictly increase along the node order. Together they are what makes "a chain is a level set plus one node per level" a
theorem rather than a picture (`VON-C-000427`).
-/

/-- **A chain meets each level at most once.** Two nodes of one chain are ordered, and the lower one has strictly smaller
level, so equal levels are impossible. This was previously inlined twice (in `chains_lvl_gap_le` and in the near-omission
construction) before being named. -/
public theorem lvl_injOn_chains {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) {r h : ℕ} {s : Finset ℕ}
    (hs : s ∈ F.chains r h) : Set.InjOn lvl ↑s := by
  intro a ha b hb heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := chains_lvl_lt (F := F) hlvl hs a ha b hb hlt
    omega
  · have := chains_lvl_lt (F := F) hlvl hs b hb a ha hlt
    omega

/-- **A rung-`r` chain occupies `r + 1` distinct levels** — the counting form of `lvl_injOn_chains`. -/
public theorem card_image_lvl {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) {r h : ℕ} {s : Finset ℕ}
    (hs : s ∈ F.chains r h) : (s.image lvl).card = r + 1 := by
  rw [Finset.card_image_of_injOn (lvl_injOn_chains (F := F) hlvl hs), (F.chains_card_mem hs).1]

/-- **Chains of the level-full family, characterised by levels alone.** A set is a chain of `r+1` nodes topped at `h` in
`levelFull lvl` exactly when it has `r+1` elements, contains `h`, stays at or below it, and its levels strictly increase along
the node order. The "nothing between" clause of `IsChainOn` is dropped because in `levelFull lvl` it imposes no constraint:
an edge exists between any `x < y` with `lvl x < lvl y`, whatever lies between them.

This is the form in which the counting of `VON-C-000423` is stated: a chain corresponds to a set of levels together with a
choice of one node at each chosen level, and no two nodes of a chain share a level (`lvl_injOn_chains`). -/
public theorem mem_chains_levelFull_iff {lvl : ℕ → ℕ} {r h : ℕ} {s : Finset ℕ} :
    s ∈ (levelFull lvl).chains r h ↔
      s.card = r + 1 ∧ h ∈ s ∧ (∀ a ∈ s, a ≤ h) ∧ (∀ x ∈ s, ∀ y ∈ s, x < y → lvl x < lvl y) := by
  have hgrade : ∀ v u, u ∈ (levelFull lvl).kids v → lvl u < lvl v := by
    intro v u hu
    rw [levelFull_kids, Finset.mem_filter] at hu
    exact hu.2
  constructor
  · intro hs
    obtain ⟨hc, hm, _, hle⟩ := (mem_chains_iff (levelFull lvl) (r := r) (h := h) (s := s)).mp hs
    refine ⟨hc, hm, hle, ?_⟩
    intro x hx y hy hxy
    exact chains_lvl_lt (F := levelFull lvl) hgrade hs x hx y hy hxy
  · rintro ⟨hc, hm, hle, hlv⟩
    refine (mem_chains_iff (levelFull lvl) (r := r) (h := h) (s := s)).mpr ⟨hc, hm, ?_, hle⟩
    intro x hx y hy hxy _
    rw [levelFull_kids, Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr hxy, hlv x hx y hy hxy⟩

/-- **Adjacency in a full chain is level adjacency.** For two nodes of a chain of `levelFull lvl`, "nothing of the chain strictly
between them" and "no level of the chain strictly between their levels" are the same condition. The node order and the level
order agree on a chain (`mem_chains_levelFull_iff`), so an intervening level is an intervening node and conversely.

This is the bridge the deficit programme was missing: `HasMissingEdge` is phrased with the order condition, while everything that
counts — the elbow, the capacity of a rung, the elementary symmetric function of `VON-C-000423` — is phrased in levels. The two are
interchangeable on full chains, so a missing edge is exactly a missing edge *between consecutive occupied levels* (`VON-C-000427`). -/
public theorem consecutive_iff_level_adjacent {lvl : ℕ → ℕ} {r h : ℕ} {s : Finset ℕ}
    (hs : s ∈ (levelFull lvl).chains r h) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxy : lvl x < lvl y) :
    (∀ w ∈ s, x < w → w < y → False) ↔ (∀ z ∈ s, lvl x < lvl z → lvl z < lvl y → False) := by
  have hlv := (mem_chains_levelFull_iff (lvl := lvl) (r := r) (h := h) (s := s)).mp hs
  have hmono : ∀ a ∈ s, ∀ b ∈ s, a < b → lvl a < lvl b := hlv.2.2.2
  constructor
  · intro hadj z hz h1 h2
    have hxz : x < z := by
      rcases lt_trichotomy x z with h | h | h
      · exact h
      · subst h; omega
      · exact absurd (hmono z hz x hx h) (by omega)
    have hzy : z < y := by
      rcases lt_trichotomy z y with h | h | h
      · exact h
      · subst h; omega
      · exact absurd (hmono y hy z hz h) (by omega)
    exact hadj z hz hxz hzy
  · intro hadj w hw h1 h2
    exact hadj w hw (hmono x hx w hw h1) (hmono w hw y hy h2)

end LevelFamily

end Von

