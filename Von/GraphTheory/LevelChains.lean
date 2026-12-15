/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.LevelFamily
public import Von.Combinatorics.LevelGap

set_option autoImplicit false

/-!
# Chains as sets, and the bijection `chainCount = #chains`

`LevelFamily.chainCount r h` is defined recursively: `chainCount 0 h = 1` and `chainCount (r+1) h = Σ_{j ∈ kids h} chainCount r j`. This module
identifies it with a *count of objects*:

> `chainCount F r h = #{s : Finset ℕ | s ∈ chains F r h}`,

where `chains F r h` is the finset of `(r+1)`-element level sets whose top is `h` and whose consecutive pairs are edges:

    chains F 0 h = {{h}},      chains F (r+1) h = ⋃_{j ∈ kids h} {insert h s : s ∈ chains F r j}.

Members of `chains F r h` have `r+1` elements, all `≤ h`, and contain `h` (`chains_card_mem`); consequently an `s ∈ chains F r j` has maximum exactly `j`,
which is what makes the union disjoint and the image injective.

Why it matters: with the two gap lemmas (`VON-C-000395`, `-000396`) this turns "an omitted edge is on no chain of `K` nodes" into a statement about
`total`, giving the equality case of `VON-C-000392` — the last measured statement of the plateau arc.
-/

@[expose] public section

namespace Von

namespace LevelFamily

variable (F : LevelFamily)

/-- `chains F r h` is the finset of level sets that are chains of `r+1` nodes topped at `h`. -/
public noncomputable def chains : ℕ → ℕ → Finset (Finset ℕ)
  | 0, h => {{h}}
  | r + 1, h => (F.kids h).biUnion (fun j => (chains (r) j).image (fun s => insert h s))

@[simp] public theorem chains_zero (h : ℕ) : F.chains 0 h = {{h}} := rfl

public theorem chains_succ (r h : ℕ) :
    F.chains (r + 1) h = (F.kids h).biUnion (fun j => (F.chains r j).image (fun s => insert h s)) := rfl

/-- Members of `chains F r h` have `r+1` elements, are topped at `h`, and stay below it. -/
public theorem chains_card_mem {r h : ℕ} {s : Finset ℕ} (hs : s ∈ F.chains r h) :
    s.card = r + 1 ∧ h ∈ s ∧ ∀ a ∈ s, a ≤ h := by
  induction r generalizing h s with
  | zero =>
      rw [chains_zero, Finset.mem_singleton] at hs
      subst hs
      refine ⟨rfl, Finset.mem_singleton_self h, ?_⟩
      intro a ha
      rw [Finset.mem_singleton] at ha
      omega
  | succ r ih =>
      rw [chains_succ, Finset.mem_biUnion] at hs
      obtain ⟨j, hj, hs⟩ := hs
      rw [Finset.mem_image] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      obtain ⟨hc, _, hle⟩ := ih hs'
      have hjlt : j < h := F.kids_lt h j hj
      have hnot : h ∉ s' := by
        intro hcon
        have := hle h hcon
        omega
      refine ⟨?_, Finset.mem_insert_self h s', ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, hc]
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_rfl
        · exact le_of_lt (lt_of_le_of_lt (hle a ha) hjlt)

/-- The image map `s ↦ insert h s` is injective on chains topped below `h`. -/
public theorem chains_insert_injOn {r h j : ℕ} (hj : j ∈ F.kids h) :
    Set.InjOn (fun s => insert h s) ((F.chains r j : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
  intro s hs s' hs' heq
  have hjlt : j < h := F.kids_lt h j hj
  have hsnot : h ∉ s := by
    have := (F.chains_card_mem (r := r) hs).2.2 h
    by_contra hcon
    exact absurd (this hcon) (by omega)
  have hs'not : h ∉ s' := by
    have := (F.chains_card_mem (r := r) hs').2.2 h
    by_contra hcon
    exact absurd (this hcon) (by omega)
  have := congrArg (fun t : Finset ℕ => t.erase h) heq
  rwa [Finset.erase_insert hsnot, Finset.erase_insert hs'not] at this

/-- Images of chains topped at different levels are disjoint. -/
public theorem chains_images_disjoint {r h j j' : ℕ} (hj : j ∈ F.kids h) (hj' : j' ∈ F.kids h)
    (hne : j ≠ j') :
    Disjoint ((F.chains r j).image (fun s => insert h s)) ((F.chains r j').image (fun s => insert h s)) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  rw [Finset.mem_image] at ht ht'
  obtain ⟨s, hs, rfl⟩ := ht
  obtain ⟨s', hs', heq⟩ := ht'
  have hsnot : h ∉ s := by
    have := (F.chains_card_mem (r := r) hs).2.2 h
    by_contra hcon
    exact absurd (this hcon) (by have := F.kids_lt h j hj; omega)
  have hs'not : h ∉ s' := by
    have := (F.chains_card_mem (r := r) hs').2.2 h
    by_contra hcon
    exact absurd (this hcon) (by have := F.kids_lt h j' hj'; omega)
  have hsub : s = s' := by
    have hcongr := congrArg (fun t : Finset ℕ => t.erase h) heq
    rw [Finset.erase_insert hsnot, Finset.erase_insert hs'not] at hcongr
    exact hcongr.symm
  have hle : j ≤ j' := by
    have hjmem : j ∈ s := (F.chains_card_mem (r := r) hs).2.1
    have hbound := (F.chains_card_mem (r := r) hs').2.2
    rw [hsub] at hjmem
    exact hbound j hjmem
  have hle' : j' ≤ j := by
    have hjmem : j' ∈ s' := (F.chains_card_mem (r := r) hs').2.1
    have hbound := (F.chains_card_mem (r := r) hs).2.2
    rw [← hsub] at hjmem
    exact hbound j' hjmem
  exact hne (le_antisymm hle hle')

/-- **The bijection**: the recursive ladder counts the chains as sets. -/
public theorem chainCount_eq_card_chains (r h : ℕ) : F.chainCount r h = (F.chains r h).card := by
  induction r generalizing h with
  | zero => rw [chainCount_zero, chains_zero, Finset.card_singleton]
  | succ r ih =>
      rw [chainCount_succ, chains_succ, Finset.card_biUnion
        (fun j hj j' hj' hne => F.chains_images_disjoint hj hj' hne)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.card_image_of_injOn (F.chains_insert_injOn hj), ih j]

/-- Chains are monotone in the family: enlarging child sets only adds chains. -/
public theorem chains_mono {F G : LevelFamily} (hsub : ∀ h, F.kids h ⊆ G.kids h) (r h : ℕ) :
    F.chains r h ⊆ G.chains r h := by
  induction r generalizing h with
  | zero => simp
  | succ r ih =>
      intro s hs
      rw [chains_succ, Finset.mem_biUnion] at hs
      obtain ⟨j, hj, hs⟩ := hs
      rw [Finset.mem_image] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      rw [chains_succ, Finset.mem_biUnion]
      exact ⟨j, hsub h hj, Finset.mem_image_of_mem _ (ih j hs')⟩

/-- **Each level's chain count is at most binomial.** No level family of height `h` has more chains of `r+1` nodes topped at `h` than the full one,
which has exactly `h.choose r`. -/
public theorem chainCount_le_choose (r h : ℕ) : F.chainCount r h ≤ h.choose r := by
  rw [chainCount_eq_card_chains, ← chainCount_full r h, chainCount_eq_card_chains]
  exact Finset.card_le_card (chains_mono (kids_subset_full F) r h)


/-- `IsChainOn F s` says that every consecutive pair `x < y` of `s` is an edge of `F`: nothing of `s` lies strictly between, so `y` must contain `x`. -/
public def IsChainOn (F : LevelFamily) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → (∀ z ∈ s, x < z → z < y → False) → x ∈ F.kids y

/-- Every chain set really is a chain in the family: the forward half of the membership characterisation. -/
public theorem chains_isChainOn {r h : ℕ} {s : Finset ℕ} (hs : s ∈ F.chains r h) : F.IsChainOn s := by
  induction r generalizing h s with
  | zero =>
      rw [chains_zero, Finset.mem_singleton] at hs
      subst hs
      intro x hx y hy hxy _
      rw [Finset.mem_singleton] at hx hy
      omega
  | succ r ih =>
      rw [chains_succ, Finset.mem_biUnion] at hs
      obtain ⟨j, hj, hs⟩ := hs
      rw [Finset.mem_image] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      have ihc := ih hs'
      have hmem := (F.chains_card_mem hs').2.1
      have hle := (F.chains_card_mem hs').2.2
      have hjlt : j < h := F.kids_lt h j hj
      intro x hx y hy hxy hconsec
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · have hxs' : x ∈ s' := by
          rcases Finset.mem_insert.mp hx with hxh | hx'
          · omega
          · exact hx'
        have hxj : x = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hconsec j (Finset.mem_insert_of_mem hmem) hlt hjlt
          · exact absurd (hle x hxs') (by omega)
        subst hxj
        exact hj
      · rcases Finset.mem_insert.mp hx with hxh | hx'
        · subst hxh
          have hyle := hle y hy'
          omega
        · exact ihc x hx' y hy' hxy
            (fun z hz h1 h2 => hconsec z (Finset.mem_insert_of_mem hz) h1 h2)

/-- Conversely, a chain set belongs to the family's chains: the backward half of the characterisation. -/
public theorem mem_chains_of_isChainOn (r : ℕ) :
    ∀ {h : ℕ} {s : Finset ℕ}, s.card = r + 1 → h ∈ s → F.IsChainOn s → (∀ a ∈ s, a ≤ h) →
      s ∈ F.chains r h := by
  induction r with
  | zero =>
      intro h s hcard hmem _ _
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.mem_singleton] at hmem
      subst hmem
      rw [chains_zero, Finset.mem_singleton]
  | succ r ih =>
      intro h s hcard hmem hchain hle
      have hsub : s.erase h ⊆ s := Finset.erase_subset h s
      have htcard : (s.erase h).card = r + 1 := by
        rw [Finset.card_erase_of_mem hmem, hcard]
        omega
      have htpos : 0 < (s.erase h).card := by omega
      have htne := Finset.card_pos.mp htpos
      set j := (s.erase h).max' htne with hjdef
      have hjmem : j ∈ s.erase h := Finset.max'_mem _ htne
      have hjmax : ∀ a ∈ s.erase h, a ≤ j := fun a ha => Finset.le_max' _ a ha
      have hjh : j < h := by
        have := Finset.mem_of_mem_erase hjmem
        have := hle j this
        have hne : j ≠ h := Finset.ne_of_mem_erase hjmem
        omega
      have hchain_t : F.IsChainOn (s.erase h) := by
        intro x hx y hy hxy hconsec
        refine hchain x (hsub hx) y (hsub hy) hxy ?_
        intro z hz h1 h2
        have hyn : y ≠ h := Finset.ne_of_mem_erase hy
        have hyh : y ≤ h := hle y (hsub hy)
        exact hconsec z (Finset.mem_erase.mpr ⟨by omega, hz⟩) h1 h2
      have hle_t : ∀ a ∈ s.erase h, a ≤ j := hjmax
      have hkj : j ∈ F.kids h := by
        refine hchain j (Finset.mem_of_mem_erase hjmem) h hmem hjh ?_
        intro z hz h1 h2
        have hzt : z ∈ s.erase h := Finset.mem_erase.mpr ⟨by omega, hz⟩
        have := hjmax z hzt
        omega
      have hrec : s.erase h ∈ F.chains r j := ih htcard hjmem hchain_t hle_t
      rw [chains_succ, Finset.mem_biUnion]
      refine ⟨j, hkj, ?_⟩
      rw [← Finset.insert_erase hmem]
      exact Finset.mem_image_of_mem (fun t => insert h t) hrec

/-- **The membership characterisation**: a chain set is exactly a level set of the right size, topped at `h`, below it, and with all consecutive
pairs edges of the family. -/
public theorem mem_chains_iff {r h : ℕ} {s : Finset ℕ} :
    s ∈ F.chains r h ↔ s.card = r + 1 ∧ h ∈ s ∧ F.IsChainOn s ∧ (∀ a ∈ s, a ≤ h) := by
  constructor
  · intro hs
    exact ⟨(F.chains_card_mem hs).1, (F.chains_card_mem hs).2.1, F.chains_isChainOn hs, (F.chains_card_mem hs).2.2⟩
  · rintro ⟨hc, hm, hch, hle⟩
    exact F.mem_chains_of_isChainOn r hc hm hch hle

/-- In the full family every consecutive pair is an edge, so the chain condition is automatic. -/
public theorem isChainOn_full (s : Finset ℕ) : (full : LevelFamily).IsChainOn s := by
  intro x _ y _ hxy _
  rw [full_kids]
  exact Finset.mem_range.mpr hxy

/-- **Full-family chains, characterised by size and top alone.** A level set is a chain of `r+1` nodes topped at `h` in the full family exactly when it
has `r+1` elements, contains `h`, and stays below it — no edge condition, because the full family has every edge. This is the statement the equality case
compares against. -/
public theorem mem_chains_full_iff {r h : ℕ} {s : Finset ℕ} :
    s ∈ (full : LevelFamily).chains r h ↔ s.card = r + 1 ∧ h ∈ s ∧ ∀ a ∈ s, a ≤ h := by
  constructor
  · intro hs
    exact ⟨((full : LevelFamily).chains_card_mem hs).1, ((full : LevelFamily).chains_card_mem hs).2.1,
      ((full : LevelFamily).chains_card_mem hs).2.2⟩
  · rintro ⟨hc, hm, hle⟩
    exact (full : LevelFamily).mem_chains_of_isChainOn r hc hm (isChainOn_full s) hle


/-- **The equality case.** For `1 ≤ r`, a level family's rung-`r` total agrees with the full family's iff every omitted edge spans a large enough gap:
`n + 2 ≤ h − j + r`, i.e. `h − j ≥ n − r + 2`. Such an edge lies on no chain of `r+1` nodes (`Von.gap_add_card_le`), and conversely any edge with a
smaller gap does lie on one (`Von.exists_consecutive_of_gap`), where it is load-bearing and lowers the count.

So `VON-C-000392`'s measured free-pair criterion is now a theorem about level families: the omissions that do not change the ladder are exactly the ones
whose gap exceeds the largest gap a chain of `r+1` nodes can have. -/
public theorem total_eq_full_iff (r n : ℕ) (hr : 1 ≤ r) :
    F.total r n = (full : LevelFamily).total r n ↔
      ∀ h ≤ n, ∀ j < h, j ∉ F.kids h → n + 2 ≤ h - j + r := by
  constructor
  · -- an omission with a small gap is load-bearing
    intro hEQ h hh j hjlt hjmiss
    by_contra hsmall
    -- h - j <= n - r + 1, so a chain of r+1 nodes through (j,h) exists, topped at h' = max' s
    have hgap : h + (r + 1) ≤ n + j + 2 := by omega
    obtain ⟨s, hcard, hmax, hjs, hhs, hconsec⟩ :=
      exists_consecutive_of_gap (K := r + 1) hjlt hh (by omega) hgap
    have hne : s.Nonempty := by
      rw [← Finset.card_pos]
      omega
    set hp := s.max' hne with hpdef
    have hpmem : hp ∈ s := Finset.max'_mem _ hne
    have hple : ∀ a ∈ s, a ≤ hp := fun a ha => Finset.le_max' _ a ha
    have hpn : hp ≤ n := le_trans (hple hp hpmem) (hmax hp hpmem)
    have hmemfull : s ∈ (full : LevelFamily).chains r hp := by
      refine (mem_chains_full_iff (r := r) (h := hp) (s := s)).mpr ⟨by omega, hpmem, hple⟩
    have hnotmem : s ∉ F.chains r hp := by
      intro hmem
      have hch := F.chains_isChainOn hmem
      exact hjmiss (hch j hjs h hhs hjlt (fun z hz h1 h2 => hconsec z hz h1 h2))
    have hsub : F.chains r hp ⊆ (full : LevelFamily).chains r hp :=
      chains_mono (F := F) (G := full) (kids_subset_full F) r hp
    have hlt : (F.chains r hp).card < ((full : LevelFamily).chains r hp).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
      intro heq
      exact hnotmem (heq ▸ hmemfull)
    have hstrict : F.chainCount r hp < (full : LevelFamily).chainCount r hp := by
      rw [chainCount_eq_card_chains, chainCount_eq_card_chains]
      exact hlt
    have hterm : ∀ k ∈ Finset.range (n + 1), F.chainCount r k ≤ (full : LevelFamily).chainCount r k := by
      intro k _
      rw [chainCount_eq_card_chains, chainCount_eq_card_chains]
      exact Finset.card_le_card (chains_mono (F := F) (G := full) (kids_subset_full F) r k)
    have hmemrange : hp ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsum : F.total r n < (full : LevelFamily).total r n :=
      Finset.sum_lt_sum hterm ⟨hp, hmemrange, hstrict⟩
    exact absurd hEQ (ne_of_lt hsum)
  · -- far omissions are inert
    intro H
    have hchains : ∀ h ≤ n, F.chains r h = (full : LevelFamily).chains r h := by
      intro h hh
      refine Finset.Subset.antisymm (chains_mono (F := F) (G := full) (kids_subset_full F) r h) ?_
      intro s hs
      obtain ⟨hc, hmem, hle⟩ := (mem_chains_full_iff (r := r) (h := h) (s := s)).mp hs
      refine (mem_chains_iff F (r := r) (h := h) (s := s)).mpr ⟨hc, hmem, ?_, hle⟩
      intro x hx y hy hxy hconsec
      by_contra hmiss
      have hyn : y ≤ n := le_trans (hle y hy) hh
      have hH := H y hyn x hxy hmiss
      have hbound := gap_add_card_le (n := n) (K := r + 1) (show s.card = r + 1 from hc)
        (fun a ha => le_trans (hle a ha) hh) hx hy hxy hconsec
      omega
    have hcount : ∀ h ≤ n, F.chainCount r h = (full : LevelFamily).chainCount r h := by
      intro h hh
      rw [chainCount_eq_card_chains, chainCount_eq_card_chains, hchains h hh]
    rw [total, total]
    exact Finset.sum_congr rfl (fun h hhr => hcount h (by
      have := Finset.mem_range.mp hhr
      omega))

/-- **The edge count is rung 1**, and the equality case at `r = 1` is the specialisation of `total_eq_full_iff`: the omitted pairs must span a gap above the
largest a chain of two nodes can have, i.e. essentially none can be omitted. Stated in the unrearranged form on purpose, so the statement is exactly the
instance and the arithmetic is left visible. -/
public theorem total_one_eq_full_iff (n : ℕ) :
    F.total 1 n = (full : LevelFamily).total 1 n ↔
      ∀ h ≤ n, ∀ j < h, j ∉ F.kids h → n + 2 ≤ h - j + 1 :=
  total_eq_full_iff (F := F) 1 n le_rfl

/-- **The rung-1 cap.** Any level family of height `n` has at most `(n+1).choose 2` edges — the edge count is bounded by the binomial value of the full family,
which is `VON-C-000390`'s `codeChainTotal_numCode` read on levels. -/
public theorem total_one_le_choose (n : ℕ) : F.total 1 n ≤ (n + 1).choose 2 := by
  have h := total_le_full (F := F) 1 n
  rwa [total_full] at h


/-- **A strictly larger chain set at one level forces a strictly larger total.** If `F ⊆ G` pointwise and the chain set at a single level `w ≤ n` is strictly
smaller, then the rung-`r` total is strictly smaller. -/
public theorem total_lt_of_chains_lt {F G : LevelFamily} (hsub : ∀ v, F.kids v ⊆ G.kids v) {r n w : ℕ}
    (hwn : w ≤ n) (hlt : (F.chains r w).card < (G.chains r w).card) :
    F.total r n < G.total r n := by
  rw [total, total]
  refine Finset.sum_lt_sum (fun v _ => chainCount_mono hsub r v) ⟨w, Finset.mem_range.mpr (by omega), ?_⟩
  rw [chainCount_eq_card_chains, chainCount_eq_card_chains]
  exact hlt

/-- **One witness chain is enough.** If `F ⊆ G`, and a chain set of `r+1` nodes topped at `w ≤ n` belongs to `G`'s chains but not to `F`'s, then the rung-`r`
total strictly increases from `F` to `G`. This is the form the maximality argument uses: exhibit the chain that the missing edge would create. -/
public theorem total_lt_of_mem_chains {F G : LevelFamily} (hsub : ∀ v, F.kids v ⊆ G.kids v) {r n w : ℕ}
    (hwn : w ≤ n) {s : Finset ℕ} (hs : s ∈ G.chains r w) (hns : s ∉ F.chains r w) :
    F.total r n < G.total r n := by
  refine total_lt_of_chains_lt hsub hwn (Finset.card_lt_card ?_)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨chains_mono hsub r w, ?_⟩
  intro heq
  exact hns (heq ▸ hs)

/-- **The ladder is monotone in the height bound.** Raising the height by one can only add chains, so the totals increase — the trivial half of what makes fibres at
different heights comparable. -/
public theorem total_le_succ (r n : ℕ) : F.total r n ≤ F.total r (n + 1) := by
  rw [total, total]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)

end LevelFamily

end Von
