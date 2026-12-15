/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.LevelChain

set_option autoImplicit false

/-!
# The deficit counts full chains with a missing edge

`VON-C-000412` measured — on 3,072 family-rung cases — that the deficit `(levelFull lvl).total r n − F.total r n` is exactly the number of chains of the maximal
family that use at least one omitted edge, and `VON-E-213` built the measurements of `VON-C-000416` on that reading. Neither proved it. This module does, for every
rung, with no hypothesis beyond the grading.

Two steps, and neither is deep — which is the point: the model was never the hard part, counting it is.

* `HasMissingEdge F s` — `s` has a consecutive pair that is not an edge of `F`. This is the exact negation of `IsChainOn F s` under the "nothing between" reading,
  so it is the right object to name.
* `not_mem_chains_iff` — since `F.chains ⊆ levelFull.chains` pointwise, a full chain fails to be an `F`-chain exactly when it has such a pair. Nothing else can
  differ: the cardinal, the top and the height bound in `mem_chains_iff` are the same conditions for both families.
* `total_sub_total_eq_card_sdiff` — therefore the deficit is the sum over tops of the number of chains in the set difference, by `Finset.sum_tsub_distrib` applied
  to the pointwise inequality `total_le_levelFull`.
* `total_sub_total_eq_card_missing` — the same, as a count of chains witnessed by a missing pair: the form the experiments used, and the one to quote.
-/

@[expose] public section

namespace Von

namespace LevelFamily

/-- **`HasMissingEdge F s`**: `s` has a consecutive pair `x < y` — nothing of `s` strictly between them — that is not an edge of `F`. This is exactly the
negation of `F.IsChainOn s`, named so that the deficit can be written as a count of chains carrying one. -/
public def HasMissingEdge (F : LevelFamily) (s : Finset ℕ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x < y ∧ (∀ z ∈ s, x < z → z < y → False) ∧ x ∉ F.kids y

variable (F : LevelFamily)

/-- The full chains topped at `v` that carry a missing edge — the chains the deficit counts. Defined `noncomputable` so that the statements below need no
decidability argument. -/
public noncomputable def missingChains (lvl : ℕ → ℕ) (r v : ℕ) : Finset (Finset ℕ) := by
  classical exact ((levelFull lvl).chains r v).filter F.HasMissingEdge

/-- Membership in `missingChains`, in usable form. -/
public theorem mem_missingChains {lvl : ℕ → ℕ} {r v : ℕ} {s : Finset ℕ} :
    s ∈ F.missingChains lvl r v ↔ s ∈ (levelFull lvl).chains r v ∧ F.HasMissingEdge s := by
  classical simp [missingChains]

/-- **A full chain misses `F` exactly when it has a missing edge.** The other three conjuncts of `mem_chains_iff` — cardinal, top, height bound — are identical
for a subfamily, so only the chain condition can fail. -/
public theorem not_mem_chains_iff {lvl : ℕ → ℕ} {r h : ℕ} {s : Finset ℕ}
    (hs : s ∈ (levelFull lvl).chains r h) :
    s ∉ F.chains r h ↔ F.HasMissingEdge s := by
  obtain ⟨hc, hmem, hch, hle⟩ := (mem_chains_iff (levelFull lvl) (r := r) (h := h) (s := s)).mp hs
  constructor
  · intro hnot
    have hnc : ¬ F.IsChainOn s := by
      intro hcon
      exact hnot ((mem_chains_iff F (r := r) (h := h) (s := s)).mpr ⟨hc, hmem, hcon, hle⟩)
    rw [IsChainOn] at hnc
    push Not at hnc
    exact hnc
  · rintro ⟨x, hx, y, hy, hxy, hbetween, hkid⟩ hcon
    exact hkid (F.chains_isChainOn hcon x hx y hy hxy hbetween)

/-- **The deficit is the sum of the chain-set differences.** Pointwise `F.chains ⊆ levelFull.chains`; summing the difference of cardinals gives the difference of
the totals, and `sum_tsub_distrib` turns that into a sum of cardinalities of set differences. -/
public theorem total_sub_total_eq_card_sdiff {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    (r n : ℕ) :
    (levelFull lvl).total r n - F.total r n
      = (Finset.range (n + 1)).sum (fun v => (((levelFull lvl).chains r v) \ (F.chains r v)).card) := by
  have hsub : ∀ v ∈ Finset.range (n + 1), F.chainCount r v ≤ (levelFull lvl).chainCount r v :=
    fun v _ => chainCount_mono (kids_subset_levelFull F hlvl) r v
  rw [total, total, ← Finset.sum_tsub_distrib _ hsub]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsub' : F.chains r v ⊆ (levelFull lvl).chains r v :=
    chains_mono (kids_subset_levelFull F hlvl) r v
  rw [chainCount_eq_card_chains, chainCount_eq_card_chains, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hsub']

/-- **The deficit counts the chains a missing edge witnesses** — the form the experiments used. Same content as `total_sub_total_eq_card_sdiff`, with the set
difference replaced by a filter on the chains. -/
public theorem total_sub_total_eq_card_missing {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    (r n : ℕ) :
    (levelFull lvl).total r n - F.total r n
      = (Finset.range (n + 1)).sum (fun v => (F.missingChains lvl r v).card) := by
  rw [F.total_sub_total_eq_card_sdiff hlvl r n]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hset : ((levelFull lvl).chains r v) \ (F.chains r v) = F.missingChains lvl r v := by
    apply Finset.ext
    intro s
    rw [Finset.mem_sdiff, F.mem_missingChains]
    exact ⟨fun ⟨hs, hnot⟩ => ⟨hs, (F.not_mem_chains_iff hs).mp hnot⟩,
           fun ⟨hs, hwit⟩ => ⟨hs, (F.not_mem_chains_iff hs).mpr hwit⟩⟩
  rw [hset]

/-- **The totals agree exactly when no full chain carries a missing edge.** This is the chain form of the plateau statement, and it is stronger in one respect than
the gap characterisation of `VON-C-000411`: it needs **no** hypothesis about which levels are occupied, and no label-monotonicity — only the grading. The gap form
says *which* omissions are harmless; this says *whether* any is harmful, in terms of chains rather than levels. -/
public theorem total_eq_iff_forall_not_hasMissingEdge {lvl : ℕ → ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) {r n : ℕ} :
    F.total r n = (levelFull lvl).total r n ↔
      ∀ v ≤ n, ∀ s ∈ (levelFull lvl).chains r v, ¬ F.HasMissingEdge s := by
  have hdef := F.total_sub_total_eq_card_missing hlvl r n
  have hle : F.total r n ≤ (levelFull lvl).total r n := total_le_levelFull F hlvl r n
  constructor
  · intro heq
    have hzero : (levelFull lvl).total r n - F.total r n = 0 := by omega
    rw [hdef] at hzero
    have hall : ∀ v ∈ Finset.range (n + 1), (F.missingChains lvl r v).card = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨v, hv, hvpos⟩ := hcon
      have hle' : (F.missingChains lvl r v).card ≤
          (Finset.range (n + 1)).sum (fun v => (F.missingChains lvl r v).card) :=
        Finset.single_le_sum (f := fun v => (F.missingChains lvl r v).card) (fun i _ => Nat.zero_le _) hv
      omega
    intro v hv s hs
    have hmem : v ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hempty : F.missingChains lvl r v = ∅ := Finset.card_eq_zero.mp (hall v hmem)
    intro hmiss
    have : s ∈ F.missingChains lvl r v := (F.mem_missingChains).mpr ⟨hs, hmiss⟩
    rw [hempty] at this
    exact Finset.notMem_empty s this
  · intro hno
    have hzero : (levelFull lvl).total r n - F.total r n = 0 := by
      rw [hdef]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv' : v ≤ n := by
        rw [Finset.mem_range] at hv
        omega
      refine Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ?_)
      rintro ⟨s, hs⟩
      obtain ⟨hschain, hmiss⟩ := (F.mem_missingChains).mp hs
      exact hno v hv' s hschain hmiss
    omega

/-! ## Counting the missing edges of a chain

`VON-C-000416` measured that at rung 2 the deficit is linear in the omissions exactly when no chain of three nodes has *both* its edges missing. With the deficit now
a chain count (`total_sub_total_eq_card_missing`), that becomes a statement about how many missing edges a chain carries.

* `ConsecutivePair s x y` — `x` and `y` are consecutive members of `s`.
* `missingPairs F s` — the consecutive pairs of `s` that are not `F`-edges: the missing edges of the chain `s`, as a finite set of pairs.
* `card_missingPairs_le` — a chain of `k` nodes has at most `k − 1` of them, because the upper member of a missing pair determines the pair and the least node of
  `s` is never an upper member.
-/

/-- **`x` and `y` are consecutive members of `s`**: both in `s`, ordered, and nothing of `s` between them. -/
public def ConsecutivePair (s : Finset ℕ) (x y : ℕ) : Prop :=
  x ∈ s ∧ y ∈ s ∧ x < y ∧ ∀ z ∈ s, x < z → z < y → False

/-- The **missing edges** of `s` in `F`: its consecutive pairs that are not `F`-edges. -/
public noncomputable def missingPairs (F : LevelFamily) (s : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical exact (s ×ˢ s).filter (fun p => ConsecutivePair s p.1 p.2 ∧ p.1 ∉ F.kids p.2)

public theorem mem_missingPairs {F : LevelFamily} {s : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ missingPairs F s ↔ ConsecutivePair s p.1 p.2 ∧ p.1 ∉ F.kids p.2 := by
  classical
  rw [missingPairs]
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨⟨hx, hy, hxy, hbet⟩, hkid⟩
    exact ⟨⟨hx, hy⟩, ⟨⟨hx, hy, hxy, hbet⟩, hkid⟩⟩

/-- A missing pair is a witness of `HasMissingEdge`. -/
public theorem hasMissingEdge_iff_missingPairs_nonempty {F : LevelFamily} {s : Finset ℕ} :
    F.HasMissingEdge s ↔ (missingPairs F s).Nonempty := by
  classical
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hbet, hkid⟩
    exact ⟨(x, y), (mem_missingPairs).mpr ⟨⟨hx, hy, hxy, hbet⟩, hkid⟩⟩
  · rintro ⟨⟨x, y⟩, hp⟩
    obtain ⟨⟨hx, hy, hxy, hbet⟩, hkid⟩ := (mem_missingPairs).mp hp
    exact ⟨x, hx, y, hy, hxy, hbet, hkid⟩

/-- **The upper member of a missing pair determines the pair**: if `(x,y)` and `(x',y)` are both consecutive in `s` then `x = x'`, since otherwise one lies
strictly between the other and `y`. -/
public theorem snd_injOn_missingPairs {F : LevelFamily} {s : Finset ℕ} :
    Set.InjOn (fun p : ℕ × ℕ => p.2) ↑(missingPairs F s) := by
  intro p hp q hq heq
  obtain ⟨⟨hxp, _hyp, hxyp, hbetp⟩, _⟩ := (mem_missingPairs).mp hp
  obtain ⟨⟨hxq, _hyq, hxyq, hbetq⟩, _⟩ := (mem_missingPairs).mp hq
  have h2 : p.2 = q.2 := heq
  have h1 : p.1 = q.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hbetp q.1 hxq hlt (by omega)
    · exact hbetq p.1 hxp hlt (by omega)
  rw [Prod.ext_iff]
  exact ⟨h1, h2⟩

/-- **A chain of `k` nodes carries at most `k − 1` missing edges.** The upper members of missing pairs are distinct and never the least node of `s`, so they sit
inside `s` with the least node removed. -/
public theorem card_missingPairs_le {F : LevelFamily} {s : Finset ℕ} (hne : s.Nonempty) :
    (missingPairs F s).card ≤ s.card - 1 := by
  classical
  have himg : (missingPairs F s).image (fun p : ℕ × ℕ => p.2) ⊆ s.erase (s.min' hne) := by
    intro y hy
    obtain ⟨⟨x, y'⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨hx, hy', hxy, hbet⟩, -⟩ := (mem_missingPairs).mp hp
    rw [Finset.mem_erase]
    refine ⟨?_, hy'⟩
    intro hmin
    have hle : s.min' hne ≤ x := s.min'_le x hx
    omega
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn (fun p hp q hq heq => snd_injOn_missingPairs hp hq heq),
    Finset.card_erase_of_mem (s.min'_mem hne)] at hcard
  omega

/-- **A three-node chain carries at most two missing edges** — the arithmetic that makes rung 2 work. -/
public theorem card_missingPairs_le_two {F : LevelFamily} {s : Finset ℕ} (hne : s.Nonempty)
    (hcard : s.card = 3) : (missingPairs F s).card ≤ 2 := by
  have h := F.card_missingPairs_le hne
  omega

/-- The **excess**: the total over full chains of `k − 1`, where `k` is the number of missing edges the chain carries. This is the double-counting correction of
`VON-C-000412` (`Q` there), but defined from the chain counts rather than from the deficit — which is what lets the identity below be content rather than a
tautology. -/
public noncomputable def excess (lvl : ℕ → ℕ) (r n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum (fun v => ((levelFull lvl).chains r v).sum (fun s => (missingPairs F s).card - 1))

/-- The same **total number of missing edges**, summed over chains. By double counting (`Von.sum_card_filter_eq_card_filter_product`) this is `VON-C-000412`'s `P`,
the sum over omitted pairs of the chains through them. -/
public noncomputable def missingEdgeTotal (lvl : ℕ → ℕ) (r n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum (fun v => ((levelFull lvl).chains r v).sum (fun s => (missingPairs F s).card))

/-- **The deficit plus the excess is the total number of missing edges.** Per chain the arithmetic is `[k ≥ 1] + (k − 1) = k`, and the deficit counts the chains with
`k ≥ 1` at each top. This is `VON-C-000412`'s `D + Q = P`, with `Q` defined from the chain counts rather than as the residual `P − D` — so the identity has
content. -/
public theorem deficit_add_excess_eq_missingEdgeTotal {lvl : ℕ → ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) (r n : ℕ) :
    ((levelFull lvl).total r n - F.total r n) + F.excess lvl r n = F.missingEdgeTotal lvl r n := by
  classical
  rw [F.total_sub_total_eq_card_missing hlvl r n]
  simp only [excess, missingEdgeTotal]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfilter : (((levelFull lvl).chains r v).filter F.HasMissingEdge) = F.missingChains lvl r v := by
    apply Finset.ext
    intro s
    rw [Finset.mem_filter, F.mem_missingChains]
  have hcard : (F.missingChains lvl r v).card
      = ((levelFull lvl).chains r v).sum (fun s => if F.HasMissingEdge s then 1 else 0) := by
    rw [← hfilter, ← Finset.sum_filter, Finset.card_eq_sum_ones]
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [F.hasMissingEdge_iff_missingPairs_nonempty]
  split_ifs with h
  · have hpos : 0 < (missingPairs F s).card := Finset.card_pos.mpr h
    omega
  · have hzero : (missingPairs F s).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    omega

/-- **The deficit is the missing-edge total exactly when no chain carries two missing edges.** The excess vanishes, which happens exactly when every full chain has at
most one missing edge. At rung 2 a three-node chain has two edges, so "at most one" is the same as "not both" — which is `VON-C-000416`'s measured elbow condition,
and this is the inequality that makes it a theorem. -/
public theorem deficit_eq_missingEdgeTotal_iff {lvl : ℕ → ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) {r n : ℕ} :
    ((levelFull lvl).total r n - F.total r n = F.missingEdgeTotal lvl r n) ↔
      ∀ v ≤ n, ∀ s ∈ (levelFull lvl).chains r v, (missingPairs F s).card ≤ 1 := by
  classical
  have h := F.deficit_add_excess_eq_missingEdgeTotal hlvl r n
  constructor
  · intro heq
    have hz : F.excess lvl r n = 0 := by omega
    intro v hv s hs
    by_contra hcon
    have hk : 2 ≤ (missingPairs F s).card := by omega
    have hmem : v ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsh : s ∈ (levelFull lvl).chains r v := hs
    have hpos : 0 < (missingPairs F s).card - 1 := by omega
    have hle : (missingPairs F s).card - 1
        ≤ ((levelFull lvl).chains r v).sum (fun s => (missingPairs F s).card - 1) :=
      Finset.single_le_sum (f := fun s => (missingPairs F s).card - 1) (fun i _ => Nat.zero_le _) hsh
    have hle' : ((levelFull lvl).chains r v).sum (fun s => (missingPairs F s).card - 1)
        ≤ (Finset.range (n + 1)).sum
            (fun v => ((levelFull lvl).chains r v).sum (fun s => (missingPairs F s).card - 1)) :=
      Finset.single_le_sum (f := fun v => ((levelFull lvl).chains r v).sum
        (fun s => (missingPairs F s).card - 1)) (fun i _ => Nat.zero_le _) hmem
    simp only [excess] at hz
    omega
  · intro hno
    have hz : F.excess lvl r n = 0 := by
      simp only [excess]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv' : v ≤ n := by
        rw [Finset.mem_range] at hv
        omega
      refine Finset.sum_eq_zero fun s hs => ?_
      have := hno v hv' s hs
      omega
    omega

/-- **Two *distinct* edges of one chain have level-disjoint interiors.** If `(a,b)` and `(c,d)` are distinct consecutive pairs of one chain, then `lvl b ≤ lvl c` or
`lvl d ≤ lvl a` — the level intervals cannot overlap in their interiors.

Distinctness is not a convenience: a single pair is trivially both `(a,b)` and `(c,d)`, and then `lvl b ≤ lvl a` is false. What the lemma rules out is a chain
carrying two *different* edges whose level ranges interleave.

`VON-E-215` measured this on 29,408 families with **135,376** realised pairs of co-occurring omissions and **no** exception. The proof needs nothing about the
monotonicity of the labelling, only `chains_lvl_lt` — levels rise along a chain with the node order. If `b ≤ c` the intervals are ordered. If `c < b`, then `c`
cannot lie strictly between `a` and `b` (nothing of the chain does), so `c ≤ a`; `c < a` forces `d ≤ a` by the same argument on the other pair, and `c = a` forces
the two pairs to share their bottom and hence, by the "nothing between" conditions, to be the same pair — excluded. -/
public theorem edge_levels_disjoint {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    {r h : ℕ} {s : Finset ℕ} (hs : s ∈ F.chains r h) {a b c d : ℕ}
    (h1 : ConsecutivePair s a b) (h2 : ConsecutivePair s c d) (hne : (a, b) ≠ (c, d)) :
    lvl b ≤ lvl c ∨ lvl d ≤ lvl a := by
  obtain ⟨ha, hb, hab, hbet1⟩ := h1
  obtain ⟨hc, hd, hcd, hbet2⟩ := h2
  rcases le_or_gt b c with hbc | hcb
  · rcases Nat.lt_or_eq_of_le hbc with hlt | heq
    · exact Or.inl (le_of_lt (chains_lvl_lt (F := F) hlvl hs b hb c hc hlt))
    · exact Or.inl (le_of_eq (congrArg lvl heq))
  · have hca : c ≤ a := by
      by_contra hcon
      exact hbet1 c hc (by omega) hcb
    rcases Nat.lt_or_eq_of_le hca with hlt | heq
    · have hda : d ≤ a := by
        by_contra hcon
        exact hbet2 a ha hlt (by omega)
      rcases Nat.lt_or_eq_of_le hda with hlt2 | heq2
      · exact Or.inr (le_of_lt (chains_lvl_lt (F := F) hlvl hs d hd a ha hlt2))
      · exact Or.inr (le_of_eq (congrArg lvl heq2))
    · -- `c = a`: the two pairs share their bottom, so the "nothing between" conditions make them equal.
      exfalso
      have hba : b ≠ d := by
        intro hbd
        exact hne (by rw [heq, hbd])
      rcases lt_or_gt_of_ne hba with hbd | hbd
      · exact hbet2 b hb hcb hbd
      · have had : a < d := by omega
        exact hbet1 d hd had hbd

end LevelFamily

end Von

