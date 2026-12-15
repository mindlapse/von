module

public import Von.SetTheory.EdgeCountCode
public import Von.SetTheory.EvenCard
public import Von.Combinatorics.InitialSegment

set_option autoImplicit false

/-!
# The upper extremum is exactly the von Neumann numerals

Completes the `E`-programme's upper half. `comparable_of_extremal` says that a set attaining `2E = width(width−1)` has a
totally ordered closure; this module shows such a set is a von Neumann numeral (`exists_vNum_of_comparable`), and conversely
that every `vNum` attains (`two_mul_edgeCount_vNum_eq`):

    two_mul_edgeCount_eq_iff :  2E = width(width−1)  ↔  ∃ n, x = vNum n

The proof is the strategy of `VON-C-000113`: rank induction, with each vertex transitive
(`vertex_transitive_of_comparable`) and its members exactly the closure elements of smaller rank
(`mem_iff_rank_lt_of_comparable`), so the set of member indices is a finite downward-closed subset of `ℕ`, hence an
initial segment (`Finset.eq_range_of_downwardClosed`).

**Note.** This characterises which sets *attain* the extremal value; the global inequality
`2E ≤ width(width−1)` for an arbitrary set is not proved here (see ).
-/

open ZFSet Classical
open scoped BigOperators
universe u

-- the statements below filter the closure by `∈` and by rank, which are decidable only classically; in a `module` file the
-- instances must be installed explicitly for *statement* positions, not only inside proofs
-- only `decEq` is installed: `propDecidable` would change the decidability *terms* the definitions below elaborate to, and
-- the `by classical` bodies of the earlier definitions would then no longer match their statements definitionally
attribute [local instance] Classical.decEq

namespace Von

/-- **A hereditarily finite set whose closure is totally ordered by `∈` is a von Neumann numeral.** -/
public theorem exists_vNum_of_comparable {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hcomp : ∀ v ∈ ZFSet.tc x h, ∀ u ∈ ZFSet.tc x h, v ≠ u → u ∈ v ∨ v ∈ u) :
    ∃ n : ℕ, x = vNum n := by
  classical
  have key : ∀ (a : Ordinal.{u}) (v : ZFSet.{u}), ZFSet.rank v = a →
      v ∈ ZFSet.tc x h → ∃ n, v = vNum n := by
    intro a
    refine WellFoundedLT.induction a (motive := fun a : Ordinal.{u} =>
      ∀ (z : ZFSet.{u}), ZFSet.rank z = a → z ∈ ZFSet.tc x h → ∃ n : ℕ, z = vNum n) ?_
    intro a ih z hrank hz
    have hhf : ZFSet.HF z := ZFSet.HF.of_mem_tc h hz
    -- every member of `z` is already a numeral, by the induction hypothesis
    have hjex : ∀ u ∈ z, ∃ k : ℕ, u = vNum k := by
      intro u hu
      exact ih (ZFSet.rank u) (by rw [← hrank]; exact ZFSet.rank_lt_of_mem hu) u rfl
        (ZFSet.tc_closed h hz hu)
    -- choose the index of each member
    set j : ZFSet.{u} → ℕ := fun u => if hu : u ∈ z then Classical.choose (hjex u hu) else 0 with hj
    have hjprop : ∀ (u : ZFSet.{u}) (hu : u ∈ z), u = vNum (j u) := by
      intro u hu
      have hval : j u = Classical.choose (hjex u hu) := by
        rw [hj]; exact dite_eq_left hu
      rw [hval]
      exact Classical.choose_spec (hjex u hu)
    -- the set of indices of the members
    set S : Finset ℕ := (ZFSet.elems z hhf).image j with hS
    -- `j` is injective on the members of `z`
    have hinj : Set.InjOn j ↑(ZFSet.elems z hhf) := by
      intro u hu u' hu' hEq
      have hu1 : u ∈ z := ZFSet.mem_elems.mp hu
      have hu2 : u' ∈ z := ZFSet.mem_elems.mp hu'
      rw [hjprop u hu1, hjprop u' hu2, hEq]
    have hcard : S.card = (ZFSet.elems z hhf).card := by
      rw [hS]
      exact Finset.card_image_of_injOn hinj
    -- `S` is downward closed: `z` is a transitive set
    have hdown : ∀ i ∈ S, ∀ k : ℕ, k < i → k ∈ S := by
      intro i hi k hk
      rw [hS, Finset.mem_image] at hi ⊢
      obtain ⟨u, hu, rfl⟩ := hi
      have hui : u ∈ z := ZFSet.mem_elems.mp hu
      have hmem : vNum k ∈ u := by
        rw [hjprop u hui]
        exact (vNum_mem_iff (j u) (vNum k)).mpr ⟨k, hk, rfl⟩
      have hvk : vNum k ∈ z := vertex_transitive_of_comparable h hcomp hz hui hmem
      exact ⟨vNum k, ZFSet.mem_elems.mpr hvk, (vNum_injective (hjprop (vNum k) hvk)).symm⟩
    have hrange : S = Finset.range S.card := Finset.eq_range_of_downwardClosed hdown
    refine ⟨S.card, ?_⟩
    apply ZFSet.ext
    intro w
    constructor
    · intro hw
      have hw' : w ∈ ZFSet.elems z hhf := ZFSet.mem_elems.mpr hw
      have hjw : j w ∈ S := by
        rw [hS]
        exact Finset.mem_image.mpr ⟨w, hw', rfl⟩
      have hlt : j w < S.card := by
        rw [hrange] at hjw
        exact Finset.mem_range.mp hjw
      exact (vNum_mem_iff S.card w).mpr ⟨j w, hlt, hjprop w hw⟩
    · intro hw
      obtain ⟨i, hi, hwv⟩ := (vNum_mem_iff S.card w).mp hw
      have hiS : i ∈ S := by
        rw [hrange]
        exact Finset.mem_range.mpr hi
      rw [hS, Finset.mem_image] at hiS
      obtain ⟨u, hu, hju⟩ := hiS
      have hui : u ∈ z := ZFSet.mem_elems.mp hu
      rw [hwv, ← hju, ← hjprop u hui]
      exact hui
  exact key (ZFSet.rank x) x rfl (ZFSet.self_mem_tc h)

/-- **The upper extremum is exactly the von Neumann numerals** ( + composed): a hereditarily finite set
attaining `2E = width(width−1)` is a von Neumann numeral. -/
public theorem exists_vNum_of_extremal {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hext : 2 * ZFSet.edgeCount x h
      = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1)) :
    ∃ n : ℕ, x = vNum n :=
  exists_vNum_of_comparable h (comparable_of_extremal h hext)

/-- **A von Neumann numeral attains the bound** (the converse direction, `vNum` family). -/
public theorem exists_vNum_unique {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hcomp : ∀ v ∈ ZFSet.tc x h, ∀ u ∈ ZFSet.tc x h, v ≠ u → u ∈ v ∨ v ∈ u) :
    ∃! n : ℕ, x = vNum n := by
  obtain ⟨n, hn⟩ := exists_vNum_of_comparable h hcomp
  exact ⟨n, hn, fun m hm => vNum_injective (hm.symm.trans hn)⟩

/-- **Complete characterisation of the upper extremum**: a hereditarily finite set attains `2E = width(width−1)` if and
only if it is a von Neumann numeral. -/
public theorem two_mul_edgeCount_eq_iff {x : ZFSet.{u}} (h : ZFSet.HF x) :
    2 * ZFSet.edgeCount x h = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) ↔
      ∃ n : ℕ, x = vNum n := by
  constructor
  · exact exists_vNum_of_extremal h
  · rintro ⟨n, rfl⟩
    exact two_mul_edgeCount_vNum_eq n


/-- `2 * C(n,2) = n(n−1)`. -/
public theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (n - 1), by rw [hk]; ring⟩
    · exact ⟨n * k, by rw [show n - 1 = 2 * k by omega]; ring⟩
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' heven

/-- **The squeeze**: `width − 1 ≤ E ≤ C(width, 2)`, for every hereditarily finite set. -/
public theorem edgeCount_squeeze (x : ZFSet.{u}) (h : ZFSet.HF x) :
    (ZFSet.tc x h).card - 1 ≤ ZFSet.edgeCount x h ∧
      ZFSet.edgeCount x h ≤ (ZFSet.tc x h).card.choose 2 := by
  refine ⟨?_, edgeCount_le_choose x h⟩
  have h1 := card_tc_le_edgeCount_succ x h
  omega

/-- **The upper extremum in binomial form**: `E = C(width,2) ⟺ x` is a von Neumann numeral. -/
public theorem edgeCount_eq_choose_iff {x : ZFSet.{u}} (h : ZFSet.HF x) :
    ZFSet.edgeCount x h = (ZFSet.tc x h).card.choose 2 ↔ ∃ n : ℕ, x = vNum n := by
  have hconv : 2 * ((ZFSet.tc x h).card.choose 2)
      = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) := two_mul_choose_two _
  rw [← two_mul_edgeCount_eq_iff h]
  constructor
  · intro he
    rw [he, hconv]
  · intro h2
    omega

/-- **Both extrema, both ways**: the squeeze is attained at each end, and only by the corresponding numeral family. -/
public theorem edgeCount_extrema {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1 ↔ ∃ r : ℕ, x = chain r) ∧
      (ZFSet.edgeCount x h = (ZFSet.tc x h).card.choose 2 ↔ ∃ n : ℕ, x = vNum n) :=
  ⟨edgeCount_eq_iff_exists_chain x h, edgeCount_eq_choose_iff h⟩


/-- The ordered membership pairs of the closure: `(u, v)` with `u ∈ v`, both in `tc x`. -/
public noncomputable def memPairs (x : ZFSet.{u}) (h : ZFSet.HF x) :
    Finset (ZFSet.{u} × ZFSet.{u}) := by
  classical
  exact (ZFSet.tc x h ×ˢ ZFSet.tc x h).filter (fun p => p.2 ∈ p.1)

/-- The **incomparable** ordered pairs of the closure: distinct, and unrelated by `∈` either way. -/
public noncomputable def incomparablePairs (x : ZFSet.{u}) (h : ZFSet.HF x) :
    Finset (ZFSet.{u} × ZFSet.{u}) := by
  classical
  exact (ZFSet.tc x h ×ˢ ZFSet.tc x h).filter
    (fun p => p.1 ≠ p.2 ∧ ¬ (p.1 ∈ p.2) ∧ ¬ (p.2 ∈ p.1))

/-- The members of a vertex, viewed inside the closure. -/
public noncomputable def vertexMembers (x : ZFSet.{u}) (h : ZFSet.HF x) (a : ZFSet.{u}) :
    Finset ZFSet.{u} := by
  classical
  exact (ZFSet.tc x h).filter (fun b => b ∈ a)

/-- The members of a vertex, viewed inside the closure, are exactly that vertex's elements. -/
public theorem vertexMembers_eq_elems {x : ZFSet.{u}} (h : ZFSet.HF x) {a : ZFSet.{u}}
    (ha : a ∈ ZFSet.tc x h) :
    vertexMembers x h a = ZFSet.elems a (ZFSet.HF.of_mem_tc h ha) := by
  classical
  ext b
  rw [vertexMembers, Finset.mem_filter, ZFSet.mem_elems]
  exact ⟨fun hb => hb.2, fun hb => ⟨ZFSet.tc_closed h ha hb, hb⟩⟩

/-- **Membership in `vertexMembers`**, available outside the module (the definition itself is opaque across module
boundaries, so downstream results rewrite through this instead of unfolding). -/
public theorem mem_vertexMembers {x : ZFSet.{u}} (h : ZFSet.HF x) {a z : ZFSet.{u}} :
    z ∈ vertexMembers x h a ↔ z ∈ ZFSet.tc x h ∧ z ∈ a := by
  classical
  rw [vertexMembers, Finset.mem_filter]

/-- **`E` is the number of ordered membership pairs in the closure.** -/
public theorem card_memPairs {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memPairs x h).card = ZFSet.edgeCount x h := by
  classical
  have hprod := Finset.sum_card_filter_eq_card_filter_product (ZFSet.tc x h) (fun a b => b ∈ a)
  calc (memPairs x h).card
      = ∑ a ∈ ZFSet.tc x h, (vertexMembers x h a).card := hprod.symm
    _ = ∑ a ∈ ZFSet.tc x h, ZFSet.setCard a := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [vertexMembers_eq_elems h ha, ZFSet.setCard_eq (ZFSet.HF.of_mem_tc h ha)]
    _ = ZFSet.edgeCount x h := (ZFSet.edgeCount_eq_sum_setCard x h).symm

/-- **The deficit is the incomparable pairs.** The closure's pairs split four ways — `u ∈ v`, `v ∈ u`, `u = v`, and
incomparable — so `2E + #incomparable = width² − width`. This is what `C(width,2) − E` *means*. -/
public theorem card_incomparablePairs {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (incomparablePairs x h).card + 2 * ZFSet.edgeCount x h + (ZFSet.tc x h).card
      = (ZFSet.tc x h).card * (ZFSet.tc x h).card := by
  classical
  set A := ZFSet.tc x h with hA
  set F : Finset (ZFSet.{u} × ZFSet.{u}) := A ×ˢ A with hF
  set P : Finset (ZFSet.{u} × ZFSet.{u}) := F.filter (fun p => p.2 ∈ p.1) with hP
  set T : Finset (ZFSet.{u} × ZFSet.{u}) := F.filter (fun p => p.1 ∈ p.2) with hT
  set D : Finset (ZFSet.{u} × ZFSet.{u}) := F.filter (fun p => p.1 = p.2) with hD
  have hNeq : incomparablePairs x h = F.filter (fun p => p.1 ≠ p.2 ∧ ¬ (p.1 ∈ p.2) ∧ ¬ (p.2 ∈ p.1)) := by
    rw [incomparablePairs, hF, hA]
  have hPcard : P.card = ZFSet.edgeCount x h := by
    rw [hP, hF, hA]; exact card_memPairs h
  have hTcard : T.card = ZFSet.edgeCount x h := by
    rw [← hPcard]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hFp, h12⟩ := Finset.mem_filter.mp (hT ▸ hp)
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hFp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, h12⟩
    · intro p _ q _ he
      have h1 : p.2 = q.2 := congrArg Prod.fst he
      have h2 : p.1 = q.1 := congrArg Prod.snd he
      exact Prod.ext h2 h1
    · intro q hq
      obtain ⟨hFq, h21⟩ := Finset.mem_filter.mp (hP ▸ hq)
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hFq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, h21⟩, rfl⟩
  have hDcard : D.card = A.card := by
    have hDeq : D = A.image (fun a => (a, a)) := by
      rw [hD, hF]
      ext p
      constructor
      · intro hp
        obtain ⟨hFp, he⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, _⟩ := Finset.mem_product.mp hFp
        exact Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl he⟩
      · intro hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩
    rw [hDeq]
    exact Finset.card_image_of_injOn (fun a _ b _ hab => by simpa using congrArg Prod.fst hab)
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp' := Finset.mem_filter.mp (hP ▸ hp)
    have hq' := Finset.mem_filter.mp (hT ▸ hq)
    exact absurd (ZFSet.rank_lt_of_mem hq'.2) (not_lt.mpr (le_of_lt (ZFSet.rank_lt_of_mem hp'.2)))
  have hPD : Disjoint P D := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp' := Finset.mem_filter.mp (hP ▸ hp)
    have hq' := Finset.mem_filter.mp (hD ▸ hq)
    rw [← hq'.2] at hp'
    exact absurd (ZFSet.rank_lt_of_mem hp'.2) (lt_irrefl _)
  have hTD : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp' := Finset.mem_filter.mp (hT ▸ hp)
    have hq' := Finset.mem_filter.mp (hD ▸ hq)
    rw [← hq'.2] at hp'
    exact absurd (ZFSet.rank_lt_of_mem hp'.2) (lt_irrefl _)
  have hNcomp : F.filter (fun p => p.1 ≠ p.2 ∧ ¬ (p.1 ∈ p.2) ∧ ¬ (p.2 ∈ p.1))
      = F.filter (fun p => p ∉ P ∪ T ∪ D) := by
    refine Finset.filter_congr ?_
    intro p hp
    constructor
    · rintro ⟨hne, h12, h21⟩ hmem
      rcases Finset.mem_union.mp hmem with hmem | hmem
      · rcases Finset.mem_union.mp hmem with h' | h'
        · have := Finset.mem_filter.mp (hP ▸ h')
          exact h21 this.2
        · have := Finset.mem_filter.mp (hT ▸ h')
          exact h12 this.2
      · have := Finset.mem_filter.mp (hD ▸ hmem)
        exact hne this.2
    · intro hnot
      refine ⟨?_, ?_, ?_⟩
      · intro he
        have hDmem : p ∈ D := hD.symm ▸ Finset.mem_filter.mpr ⟨hp, he⟩
        exact hnot (show p ∈ P ∪ T ∪ D from Finset.mem_union.mpr (Or.inr hDmem))
      · intro h12
        have hTmem : p ∈ T := hT.symm ▸ Finset.mem_filter.mpr ⟨hp, h12⟩
        exact hnot (show p ∈ P ∪ T ∪ D from
          Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hTmem))))
      · intro h21
        have hPmem : p ∈ P := hP.symm ▸ Finset.mem_filter.mpr ⟨hp, h21⟩
        exact hnot (show p ∈ P ∪ T ∪ D from
          Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hPmem))))
  have hPTDsub : P ∪ T ∪ D ⊆ F := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp (hP ▸ h)).1
      · exact (Finset.mem_filter.mp (hT ▸ h)).1
    · exact (Finset.mem_filter.mp (hD ▸ h)).1
  have hPTD : P ∪ T ∪ D = F.filter (fun p => p ∈ P ∪ T ∪ D) := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun hp => ⟨hPTDsub hp, hp⟩, fun hp => hp.2⟩
  have hsum : (incomparablePairs x h).card + (P ∪ T ∪ D).card = F.card := by
    have h1 : (incomparablePairs x h).card = (F.filter (fun p => p ∉ P ∪ T ∪ D)).card :=
      congrArg Finset.card (hNeq.trans hNcomp)
    have h2 : (P ∪ T ∪ D).card = (F.filter (fun p => p ∈ P ∪ T ∪ D)).card :=
      congrArg Finset.card hPTD
    rw [h1, h2, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not (s := F) (p := fun q => q ∈ P ∪ T ∪ D)
  have hunion : (P ∪ T ∪ D).card = 2 * ZFSet.edgeCount x h + A.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPD, hTD⟩),
      Finset.card_union_of_disjoint hPT, hPcard, hTcard, hDcard]
    omega
  have hFcard : F.card = A.card * A.card := by
    rw [hF, Finset.card_product]
  omega

/-- **The deficit is half the incomparable ordered pairs**: `C(width,2) − E` counts how far the closure is from being
totally ordered — and it vanishes exactly for the von Neumann numerals. -/
public theorem card_incomparable_eq {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (incomparablePairs x h).card
      = 2 * ((ZFSet.tc x h).card.choose 2 - ZFSet.edgeCount x h) := by
  have hmain := card_incomparablePairs h
  have hconv := two_mul_choose_two (ZFSet.tc x h).card
  have hle := edgeCount_le_choose x h
  have hw : (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1)
      = (ZFSet.tc x h).card * (ZFSet.tc x h).card - (ZFSet.tc x h).card :=
    by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega


/-- Distinct closure elements of equal rank: ordered pairs. -/
public noncomputable def sameRankPairs (x : ZFSet.{u}) (h : ZFSet.HF x) :
    Finset (ZFSet.{u} × ZFSet.{u}) := by
  classical
  exact (ZFSet.tc x h ×ˢ ZFSet.tc x h).filter
    (fun p => p.1 ≠ p.2 ∧ ZFSet.rank p.1 = ZFSet.rank p.2)

/-- **Same-rank pairs are incomparable.** -/
public theorem sameRankPairs_subset_incomparable {x : ZFSet.{u}} (h : ZFSet.HF x) :
    sameRankPairs x h ⊆ incomparablePairs x h := by
  classical
  intro p hp
  unfold sameRankPairs at hp
  obtain ⟨hFp, hne, hrank⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hFp
  unfold incomparablePairs
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne, ?_, ?_⟩
  · intro hmem
    have := ZFSet.rank_lt_of_mem hmem
    rw [hrank] at this
    exact absurd this (lt_irrefl _)
  · intro hmem
    have := ZFSet.rank_lt_of_mem hmem
    rw [hrank] at this
    exact absurd this (lt_irrefl _)

/-- **The sharpened upper bound**: `2E + #(same-rank pairs) ≤ width(height−1)`, i.e. `E` plus *half* the same-rank pairs is
at most `C(width,2)` — and every same-rank pair is incomparable, so this is strictly sharper than the clique bound as soon
as some level carries two vertices. -/
public theorem two_mul_edgeCount_add_sameRank_le {x : ZFSet.{u}} (h : ZFSet.HF x) :
    2 * ZFSet.edgeCount x h + (sameRankPairs x h).card
      ≤ (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) := by
  have hsub := Finset.card_le_card (sameRankPairs_subset_incomparable h)
  have hpart := card_incomparablePairs h
  have hw : (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1)
      = (ZFSet.tc x h).card * (ZFSet.tc x h).card - (ZFSet.tc x h).card :=
    by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- Same-rank pairs come in transpose pairs: a nonzero count is at least two. -/
public theorem two_le_card_sameRankPairs {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hpos : 0 < (sameRankPairs x h).card) : 2 ≤ (sameRankPairs x h).card := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  unfold sameRankPairs at hp ⊢
  obtain ⟨hFp, hne, hrank⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hFp
  have hq : (p.2, p.1) ∈ (ZFSet.tc x h ×ˢ ZFSet.tc x h).filter
      (fun q => q.1 ≠ q.2 ∧ ZFSet.rank q.1 = ZFSet.rank q.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, fun he => hne he.symm, hrank.symm⟩
  have hsub : ({p, (p.2, p.1)} : Finset (ZFSet.{u} × ZFSet.{u})) ⊆
      (ZFSet.tc x h ×ˢ ZFSet.tc x h).filter
        (fun q => q.1 ≠ q.2 ∧ ZFSet.rank q.1 = ZFSet.rank q.2) := by
    intro q hq'
    rcases Finset.mem_insert.mp hq' with rfl | hq'
    · exact hp
    · rw [Finset.mem_singleton.mp hq']; exact hq
  have hne2 : p ≠ (p.2, p.1) := by
    intro he
    exact hne (congrArg Prod.fst he)
  calc 2 = ({p, (p.2, p.1)} : Finset (ZFSet.{u} × ZFSet.{u})).card := by simp [hne2]
    _ ≤ _ := Finset.card_le_card hsub

/-- **The clique bound is never tight off the numerals.** If two distinct vertices share a rank, then
`E < C(width, 2)`: the sharpened level-profile bound is genuinely sharper. -/
public theorem edgeCount_lt_choose_of_sameRank {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hpos : 0 < (sameRankPairs x h).card) :
    ZFSet.edgeCount x h < (ZFSet.tc x h).card.choose 2 := by
  have h1 := two_mul_edgeCount_add_sameRank_le h
  have hsr := two_le_card_sameRankPairs h hpos
  have h2 := two_mul_choose_two (ZFSet.tc x h).card
  omega


/-- Ordered pairs, in strictly increasing rank order, where the lower vertex is **not** a member of the higher one. -/
public noncomputable def crossNonEdges (x : ZFSet.{u}) (h : ZFSet.HF x) :
    Finset (ZFSet.{u} × ZFSet.{u}) := by
  classical
  exact (ZFSet.tc x h ×ˢ ZFSet.tc x h).filter
    (fun p => (ZFSet.rank p.1 < ZFSet.rank p.2 ∧ ¬ (p.1 ∈ p.2)) ∨
              (ZFSet.rank p.2 < ZFSet.rank p.1 ∧ ¬ (p.2 ∈ p.1)))

/-- **The oriented half of the defect.**  Of the two orientations `crossNonEdges` records, the one with the lower vertex first is
the plain low-to-high pair set — the form in which the code layer counts the same defect (`VON-C-000379`, `-000382`). -/
public theorem filter_crossNonEdges_rank_lt {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (crossNonEdges x h).filter (fun p => ZFSet.rank p.1 < ZFSet.rank p.2)
      = (ZFSet.tc x h ×ˢ ZFSet.tc x h).filter
          (fun p => ZFSet.rank p.1 < ZFSet.rank p.2 ∧ ¬ (p.1 ∈ p.2)) := by
  classical
  rw [crossNonEdges, Finset.filter_filter]
  refine Finset.filter_congr ?_
  intro p _
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h2, h1.2⟩
    · exact absurd h2 (not_lt.mpr (le_of_lt h1.1))
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl ⟨h1, h2⟩, h1⟩

/-- **The defect splits.** `incomparablePairs = sameRankPairs ⊔ crossNonEdges`. -/
public theorem incomparablePairs_eq_union {x : ZFSet.{u}} (h : ZFSet.HF x) :
    incomparablePairs x h = sameRankPairs x h ∪ crossNonEdges x h := by
  classical
  ext p
  constructor
  · intro hp
    unfold incomparablePairs at hp
    obtain ⟨hFp, hne, h12, h21⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hFp
    rcases lt_trichotomy (ZFSet.rank p.1) (ZFSet.rank p.2) with hlt | heq | hgt
    · unfold crossNonEdges
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1, h2⟩, Or.inl ⟨hlt, h12⟩⟩))
    · unfold sameRankPairs
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne, heq⟩))
    · unfold crossNonEdges
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1, h2⟩, Or.inr ⟨hgt, h21⟩⟩))
  · intro hp
    rcases Finset.mem_union.mp hp with hP | hC
    · unfold sameRankPairs at hP
      obtain ⟨hFp, hne, heq⟩ := Finset.mem_filter.mp hP
      unfold incomparablePairs
      refine Finset.mem_filter.mpr ⟨hFp, hne, ?_, ?_⟩
      · intro hmem
        exact absurd (ZFSet.rank_lt_of_mem hmem) (not_lt.mpr (le_of_eq heq.symm))
      · intro hmem
        exact absurd (ZFSet.rank_lt_of_mem hmem) (not_lt.mpr (le_of_eq heq))
    · unfold crossNonEdges at hC
      obtain ⟨hFp, hcase⟩ := Finset.mem_filter.mp hC
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hFp
      unfold incomparablePairs
      rcases hcase with ⟨hlt, h12⟩ | ⟨hgt, h21⟩
      · refine Finset.mem_filter.mpr ⟨hFp, ?_, h12, ?_⟩
        · intro he
          rw [he] at hlt
          exact absurd hlt (lt_irrefl _)
        · intro hmem
          exact absurd (ZFSet.rank_lt_of_mem hmem) (not_lt.mpr (le_of_lt hlt))
      · refine Finset.mem_filter.mpr ⟨hFp, ?_, ?_, h21⟩
        · intro he
          rw [he] at hgt
          exact absurd hgt (lt_irrefl _)
        · intro hmem
          exact absurd (ZFSet.rank_lt_of_mem hmem) (not_lt.mpr (le_of_lt hgt))

/-- **The two classes are disjoint.** -/
public theorem disjoint_sameRank_crossNonEdges {x : ZFSet.{u}} (h : ZFSet.HF x) :
    Disjoint (sameRankPairs x h) (crossNonEdges x h) := by
  classical
  rw [Finset.disjoint_left]
  intro p hP hC
  unfold sameRankPairs at hP
  unfold crossNonEdges at hC
  obtain ⟨_, _, heq⟩ := Finset.mem_filter.mp hP
  obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hC
  rcases hcase with ⟨hlt, _⟩ | ⟨hgt, _⟩
  · rw [heq] at hlt
    exact absurd hlt (lt_irrefl _)
  · rw [heq] at hgt
    exact absurd hgt (lt_irrefl _)

/-- **The defect decomposes**: `#incomparable = #sameRankPairs + #crossNonEdges`, hence
`2E + #sameRankPairs + #crossNonEdges = width(width−1)`. -/
public theorem card_incomparable_split {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (incomparablePairs x h).card
        = (sameRankPairs x h).card + (crossNonEdges x h).card
      ∧ 2 * ZFSet.edgeCount x h + (sameRankPairs x h).card + (crossNonEdges x h).card
        = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) := by
  have hunion := incomparablePairs_eq_union h
  have hdisj := disjoint_sameRank_crossNonEdges h
  have hcard : (incomparablePairs x h).card
      = (sameRankPairs x h).card + (crossNonEdges x h).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨hcard, ?_⟩
  have hpart := card_incomparablePairs h
  have hw : (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1)
      = (ZFSet.tc x h).card * (ZFSet.tc x h).card - (ZFSet.tc x h).card :=
    by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega


/-- The members listed by `crossNonEdges` lie in the closure. -/
public theorem crossNonEdges_mem_tc {x : ZFSet.{u}} (h : ZFSet.HF x) {p : ZFSet.{u} × ZFSet.{u}}
    (hp : p ∈ crossNonEdges x h) :
    p.1 ∈ ZFSet.tc x h ∧ p.2 ∈ ZFSet.tc x h :=
  Finset.mem_product.mp (Finset.mem_filter.mp (by unfold crossNonEdges at hp; exact hp)).1

/-- Swapping coordinates preserves `crossNonEdges`. -/
public theorem swap_mem_crossNonEdges {x : ZFSet.{u}} (h : ZFSet.HF x) {p : ZFSet.{u} × ZFSet.{u}}
    (hp : p ∈ crossNonEdges x h) : Prod.swap p ∈ crossNonEdges x h := by
  classical
  obtain ⟨h1, h2⟩ := crossNonEdges_mem_tc h hp
  have hcase := Finset.mem_filter.mp (by unfold crossNonEdges at hp; exact hp)
  unfold crossNonEdges
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, ?_⟩
  rcases hcase.2 with ⟨hlt, hne⟩ | ⟨hgt, hne⟩
  · exact Or.inr ⟨hlt, hne⟩
  · exact Or.inl ⟨hgt, hne⟩

/-- Swapping coordinates preserves `sameRankPairs`. -/
public theorem swap_mem_sameRankPairs {x : ZFSet.{u}} (h : ZFSet.HF x)
    {p : ZFSet.{u} × ZFSet.{u}} (hp : p ∈ sameRankPairs x h) :
    Prod.swap p ∈ sameRankPairs x h := by
  classical
  simp only [sameRankPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
  obtain ⟨⟨h1, h2⟩, hne, heq⟩ := hp
  exact ⟨⟨h2, h1⟩, fun hh => hne hh.symm, heq.symm⟩

/-- **Cross-non-edge counts are even.**  One application of `Finset.even_card_of_involution`: swapping coordinates preserves
the set and has no fixed point, since a fixed point would force `rank u < rank u`. -/
public theorem even_card_crossNonEdges {x : ZFSet.{u}} (h : ZFSet.HF x) :
    2 ∣ (crossNonEdges x h).card := by
  refine even_iff_two_dvd.mp (Finset.even_card_of_involution _ Prod.swap ?_ ?_ ?_)
  · intro p hp
    exact swap_mem_crossNonEdges h hp
  · intro p _
    exact Prod.swap_swap p
  · intro p hp hfix
    have hpred := (Finset.mem_filter.mp (by unfold crossNonEdges at hp; exact hp)).2
    have h12 : p.2 = p.1 := congrArg Prod.fst hfix
    rw [h12] at hpred
    rcases hpred with ⟨hlt, -⟩ | ⟨hlt, -⟩ <;> exact absurd hlt (lt_irrefl _)

/-- **Same-rank pair counts are even** — the second application of the same lemma, which needs no rank comparison either. -/
public theorem even_card_sameRankPairs {x : ZFSet.{u}} (h : ZFSet.HF x) :
    2 ∣ (sameRankPairs x h).card := by
  refine even_iff_two_dvd.mp (Finset.even_card_of_involution _ Prod.swap ?_ ?_ ?_)
  · intro p hp
    exact swap_mem_sameRankPairs h hp
  · intro p _
    exact Prod.swap_swap p
  · intro p hp hfix
    have hne := (Finset.mem_filter.mp hp).2.1
    have h12 : p.2 = p.1 := congrArg Prod.fst hfix
    exact hne h12.symm

/-- **Profile-refined upper bound**: `2E ≤ width(width−1) − #sameRank`, with no assumption on the profile. -/
public theorem two_mul_edgeCount_le_sub_sameRank {x : ZFSet.{u}} (h : ZFSet.HF x) :
    2 * ZFSet.edgeCount x h
      ≤ (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) - (sameRankPairs x h).card := by
  have hsplit := (card_incomparable_split h).2
  have hnonneg : 0 ≤ (crossNonEdges x h).card := Nat.zero_le _
  omega

/-- **Zero cross-non-edges means every lower-rank vertex is a member.** -/
public theorem crossNonEdges_card_eq_zero_iff {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (crossNonEdges x h).card = 0
      ↔ ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, ZFSet.rank u < ZFSet.rank v → u ∈ v := by
  classical
  constructor
  · intro hcard u hu v hv hlt
    by_contra hnot
    have hmem : (u, v) ∈ crossNonEdges x h := by
      unfold crossNonEdges
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, Or.inl ⟨hlt, hnot⟩⟩
    have : 0 < (crossNonEdges x h).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · intro hnone
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro p hp
    unfold crossNonEdges at hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hnot⟩ | ⟨hlt, hnot⟩
    · exact hnot (hnone p.1 h1 p.2 h2 hlt)
    · exact hnot (hnone p.2 h2 p.1 h1 hlt)

/-- **Equality in the profile bound is downward closure in the rank order**: `E` is maximal for its rank profile exactly when every
vertex contains every lower-rank vertex. -/
public theorem two_mul_edgeCount_eq_iff_contains_lower {x : ZFSet.{u}} (h : ZFSet.HF x) :
    2 * ZFSet.edgeCount x h
        = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) - (sameRankPairs x h).card
      ↔ ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, ZFSet.rank u < ZFSet.rank v → u ∈ v := by
  have hsplit := (card_incomparable_split h).2
  constructor
  · intro heq
    have hzero : (crossNonEdges x h).card = 0 := by omega
    exact (crossNonEdges_card_eq_zero_iff h).mp hzero
  · intro hnone
    have hzero : (crossNonEdges x h).card = 0 := (crossNonEdges_card_eq_zero_iff h).mpr hnone
    omega

/-- **The cross-non-edge count is twice its lower-rank half**: `#crossNon = 2 · #{p : rank p.1 < rank p.2}`.

This is the *quantitative* form of the symmetry `swap_mem_crossNonEdges`: each unordered incomparable cross-level pair contributes
exactly two ordered pairs, one in each orientation.  It makes the parity structural rather than arithmetic, and it removes the
parity from the interval question: if the realised values of `#crossNon` form an interval of even numbers, then the number
of unordered incomparable cross-level pairs forms an interval of *integers*. -/
public theorem card_crossNonEdges_eq_two_mul {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (crossNonEdges x h).card
      = 2 * ((crossNonEdges x h).filter (fun p => ZFSet.rank p.1 < ZFSet.rank p.2)).card := by
  classical
  set s := crossNonEdges x h with hs
  set A : Finset (ZFSet.{u} × ZFSet.{u}) := s.filter (fun p => ZFSet.rank p.1 < ZFSet.rank p.2) with hA
  have hAsub : A ⊆ s := Finset.filter_subset _ _
  have himgsub : A.image Prod.swap ⊆ s := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact swap_mem_crossNonEdges h (hAsub hp)
  have hcover : s ⊆ A ∪ A.image Prod.swap := by
    intro p hp
    have hcase := Finset.mem_filter.mp (hs ▸ hp)
    rcases hcase.2 with ⟨hlt, _⟩ | ⟨hgt, _⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, hlt⟩))
    · have hswap : Prod.swap p ∈ A :=
        Finset.mem_filter.mpr ⟨swap_mem_crossNonEdges h hp, by simpa [Prod.swap] using hgt⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨Prod.swap p, hswap, by simp⟩))
  have hunion : s = A ∪ A.image Prod.swap :=
    Finset.Subset.antisymm hcover (Finset.union_subset hAsub himgsub)
  have hdisj : Disjoint A (A.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨q, hqA, hqp⟩ := Finset.mem_image.mp hq
    have hpA : ZFSet.rank p.1 < ZFSet.rank p.2 := (Finset.mem_filter.mp hp).2
    have hqA' : ZFSet.rank q.1 < ZFSet.rank q.2 := (Finset.mem_filter.mp hqA).2
    rw [← hqp] at hpA
    simp only [Prod.swap] at hpA
    exact absurd hpA (not_lt.mpr (le_of_lt hqA'))
  have himg : (A.image Prod.swap).card = A.card :=
    Finset.card_image_of_injOn (fun a _ b _ hab => by
      have := congrArg Prod.swap hab
      simpa [Prod.swap_swap] using this)
  rw [hunion, Finset.card_union_of_disjoint hdisj, himg, two_mul]

end Von
