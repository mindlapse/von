module

public import Mathlib.Tactic
public import Von.SetTheory.RankTower
public import Von.SetTheory.ZFFinite

set_option autoImplicit false

/-!
# The root-free transitive closure is a closure operator without exceptions

`VON-C-000045` established that `tc x = {y | Reach x y}` is extensive, transitive and minimal, but *monotone only
away from `x`*, and pinned the exception on a root/rest asymmetry.  This module diagnoses it differently: the
exception is an **artifact of the definition**.

`tc` puts the root inside the closure.  The standard transitive closure does not — it is the union of the
closures of the *members*, and it is recovered from `tc` by erasing the root:

    transClos x = tc x \ {x}

With that definition every closure law holds **unconditionally**: extensive, monotone, transitive, minimal.  The
root exception in `VON-C-000045` was not structural; it was a consequence of choosing to remember the root.
-/

open ZFSet Classical
universe u

namespace Von

/-- The **root-free** transitive closure: `tc x` with the root removed.  This is the union of the closures of the
members of `x`, i.e. the least transitive set containing `x` as a subset. -/
public noncomputable def transClos (x : ZFSet.{u}) (h : ZFSet.HF x) : ZFSet.{u} :=
  ZFSet.ofFinset ((ZFSet.tc x h).erase x)

public theorem mem_transClos {x : ZFSet.{u}} (h : ZFSet.HF x) {v : ZFSet.{u}} :
    v ∈ transClos x h ↔ v ∈ ZFSet.tc x h ∧ v ≠ x := by
  rw [transClos, ZFSet.mem_ofFinset, Finset.mem_erase]
  exact ⟨fun hv => ⟨hv.2, hv.1⟩, fun hv => ⟨hv.2, hv.1⟩⟩

/-- **Extensive**: `x` is a subset of its root-free closure. -/
public theorem subset_transClos {x : ZFSet.{u}} (h : ZFSet.HF x) : x ⊆ transClos x h := by
  intro y hy
  refine (mem_transClos h).mpr ⟨ZFSet.mem_tc_of_mem h hy, fun heq => ?_⟩
  have hxx : x ∈ x := heq ▸ hy
  exact ZFSet.mem_wf.asymm.asymm x x hxx hxx

/-- **Monotone**, with no side condition. -/
public theorem transClos_mono {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y) (hxy : x ⊆ y) :
    transClos x hx ⊆ transClos y hy := by
  intro v hv
  obtain ⟨hvtc, hvx⟩ := (mem_transClos hx).mp hv
  have hvytc : v ∈ ZFSet.tc y hy :=
    ZFSet.mem_tc.mpr (ZFSet.Reach.mono_of_ne hxy (ZFSet.mem_tc.mp hvtc) hvx)
  refine (mem_transClos hy).mpr ⟨hvytc, fun hvy => ?_⟩
  have hvr : ZFSet.rank v < ZFSet.rank x :=
    rank_lt_of_reach_of_ne hx (ZFSet.mem_tc.mp hvtc) hvx
  rw [← hvy] at hxy
  exact absurd hvr (not_lt.mpr (ZFSet.rank_mono hxy))

/-- **Transitive**: members of members of the closure are in the closure. -/
public theorem transClos_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) : (transClos x h).IsTransitive := by
  intro z hz w hw
  obtain ⟨hztc, hzx⟩ := (mem_transClos h).mp hz
  have hwtc : w ∈ ZFSet.tc x h := ZFSet.mem_tc.mpr
    (ZFSet.Reach.step (ZFSet.mem_tc.mp hztc) hw)
  refine (mem_transClos h).mpr ⟨hwtc, fun hwx => ?_⟩
  have hzrank : ZFSet.rank z < ZFSet.rank x :=
    rank_lt_of_reach_of_ne h (ZFSet.mem_tc.mp hztc) hzx
  rw [hwx] at hw
  exact absurd hzrank (not_lt.mpr (le_of_lt (ZFSet.rank_lt_of_mem hw)))

/-- **Minimal**: the root-free closure sits inside every transitive set containing `x` as a subset. -/
public theorem transClos_minimal {x y : ZFSet.{u}} (h : ZFSet.HF x) (hxy : x ⊆ y) (hy : y.IsTransitive) :
    transClos x h ⊆ y := by
  intro v hv
  obtain ⟨hvtc, hvx⟩ := (mem_transClos h).mp hv
  have hvx' : ZFSet.rank v < ZFSet.rank x :=
    rank_lt_of_reach_of_ne h (ZFSet.mem_tc.mp hvtc) hvx
  have hsub : ∀ w ∈ ZFSet.tc x h, w = x ∨ w ∈ y := tc_subset_of_transitive h hxy hy
  rcases hsub v hvtc with rfl | hvy
  · exact absurd hvx' (lt_irrefl _)
  · exact hvy

/-- Hereditarily finite sets are closed under subsets. -/
public theorem HF_of_subset {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hyx : y ⊆ x) : ZFSet.HF y := by
  rw [hf_iff_rank_lt_omega] at hx ⊢
  exact lt_of_le_of_lt (ZFSet.rank_mono hyx) hx

/-- The root-free closure of an hereditarily finite set is hereditarily finite. -/
public theorem hf_transClos {x : ZFSet.{u}} (h : ZFSet.HF x) : ZFSet.HF (transClos x h) :=
  ZFSet.HF.ofFinset fun y hy => HF.of_reach h (ZFSet.mem_tc.mp (Finset.mem_of_mem_erase hy))

/-- **The adjunction.**  For transitive `y`, lying above the closure is the same as lying above the set.  This is
the Galois connection `transClos ⊣ (transitive sets)`, and its two directions are extensivity and minimality. -/
public theorem transClos_subset_iff {x y : ZFSet.{u}} (h : ZFSet.HF x) (hy : y.IsTransitive) :
    transClos x h ⊆ y ↔ x ⊆ y :=
  ⟨fun hsub z hz => hsub (subset_transClos h hz),
   fun hsub => transClos_minimal h hsub hy⟩

/-- **Idempotent**: closing twice is closing once.  With extensivity and monotonicity this makes `transClos` a
projection onto the transitive sets. -/
public theorem transClos_idem {x : ZFSet.{u}} (h : ZFSet.HF x) :
    transClos (transClos x h) (hf_transClos h) = transClos x h := by
  refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · exact transClos_minimal (hf_transClos h) (fun _ hw => hw) (transClos_transitive h) hz
  · exact subset_transClos (hf_transClos h) hz

/-- The closed sets of the closure operator are the transitive ones: a transitive set is its own closure. -/
public theorem transClos_self_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive) :
    transClos x h ⊆ x :=
  transClos_minimal h (fun _ hz => hz) hx

/-- **The closed sets are the transitive sets.** -/
public theorem transClos_fixed_iff_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) :
    transClos x h = x ↔ x.IsTransitive := by
  constructor
  · intro hfix y hy z hz
    have hzy : z ∈ ZFSet.tc x h := ZFSet.tc_closed h (ZFSet.mem_tc_of_mem h hy) hz
    have hzx : z ≠ x := by
      intro heq
      have h1 : ZFSet.rank x < ZFSet.rank y := heq ▸ ZFSet.rank_lt_of_mem hz
      exact absurd h1 (not_lt.mpr (le_of_lt (ZFSet.rank_lt_of_mem hy)))
    exact hfix ▸ (mem_transClos h).mpr ⟨hzy, hzx⟩
  · intro hT
    refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => subset_transClos h hz⟩
    exact transClos_minimal h (fun _ hw => hw) hT hz

/-- **Transfer from the transitive sets.**  A property of sets that is inherited by subsets, and that holds of
every transitive hereditarily finite set, holds of every hereditarily finite set. -/
public theorem transfer_of_transitive {P : ZFSet.{u} → Prop}
    (hmono : ∀ ⦃s t : ZFSet.{u}⦄, s ⊆ t → P t → P s)
    (hall : ∀ t : ZFSet.{u}, ZFSet.HF t → t.IsTransitive → P t)
    {x : ZFSet.{u}} (hx : ZFSet.HF x) : P x :=
  hmono (subset_transClos hx) (hall (transClos x hx) (hf_transClos hx) (transClos_transitive hx))

/-- Every hereditarily finite set is contained in a transitive hereditarily finite set — the instance of the
transfer principle for the property "is contained in the witness". -/
public theorem exists_transitive_superset {x : ZFSet.{u}} (hx : ZFSet.HF x) :
    ∃ t : ZFSet.{u}, ZFSet.HF t ∧ t.IsTransitive ∧ x ⊆ t :=
  ⟨transClos x hx, hf_transClos hx, transClos_transitive hx, subset_transClos hx⟩

/-- **The reflector costs no rank.**  Every member of `transClos x` differs from `x` and is reachable from it, so
its rank is strictly below `rank x`. -/
public theorem rank_transClos_le {x : ZFSet.{u}} (h : ZFSet.HF x) :
    ZFSet.rank (transClos x h) ≤ ZFSet.rank x := by
  rw [ZFSet.rank_le_iff]
  intro y hy
  obtain ⟨hytc, hyx⟩ := (mem_transClos h).mp hy
  exact rank_lt_of_reach_of_ne h (ZFSet.mem_tc.mp hytc) hyx

/-- **The reflector preserves rank exactly.**  Each member of `x` is itself a member of the closure — a set is not
one of its own members — so the closure's rank is at least `rank x` as well. -/
public theorem rank_transClos_eq {x : ZFSet.{u}} (h : ZFSet.HF x) :
    ZFSet.rank (transClos x h) = ZFSet.rank x := by
  refine le_antisymm (rank_transClos_le h) ?_
  exact ZFSet.rank_le_iff.mpr fun y hy =>
    ZFSet.rank_lt_of_mem ((mem_transClos h).mpr ⟨ZFSet.mem_tc_of_mem h hy, fun heq => by
      have hxx : x ∈ x := heq ▸ hy
      exact ZFSet.mem_wf.asymm.asymm x x hxx hxx⟩)

/-- For a transitive set, the reachable vertices are exactly the set itself and its members. -/
public theorem mem_tc_iff_eq_or_mem_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive)
    {z : ZFSet.{u}} : z ∈ ZFSet.tc x h ↔ z = x ∨ z ∈ ZFSet.elems x h := by
  constructor
  · intro hz
    rcases tc_subset_of_transitive h (fun _ hw => hw) hx z hz with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr ((ZFSet.mem_elems (h := h)).mpr hmem)
  · rintro (rfl | hmem)
    · exact ZFSet.self_mem_tc h
    · exact ZFSet.mem_tc_of_mem h ((ZFSet.mem_elems (h := h)).mp hmem)

/-- The vertices other than the set itself, for a transitive set, are exactly its members. -/
public theorem erase_tc_eq_elems_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive) :
    (ZFSet.tc x h).erase x = ZFSet.elems x h := by
  ext z
  rw [Finset.mem_erase, mem_tc_iff_eq_or_mem_of_transitive h hx]
  constructor
  · rintro ⟨hne, heq | hmem⟩
    · exact absurd heq hne
    · exact hmem
  · intro hmem
    refine ⟨fun heq => ?_, Or.inr hmem⟩
    subst heq
    have hzz : z ∈ z := (ZFSet.mem_elems (h := h)).mp hmem
    exact ZFSet.mem_wf.asymm.asymm z z hzz hzz

/-- **Width of a transitive set**: `|tc x| = |x| + 1`. -/
public theorem card_tc_eq_succ_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive) :
    (ZFSet.tc x h).card = (ZFSet.elems x h).card + 1 := by
  rw [← erase_tc_eq_elems_of_transitive h hx]
  exact (Finset.card_erase_add_one (ZFSet.self_mem_tc h)).symm

/-- **The width formula characterises transitivity.** -/
public theorem card_tc_eq_succ_iff_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (ZFSet.tc x h).card = (ZFSet.elems x h).card + 1 ↔ x.IsTransitive := by
  refine ⟨fun hcard => ?_, fun hx => card_tc_eq_succ_of_transitive h hx⟩
  by_contra hnt
  simp only [ZFSet.IsTransitive, ZFSet.subset_def, not_forall] at hnt
  obtain ⟨y, hy, hny⟩ := hnt
  obtain ⟨z, hzy, hzx⟩ := hny
  -- `z` is reachable from `x`, is not `x`, and is not a member of `x`: a third kind of vertex
  have hztc : z ∈ ZFSet.tc x h :=
    ZFSet.mem_tc.mpr (ZFSet.Reach.step (ZFSet.mem_tc.mp (ZFSet.mem_tc_of_mem h hy)) hzy)
  have hze : z ∉ ZFSet.elems x h := fun hmem => hzx ((ZFSet.mem_elems (h := h)).mp hmem)
  have hzerase : z ∈ (ZFSet.tc x h).erase x := by
    rw [Finset.mem_erase]
    exact ⟨fun heq => by
      have h1 : ZFSet.rank z < ZFSet.rank y := ZFSet.rank_lt_of_mem hzy
      have h2 : ZFSet.rank y < ZFSet.rank x := ZFSet.rank_lt_of_mem hy
      rw [← heq] at h2
      exact absurd h1 (not_lt.mpr (le_of_lt h2)), hztc⟩
  have hsub : ZFSet.elems x h ⊆ (ZFSet.tc x h).erase x := by
    intro w hw
    rw [Finset.mem_erase]
    exact ⟨fun heq => by
      subst heq
      have hww : w ∈ w := (ZFSet.mem_elems (h := h)).mp hw
      exact ZFSet.mem_wf.asymm.asymm w w hww hww, ZFSet.mem_tc_of_mem h ((ZFSet.mem_elems (h := h)).mp hw)⟩
  have hlt : (ZFSet.elems x h).card < ((ZFSet.tc x h).erase x).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hze (heq ▸ hzerase)⟩)
  have h1 : (ZFSet.tc x h).card = ((ZFSet.tc x h).erase x).card + 1 :=
    (Finset.card_erase_add_one (ZFSet.self_mem_tc h)).symm
  omega

/-- **Transitivity bounds rank by cardinality.**  For a transitive hereditarily finite set,
`rank x ≤ |x|` — the opposite direction to `|x| ≤ T(rank x)`, which holds for arbitrary sets. -/
public theorem rank_le_card_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive) :
    ZFSet.rank x ≤ ((ZFSet.elems x h).card : Ordinal.{u}) := by
  obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega h)
  have h1 : r + 1 ≤ (ZFSet.tc x h).card := rank_succ_le_card_tc h hr
  rw [card_tc_eq_succ_of_transitive h hx] at h1
  rw [hr]
  exact_mod_cast (Nat.succ_le_succ_iff.mp h1)

/-- **The sandwich.**  For a transitive set of rank `r`, `rank x ≤ |x| ≤ T r`: rank and cardinality bound each
other, which is false for general sets (where only the upper bound holds). -/
public theorem rank_le_card_le_tower_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive)
    {r : ℕ} (hr : ZFSet.rank x = (r : Ordinal.{u})) :
    ZFSet.rank x ≤ ((ZFSet.elems x h).card : Ordinal.{u}) ∧ (ZFSet.elems x h).card ≤ EncTower r :=
  ⟨rank_le_card_of_transitive h hx,
   card_le_tower_of_rank_le h (le_of_eq hr)⟩

/-- **Rank read backwards**: a set whose rank exceeds `k` has a member of rank at least `k`. -/
public theorem exists_mem_rank_ge {x : ZFSet.{u}} {k : ℕ}
    (hk : (k : Ordinal.{u}) < ZFSet.rank x) : ∃ y ∈ x, (k : Ordinal.{u}) ≤ ZFSet.rank y := by
  by_contra hcon
  push Not at hcon
  exact absurd (ZFSet.rank_le_iff.mpr hcon) (not_le.mpr hk)

/-- **The descent.**  Inside a transitive set, every rank below the rank of a member is realised by a member. -/
public theorem exists_mem_rank_eq_aux {x : ZFSet.{u}} (hx : x.IsTransitive) :
    ∀ {z : ZFSet.{u}}, z ∈ x → ∀ {s k : ℕ}, ZFSet.rank z = (s : Ordinal.{u}) → k ≤ s →
      ∃ y ∈ x, ZFSet.rank y = (k : Ordinal.{u}) := by
  intro z hz s
  induction s using Nat.strong_induction_on generalizing z with
  | _ s ih =>
    intro k hs hk
    rcases Nat.lt_or_ge k s with hlt | hge
    · have hzrank : (k : Ordinal.{u}) < ZFSet.rank z := by rw [hs]; exact_mod_cast hlt
      obtain ⟨w, hwz, hwk⟩ := exists_mem_rank_ge hzrank
      have hwx : w ∈ x := hx z hz hwz
      have hwr : ZFSet.rank w < ZFSet.rank z := ZFSet.rank_lt_of_mem hwz
      have hwomega : ZFSet.rank w < Ordinal.omega0.{u} := by
        rw [hs] at hwr
        exact lt_trans hwr (Ordinal.natCast_lt_omega0 s)
      obtain ⟨s', hs'⟩ := Ordinal.lt_omega0.mp hwomega
      have hks' : k ≤ s' := by
        rw [hs'] at hwk
        exact_mod_cast hwk
      have hs'lt : s' < s := by
        rw [hs', hs] at hwr
        exact_mod_cast hwr
      exact ih s' hs'lt hwx hs' hks'
    · have hks : k = s := le_antisymm hk hge
      subst hks
      exact ⟨z, hz, hs⟩

/-- **Initial segments of rank.**  In a transitive set of finite rank `r`, every `k < r` occurs as the rank of a
member. -/
public theorem exists_mem_rank_eq_of_transitive {x : ZFSet.{u}} (hx : x.IsTransitive) {k r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) (hk : k < r) :
    ∃ y ∈ x, ZFSet.rank y = (k : Ordinal.{u}) := by
  have hk' : (k : Ordinal.{u}) < ZFSet.rank x := by rw [hr]; exact_mod_cast hk
  obtain ⟨z, hzx, hzk⟩ := exists_mem_rank_ge hk'
  have hzomega : ZFSet.rank z < Ordinal.omega0.{u} := by
    have h1 : ZFSet.rank z < ZFSet.rank x := ZFSet.rank_lt_of_mem hzx
    rw [hr] at h1
    exact lt_trans h1 (Ordinal.natCast_lt_omega0 r)
  obtain ⟨s, hs⟩ := Ordinal.lt_omega0.mp hzomega
  have hks : k ≤ s := by
    rw [hs] at hzk
    exact_mod_cast hzk
  exact exists_mem_rank_eq_aux hx hzx hs hks

/-- **Every rank below the cardinality occurs among the members of an extremal transitive set.**  For transitive
`x` with `rank x = |x|`, each `k < |x|` is the rank of a member — the initial-segment property read at the
extremal value.  Uniqueness (each rank occurring exactly once) then follows from surjectivity between two finite
sets of equal size, which is the count argument recorded in `VON-C-000057` and not formalized here. -/
public theorem exists_mem_rank_eq_of_extremal {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive)
    (hr : ZFSet.rank x = ((ZFSet.elems x h).card : Ordinal.{u})) {k : ℕ}
    (hk : k < (ZFSet.elems x h).card) : ∃ y ∈ x, ZFSet.rank y = (k : Ordinal.{u}) :=
  exists_mem_rank_eq_of_transitive hx hr hk

/-- **Uniqueness**: in an extremal transitive set, equal ranks force equal members. -/
public theorem rank_injOn_of_extremal {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive)
    (hr : ZFSet.rank x = ((ZFSet.elems x h).card : Ordinal.{u})) :
    ∀ y ∈ ZFSet.elems x h, ∀ y' ∈ ZFSet.elems x h, ZFSet.rank y = ZFSet.rank y' → y = y' := by
  classical
  set r := (ZFSet.elems x h).card with hrcard
  have hlt : ∀ y ∈ ZFSet.elems x h, ZFSet.rank y < Ordinal.omega0.{u} := by
    intro y hy
    have h1 : ZFSet.rank y < ZFSet.rank x :=
      ZFSet.rank_lt_of_mem ((ZFSet.mem_elems (h := h)).mp hy)
    rw [hr] at h1
    exact lt_trans h1 (Ordinal.natCast_lt_omega0 r)
  set rn : ZFSet.{u} → ℕ := fun y =>
    if hh : y ∈ ZFSet.elems x h then Classical.choose (Ordinal.lt_omega0.mp (hlt y hh)) else 0 with hrn
  have hspec : ∀ y (hh : y ∈ ZFSet.elems x h), ZFSet.rank y = ((rn y : ℕ) : Ordinal.{u}) := by
    intro y hh
    simp only [hrn]
    rw [dif_pos hh]
    exact Classical.choose_spec (Ordinal.lt_omega0.mp (hlt y hh))
  have hsub : Finset.range r ⊆ (ZFSet.elems x h).image rn := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨y, hyx, hyr⟩ := exists_mem_rank_eq_of_extremal h hx hr hk
    have hys : y ∈ ZFSet.elems x h := (ZFSet.mem_elems (h := h)).mpr hyx
    refine Finset.mem_image.mpr ⟨y, hys, ?_⟩
    have h1 := hspec y hys
    rw [hyr] at h1
    exact Nat.cast_injective h1.symm
  have hcard : ((ZFSet.elems x h).image rn).card = (ZFSet.elems x h).card := by
    refine le_antisymm ?_ ?_
    · exact Finset.card_image_le
    · rw [← hrcard]
      simpa using Finset.card_le_card hsub
  have hinj : (ZFSet.elems x h : Set ZFSet.{u}).InjOn rn :=
    Finset.card_image_iff.mp hcard
  intro y hy y' hy' hrank
  refine hinj hy hy' ?_
  have h1 : ((rn y : ℕ) : Ordinal.{u}) = ((rn y' : ℕ) : Ordinal.{u}) := by
    rw [← hspec y hy, ← hspec y' hy']
    exact hrank
  exact Nat.cast_injective h1

/-- **Every reachable vertex other than the root is reachable from the superset.**  Restatement of
`ZFSet.Reach.mono_of_ne` in `tc` form. -/
public theorem tc_subset_insert_of_subset {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (h : S ⊆ T) :
    ZFSet.tc S hS ⊆ insert S (ZFSet.tc T hT) := by
  intro v hv
  rw [ZFSet.mem_tc] at hv
  by_cases hvs : v = S
  · rw [hvs]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      (ZFSet.mem_tc.mpr (ZFSet.Reach.mono_of_ne h hv hvs))

/-- **Width grows by at most one along inclusion.** -/
public theorem card_tc_le_succ_of_subset {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (h : S ⊆ T) :
    (ZFSet.tc S hS).card ≤ (ZFSet.tc T hT).card + 1 := by
  have hsub := tc_subset_insert_of_subset hS hT h
  have := Finset.card_le_card hsub
  have hcard : (insert S (ZFSet.tc T hT)).card ≤ (ZFSet.tc T hT).card + 1 :=
    Finset.card_insert_le _ _
  omega

/-- **Rank is monotone along inclusion.** -/
public theorem rank_le_of_subset {S T : ZFSet.{u}} (h : S ⊆ T) : ZFSet.rank S ≤ ZFSet.rank T := by
  rw [ZFSet.rank_le_iff]
  intro m hm
  exact ZFSet.rank_lt_of_mem (h hm)

/-- **Rank strictly decreases along a proper `Reach`.** -/
public theorem rank_lt_of_reach {S T : ZFSet.{u}} (h : ZFSet.Reach S T) (hne : T ≠ S) :
    ZFSet.rank T < ZFSet.rank S := by
  induction h with
  | refl => exact absurd rfl hne
  | @step w hw z hz ih =>
    by_cases hwS : w = S
    · rw [hwS] at hz
      exact ZFSet.rank_lt_of_mem hz
    · exact lt_trans (ZFSet.rank_lt_of_mem hz) (ih hwS)

/-- **A set reaches only itself among its supersets.**  If `S ⊆ T` and `T` is reachable from `S`, then `S = T`. -/
public theorem eq_of_subset_of_reach {S T : ZFSet.{u}} (hsub : S ⊆ T) (h : ZFSet.Reach S T) : S = T := by
  by_contra hne
  have h1 : ZFSet.rank T < ZFSet.rank S := rank_lt_of_reach h (Ne.symm hne)
  have h2 : ZFSet.rank S ≤ ZFSet.rank T := rank_le_of_subset hsub
  exact absurd h2 (not_le.mpr h1)

/-- **The sharp inclusion bound: width is monotone along inclusion.** -/
public theorem card_tc_le_of_subset {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (h : S ⊆ T) :
    (ZFSet.tc S hS).card ≤ (ZFSet.tc T hT).card := by
  by_cases hmem : S ∈ ZFSet.tc T hT
  · refine Finset.card_le_card ?_
    intro v hv
    rcases Finset.mem_insert.mp (tc_subset_insert_of_subset hS hT h hv) with rfl | h'
    · exact hmem
    · exact h'
  · -- `T` is in `insert S (tc T)` but not in `tc S`, so the inclusion is strict
    have hTmem : T ∈ ZFSet.tc T hT := ZFSet.self_mem_tc hT
    have hTnot : T ∉ ZFSet.tc S hS := by
      intro hTS
      have hreach : ZFSet.Reach S T := ZFSet.mem_tc.mp hTS
      by_cases hST : S = T
      · exact hmem (hST ▸ hTmem)
      · have : ZFSet.rank T < ZFSet.rank S := rank_lt_of_reach hreach (Ne.symm hST)
        have h2 : ZFSet.rank S ≤ ZFSet.rank T := rank_le_of_subset h
        exact absurd h2 (not_le.mpr this)
    have hssub : ZFSet.tc S hS ⊂ insert S (ZFSet.tc T hT) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨tc_subset_insert_of_subset hS hT h, ?_⟩
      intro heq
      exact hTnot (heq ▸ Finset.mem_insert_of_mem hTmem)
    have hlt : (ZFSet.tc S hS).card < (insert S (ZFSet.tc T hT)).card := Finset.card_lt_card hssub
    have hle : (insert S (ZFSet.tc T hT)).card ≤ (ZFSet.tc T hT).card + 1 := Finset.card_insert_le _ _
    omega

/-- `T` is not reachable from `S` when `S` is a strict subset of `T`: otherwise `rank` would both rise and fall. -/
public theorem not_mem_tc_erase_self {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hsub : S ⊆ T) :
    T ∉ (ZFSet.tc S hS).erase S := by
  intro hmem
  obtain ⟨hne, hmemtc⟩ := Finset.mem_erase.mp hmem
  have hreach : ZFSet.Reach S T := ZFSet.mem_tc.mp hmemtc
  have h1 : ZFSet.rank T < ZFSet.rank S := rank_lt_of_reach hreach hne
  have h2 : ZFSet.rank S ≤ ZFSet.rank T := rank_le_of_subset hsub
  exact absurd h2 (not_le.mpr h1)

/-- **The exact criterion for width preservation under inclusion.** -/
public theorem card_eq_iff_tc_eq_insert_erase {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (hsub : S ⊆ T) :
    (ZFSet.tc S hS).card = (ZFSet.tc T hT).card ↔
      ZFSet.tc T hT = insert T ((ZFSet.tc S hS).erase S) := by
  have hsub' : (ZFSet.tc S hS).erase S ⊆ ZFSet.tc T hT := by
    intro v hv
    obtain ⟨hvne, hvmem⟩ := Finset.mem_erase.mp hv
    rcases Finset.mem_insert.mp (tc_subset_insert_of_subset hS hT hsub hvmem) with rfl | h'
    · exact absurd rfl hvne
    · exact h'
  have hTnot := not_mem_tc_erase_self hS hT hsub
  have hcard : (insert T ((ZFSet.tc S hS).erase S)).card = (ZFSet.tc S hS).card := by
    have hpos : 0 < (ZFSet.tc S hS).card := Finset.card_pos.mpr ⟨S, ZFSet.self_mem_tc hS⟩
    rw [Finset.card_insert_of_notMem hTnot,
      Finset.card_erase_of_mem (ZFSet.self_mem_tc hS)]
    omega
  constructor
  · intro heq
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset (ZFSet.self_mem_tc hT) hsub') ?_).symm
    omega
  · intro heq
    rw [heq, hcard]

/-- **A closure has a unique element of maximal rank: its root.** -/
public theorem rank_lt_of_mem_tc_of_ne {S v : ZFSet.{u}} (hS : ZFSet.HF S) (hv : v ∈ ZFSet.tc S hS)
    (hne : v ≠ S) : ZFSet.rank v < ZFSet.rank S :=
  rank_lt_of_reach (ZFSet.mem_tc.mp hv) hne

/-- **Equal width forces equal rank.**  Width is a strictly finer invariant than rank under inclusion. -/
public theorem rank_eq_of_card_tc_eq {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (hsub : S ⊆ T) (hcard : (ZFSet.tc S hS).card = (ZFSet.tc T hT).card) :
    ZFSet.rank S = ZFSet.rank T := by
  have hcrit := (card_eq_iff_tc_eq_insert_erase hS hT hsub).mp hcard
  refine le_antisymm (rank_le_of_subset hsub) ?_
  rw [ZFSet.rank_le_iff]
  intro t ht
  have htT : t ∈ ZFSet.tc T hT := ZFSet.mem_tc_of_mem hT ht
  rw [hcrit] at htT
  rcases Finset.mem_insert.mp htT with hEq | ht'
  · subst hEq
    exact absurd ht (ZFSet.mem_irrefl t)
  · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht'
    exact rank_lt_of_mem_tc_of_ne hS hmem hne

/-- **Rank zero is exactly emptiness.** -/
public theorem rank_eq_zero_iff (x : ZFSet.{u}) : ZFSet.rank x = 0 ↔ x = ∅ := by
  constructor
  · intro h
    have hle : ZFSet.rank x ≤ 0 := le_of_eq h
    rw [ZFSet.rank_le_iff] at hle
    ext y
    constructor
    · intro hy
      exact absurd (hle hy) (not_lt.mpr zero_le)
    · intro hy
      exact absurd hy (ZFSet.notMem_empty y)
  · intro h
    rw [h]
    refine le_antisymm ?_ zero_le
    rw [ZFSet.rank_le_iff]
    intro y hy
    exact absurd hy (ZFSet.notMem_empty y)

/-- **Rank one is exactly `{∅}`.** -/
public theorem rank_eq_one_iff (x : ZFSet.{u}) (hx : ZFSet.HF x) :
    ZFSet.rank x = 1 ↔ x = {∅} := by
  have hzero : ZFSet.rank (∅ : ZFSet.{u}) = 0 := (rank_eq_zero_iff ∅).mpr rfl
  constructor
  · intro h
    have hle : ZFSet.rank x ≤ 1 := le_of_eq h
    rw [ZFSet.rank_le_iff] at hle
    have hmem : ∀ y ∈ x, y = ∅ := fun y hy => (rank_eq_zero_iff y).mp (by simpa using hle hy)
    have hz : x ≠ ∅ := by
      intro he
      rw [he, hzero] at h
      exact zero_ne_one h
    have hex : ∃ z, z ∈ x := by
      by_contra hc
      apply hz
      ext y
      exact ⟨fun hy => absurd ⟨y, hy⟩ hc, fun hy => absurd hy (ZFSet.notMem_empty y)⟩
    obtain ⟨z, hzx⟩ := hex
    rw [hmem z hzx] at hzx
    ext y
    rw [ZFSet.mem_singleton]
    exact ⟨fun hy => hmem y hy, fun hy => hy ▸ hzx⟩
  · intro h
    rw [h, ZFSet.rank_singleton, hzero]
    simp

/-- **The only element of `tc S` with maximal rank is `S` itself.** -/
public theorem eq_root_of_mem_tc_of_rank_eq {S v : ZFSet.{u}} (hS : ZFSet.HF S)
    (hv : v ∈ ZFSet.tc S hS) (hrank : ZFSet.rank v = ZFSet.rank S) : v = S := by
  by_contra hne
  have hlt : ZFSet.rank v < ZFSet.rank S := rank_lt_of_mem_tc_of_ne hS hv hne
  rw [hrank] at hlt
  exact absurd hlt (not_lt.mpr le_rfl)

/-- **Rank at most one means empty or `{∅}`.** -/
public theorem rank_le_one_iff (x : ZFSet.{u}) (hx : ZFSet.HF x) :
    ZFSet.rank x ≤ 1 ↔ x = ∅ ∨ x = {∅} := by
  have h0 : ZFSet.rank (∅ : ZFSet.{u}) = 0 := (rank_eq_zero_iff ∅).mpr rfl
  constructor
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl ((rank_eq_zero_iff x).mp (by simpa using hlt))
    · exact Or.inr ((rank_eq_one_iff x hx).mp heq)
  · rintro (he | he)
    · rw [he, h0]; exact zero_le
    · rw [he] at hx ⊢
      rw [(rank_eq_one_iff {∅} hx).mpr rfl]

/-- **A set of rank two is `{{∅}}` or `{∅, {∅}}`.** -/
public theorem rank_two_cases {v : ZFSet.{u}} (hv : ZFSet.HF v) (h : ZFSet.rank v = 2) :
    v = {{∅}} ∨ v = ({∅, {∅}} : ZFSet.{u}) := by
  -- every member has rank at most one
  have hle : ZFSet.rank v ≤ (2 : Ordinal.{u}) := le_of_eq h
  rw [ZFSet.rank_le_iff] at hle
  have hmem : ∀ y ∈ v, y = ∅ ∨ y = {∅} := by
    intro y hy
    have h1 : ZFSet.rank y ≤ (1 : Ordinal.{u}) := by
      have := hle hy
      simpa using this
    exact (rank_le_one_iff y (hv.mem hy)).mp h1
  -- and `{∅}` is one of them
  have hone : ({∅} : ZFSet.{u}) ∈ v := by
    have hc : ZFSet.MemChain v 2 := (ZFSet.memChain_iff v 2).mpr (le_of_eq h.symm)
    obtain ⟨y, hyv, hy1⟩ : ∃ y ∈ v, ZFSet.MemChain y 1 := by
      have := hc
      rw [show (2 : ℕ) = 1 + 1 from rfl, ZFSet.memChain_succ] at this
      exact this
    rcases hmem y hyv with he | he
    · subst he
      exact absurd hy1 (by simp [ZFSet.memChain_succ])
    · rw [← he]; exact hyv
  -- so `v` is `{{∅}}` or `{∅, {∅}}`, according to whether `∅ ∈ v`
  by_cases hz : (∅ : ZFSet.{u}) ∈ v
  · right
    ext y
    constructor
    · intro hy
      rcases hmem y hy with he | he
      · subst he; exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
      · subst he; exact ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
    · intro hy
      rcases ZFSet.mem_insert_iff.mp hy with he | he
      · subst he; exact hz
      · rw [ZFSet.mem_singleton] at he
        subst he; exact hone
  · left
    ext y
    constructor
    · intro hy
      rcases hmem y hy with he | he
      · exact absurd (he ▸ hy) hz
      · rw [he]; exact ZFSet.mem_singleton.mpr rfl
    · intro hy
      rw [ZFSet.mem_singleton] at hy
      subst hy; exact hone

/-- **Every member of a rank-3 set has rank at most 2, hence is one of four sets.** -/
public theorem rank_three_members {v : ZFSet.{u}} (hv : ZFSet.HF v) (h : ZFSet.rank v = 3) :
    ∀ y ∈ v, y = ∅ ∨ y = {∅} ∨ y = {{∅}} ∨ y = ({∅, {∅}} : ZFSet.{u}) := by
  have hle : ZFSet.rank v ≤ (3 : Ordinal.{u}) := le_of_eq h
  rw [ZFSet.rank_le_iff] at hle
  intro y hy
  have h3 : ZFSet.rank y < 3 := hle hy
  have h2 : ZFSet.rank y ≤ 2 := by
    have hs : Order.succ (2 : Ordinal.{u}) = 3 := by simp; norm_num
    exact Order.lt_succ_iff.mp (by rw [hs]; exact h3)
  have hyHF : ZFSet.HF y := hv.mem hy
  rcases lt_or_eq_of_le h2 with hlt | heq
  · -- rank y ≤ 1
    have h1 : ZFSet.rank y ≤ 1 := by
      have hs : Order.succ (1 : Ordinal.{u}) = 2 := by simp; norm_num
      exact Order.lt_succ_iff.mp (by rw [hs]; exact hlt)
    rcases (rank_le_one_iff y hyHF).mp h1 with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · -- rank y = 2
    rcases rank_two_cases hyHF heq with he | he
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))

/-- **A set of rank `n+1` has a member of rank `n`.** -/
public theorem exists_member_rank {v : ZFSet.{u}} (hv : ZFSet.HF v) {n : ℕ}
    (h : ZFSet.rank v = ((n + 1 : ℕ) : Ordinal.{u})) :
    ∃ y ∈ v, ZFSet.rank y = (n : Ordinal.{u}) := by
  -- existence: the chain of length `n+1` starts at a member whose chain has length `n`
  have hc : ZFSet.MemChain v (n + 1) := (ZFSet.memChain_iff v (n + 1)).mpr (le_of_eq h.symm)
  rw [ZFSet.memChain_succ] at hc
  obtain ⟨y, hyv, hyc⟩ := hc
  -- `rank y ≥ n` from the chain, `rank y ≤ n` from being a member
  have hge : (n : Ordinal.{u}) ≤ ZFSet.rank y := (ZFSet.memChain_iff y n).mp hyc
  have hlt : ZFSet.rank y < ZFSet.rank v := ZFSet.rank_lt_of_mem hyv
  rw [h] at hlt
  have hs : Order.succ (n : Ordinal.{u}) = ((n + 1 : ℕ) : Ordinal.{u}) := by
    rw [Order.succ_eq_add_one]; norm_num
  have hle : ZFSet.rank y ≤ (n : Ordinal.{u}) := Order.lt_succ_iff.mp (by rw [hs]; exact hlt)
  exact ⟨y, hyv, le_antisymm hle hge⟩

end Von
