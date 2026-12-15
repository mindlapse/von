module

public import Von.SetTheory.Ackermann
public import Mathlib.SetTheory.ZFC.Ordinal
public import Von.SetTheory.VNumCharacterisation

set_option autoImplicit false

/-!
# The encoding reflects inclusion exactly on chain closures

**Attribution.** The *mathematics* of this module is already in the library: `Von.reflects_iff_chain`
(`Von/SetTheory/RankTower.lean`) states the same equivalence over a set of codes, and `VON-P-002` §4 records it as the
answer to "when does numerical comparison coincide with inclusion". **No novelty is claimed.** What is added here is the
*closure-indexed* form, in which the hypothesis is about vertices `u, v ∈ tc x` and their codes rather than about an
abstract code set — the form the `E`-programme's statements need.

`Von.enc_mono` gives `S ⊆ T → enc S ≤ enc T`, and `Von.enc_mono_not_reflect` shows the converse fails in general. This module
answers *when* it holds on a closure:

    Von.enc_reflects_iff_chain :
      (∀ u v ∈ tc x, encTC u ≤ encTC v → u ⊆ v)  ↔  (∀ u v ∈ tc x, u ⊆ v ∨ v ⊆ u)

Only totality of `≤` on `ℕ`, monotonicity of `enc` and its injectivity are used: a map into a *totally* ordered set can
reflect order only if the source order is total too, and on a chain injectivity upgrades `≤` in the wrong direction to
equality.
-/

open ZFSet Classical
open scoped BigOperators
universe u

namespace Von

/-- The Ackermann code of a closure element, totalised over the closure. -/
public noncomputable def encTC (x : ZFSet.{u}) (h : ZFSet.HF x) (u : ZFSet.{u}) : ℕ := by
  classical
  exact if hu : u ∈ ZFSet.tc x h then enc u (ZFSet.HF.of_mem_tc h hu) else 0

/-- `encTC` on a vertex is the encoding of that vertex. -/
public theorem encTC_eq {x : ZFSet.{u}} (h : ZFSet.HF x) {u : ZFSet.{u}}
    (hu : u ∈ ZFSet.tc x h) : encTC x h u = enc u (ZFSet.HF.of_mem_tc h hu) := by
  classical
  unfold encTC
  exact dite_eq_left hu

/-- **The encoding reflects inclusion on a closure exactly when the closure is a chain under `⊆`.** -/
public theorem enc_reflects_iff_chain {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, encTC x h u ≤ encTC x h v → u ⊆ v)
      ↔ (∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u) := by
  classical
  constructor
  · -- `ℕ` is totally ordered, so reflection forces the source order to be total
    intro href u hu v hv
    rcases le_total (encTC x h u) (encTC x h v) with hle | hle
    · exact Or.inl (href u hu v hv hle)
    · exact Or.inr (href v hv u hu hle)
  · -- on a chain, `enc` is injective, so `≤` cannot be strict in the wrong direction
    intro hchain u hu v hv hle
    rcases hchain u hu v hv with hsub | hsub
    · exact hsub
    · have hmono : enc v (ZFSet.HF.of_mem_tc h hv) ≤ enc u (ZFSet.HF.of_mem_tc h hu) :=
        enc_mono (ZFSet.HF.of_mem_tc h hv) (ZFSet.HF.of_mem_tc h hu) hsub
      rw [encTC_eq h hu, encTC_eq h hv] at hle
      have heq : enc u (ZFSet.HF.of_mem_tc h hu) = enc v (ZFSet.HF.of_mem_tc h hv) :=
        le_antisymm hle hmono
      rw [enc_injective (ZFSet.HF.of_mem_tc h hu) (ZFSet.HF.of_mem_tc h hv) heq]


/-- **A subset-chain closure consists of transitive sets.** -/
public theorem subset_of_mem_of_chain {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hchain : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u)
    {v : ZFSet.{u}} (hv : v ∈ ZFSet.tc x h) {y : ZFSet.{u}} (hy : y ∈ v) : y ⊆ v := by
  have hyc : y ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hy
  rcases hchain y hyc v hv with hyv | hvy
  · exact hyv
  · exfalso
    have hself : y ∈ y := hvy hy
    exact absurd (ZFSet.rank_lt_of_mem hself) (lt_irrefl _)

/-- The same statement in transitivity form. -/
public theorem transitive_of_chain {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hchain : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u)
    {v : ZFSet.{u}} (hv : v ∈ ZFSet.tc x h) : ∀ y ∈ v, ∀ z ∈ y, z ∈ v := by
  intro y hy z hz
  exact subset_of_mem_of_chain h hchain hv hy hz


/-- **A subset-chain of ordinals is comparable under membership.** -/
public theorem comparable_of_chain_ordinals {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hchain : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u)
    (hord : ∀ v ∈ ZFSet.tc x h, v.IsOrdinal) :
    ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ≠ v → u ∈ v ∨ v ∈ u := by
  intro u hu v hv hne
  rcases hchain u hu v hv with hsub | hsub
  · rcases (ZFSet.IsOrdinal.subset_iff_eq_or_mem (hord u hu) (hord v hv)).mp hsub with heq | hmem
    · exact absurd heq hne
    · exact Or.inl hmem
  · rcases (ZFSet.IsOrdinal.subset_iff_eq_or_mem (hord v hv) (hord u hu)).mp hsub with heq | hmem
    · exact absurd heq.symm hne
    · exact Or.inr hmem


/-- **An initial segment.** If `toZFSet a` is a member of a transitive set `v`, then so is `toZFSet b` for every `b < a`. -/
public theorem mem_toZFSet_of_mem_of_lt {v : ZFSet.{u}} {a : Ordinal.{u}}
    (ha : a.toZFSet ∈ v) (htrans : ∀ y ∈ v, y ⊆ v) {b : Ordinal.{u}} (hb : b < a) :
    b.toZFSet ∈ v :=
  htrans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)

/-- The same statement as downward closure of the member set. -/
public theorem toZFSet_mem_of_lt_mem {v : ZFSet.{u}} {a : Ordinal.{u}}
    (ha : a.toZFSet ∈ v) (htrans : ∀ y ∈ v, y ⊆ v) :
    ∀ b < a, b.toZFSet ∈ v :=
  fun _ hb => mem_toZFSet_of_mem_of_lt ha htrans hb

/-- **The rank formula follows from being a `toZFSet`**, not the other way round: this is the direction of the dependency
that makes `VON-C-000126`'s shortcut circular. -/
public theorem eq_rank_toZFSet_of_eq_toZFSet {v : ZFSet.{u}} {a : Ordinal.{u}}
    (h : v = a.toZFSet) : v.rank.toZFSet = v := by
  rw [h, Ordinal.rank_toZFSet]


/-- **Each vertex of a subset-chain closure is the von Neumann ordinal of its own rank.** -/
public theorem eq_rank_toZFSet_of_chain {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hchain : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u) :
    ∀ v ∈ ZFSet.tc x h, v = (ZFSet.rank v).toZFSet := by
  classical
  have key : ∀ (a : Ordinal.{u}) (v : ZFSet.{u}), ZFSet.rank v = a → v ∈ ZFSet.tc x h →
      v = a.toZFSet := by
    intro a
    refine WellFoundedLT.induction a (motive := fun a => ∀ (v : ZFSet.{u}), ZFSet.rank v = a →
      v ∈ ZFSet.tc x h → v = a.toZFSet) ?_
    intro a ih v hrank hv
    have htrans : ∀ y ∈ v, y ⊆ v := fun y hy => subset_of_mem_of_chain h hchain hv hy
    apply ZFSet.ext
    intro y
    constructor
    · -- a member is the ordinal of its own rank, and that rank is below `a`
      intro hy
      have hyv : y ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hy
      have hlt : ZFSet.rank y < a := by
        rw [← hrank]
        exact ZFSet.rank_lt_of_mem hy
      have hy' : y = (ZFSet.rank y).toZFSet := ih (ZFSet.rank y) hlt y rfl hyv
      rw [hy']
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
    · -- `b < rank v` gives a member whose rank is at least `b`
      intro hy
      obtain ⟨b, hb, hby⟩ := Ordinal.mem_toZFSet_iff.mp hy
      have hb' : b < ZFSet.rank v := by rw [hrank]; exact hb
      obtain ⟨w, hwv, hbw⟩ := ZFSet.lt_rank_iff.mp hb'
      have hwv' : w ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hwv
      have hwlt : ZFSet.rank w < a := by
        rw [← hrank]
        exact ZFSet.rank_lt_of_mem hwv
      have hw' : w = (ZFSet.rank w).toZFSet := ih (ZFSet.rank w) hwlt w rfl hwv'
      have hmem : b.toZFSet ∈ v := by
        rcases lt_or_eq_of_le hbw with hlt | heq
        · have hmem_w : b.toZFSet ∈ w := by
            rw [hw']
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
          exact htrans w hwv hmem_w
        · rw [heq, ← hw']
          exact hwv
      rw [← hby]
      exact hmem
  exact fun v hv => key (ZFSet.rank v) v rfl hv

/-- **A subset-chain closure consists of ordinals.** -/
public theorem isOrdinal_of_chain {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hchain : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u) :
    ∀ v ∈ ZFSet.tc x h, v.IsOrdinal := by
  intro v hv
  rw [eq_rank_toZFSet_of_chain h hchain v hv]
  exact ZFSet.isOrdinal_toZFSet _

/-- **A subset-chain closure is a von Neumann numeral.** This closes : it is the composition of the rank
characterisation, membership comparability and `exists_vNum_of_comparable`. -/
public theorem exists_vNum_of_chain {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hchain : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u) :
    ∃ n : ℕ, x = vNum n :=
  exists_vNum_of_comparable h (fun v hv u hu hne =>
    comparable_of_chain_ordinals h hchain (isOrdinal_of_chain h hchain) u hu v hv
      (fun he => hne he.symm))


/-- The numerals are nested: `i ≤ j` gives `vNum i ⊆ vNum j`. -/
public theorem vNum_mono : ∀ (i j : ℕ), i ≤ j → vNum.{u} i ⊆ vNum.{u} j := by
  intro i j
  induction j with
  | zero =>
    intro hij
    rw [Nat.le_zero.mp hij]
  | succ n ih =>
    intro hij
    rcases Nat.lt_or_eq_of_le hij with h | h
    · intro x hx
      exact ZFSet.mem_insert_iff.mpr (Or.inr (ih (Nat.lt_succ_iff.mp h) hx))
    · rw [h]

/-- **The closure of a numeral is the interval of numerals below it.** -/
public theorem mem_tc_vNum : ∀ (n : ℕ) (w : ZFSet.{u}),
    w ∈ ZFSet.tc (vNum.{u} n) (vNum_hf n) ↔ ∃ i, i ≤ n ∧ w = vNum.{u} i := by
  intro n
  induction n with
  | zero =>
    intro w
    have h0 : ZFSet.tc (vNum.{u} 0) (vNum_hf 0) = ({(∅ : ZFSet.{u})} : Finset ZFSet.{u}) := by
      rw [ZFSet.tc_congr (vNum_hf 0) (ZFSet.hf_empty : (vNum.{u} 0).HF)]
      exact tc_empty_eq
    rw [h0, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, Nat.zero_le 0, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [Nat.le_zero.mp hi]
      rfl
  | succ n ih =>
    intro w
    rw [tc_vNum_succ, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n + 1, Nat.le_refl _, rfl⟩
      · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact Or.inr ⟨i, Nat.lt_succ_iff.mp h, rfl⟩
      · exact Or.inl (by rw [h])

/-- **The closure of a numeral is a subset-chain** — the converse of `Von.exists_vNum_of_chain`. -/
public theorem subset_chain_vNum (n : ℕ) :
    ∀ u ∈ ZFSet.tc (vNum.{u} n) (vNum_hf n), ∀ v ∈ ZFSet.tc (vNum.{u} n) (vNum_hf n),
      u ⊆ v ∨ v ⊆ u := by
  intro u hu v hv
  obtain ⟨i, _, rfl⟩ := (mem_tc_vNum n u).mp hu
  obtain ⟨j, _, rfl⟩ := (mem_tc_vNum n v).mp hv
  rcases le_total i j with h | h
  · exact Or.inl (vNum_mono i j h)
  · exact Or.inr (vNum_mono j i h)

/-- A numeral has a subset-chain closure. -/
public theorem subset_chain_of_eq_vNum {x : ZFSet.{u}} {n : ℕ} (hx : x = vNum.{u} n)
    (h : ZFSet.HF x) :
    ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u := by
  subst hx
  rw [ZFSet.tc_congr h (vNum_hf n)]
  exact subset_chain_vNum n

/-- **A hereditarily finite set has a subset-chain closure exactly when it is a von Neumann numeral.**  Two-sided:
`exists_vNum_of_chain` and `subset_chain_vNum`. -/
public theorem exists_vNum_iff_subset_chain {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∃ n : ℕ, x = vNum.{u} n)
      ↔ ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u := by
  constructor
  · rintro ⟨n, rfl⟩
    exact subset_chain_of_eq_vNum rfl h
  · intro hchain
    exact exists_vNum_of_chain h hchain

/-- **CAPSTONE: the Ackermann encoding reflects inclusion on the closure exactly on the numerals.**

    enc reflects ⊆ on tc x   ⟺   x is a von Neumann numeral

This is the statement `VON-E-037` measured on all 65,536 sets below rank 5 and `VON-C-000120` could only record as measured; it
is now a theorem, two-sided. -/
public theorem enc_reflects_iff_vNum {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, encTC x h u ≤ encTC x h v → u ⊆ v)
      ↔ ∃ n : ℕ, x = vNum.{u} n :=
  (enc_reflects_iff_chain h).trans (exists_vNum_iff_subset_chain h).symm


/-- Members of the transitive closure of an ordinal are ordinals. -/
public theorem isOrdinal_of_mem_tc {x : ZFSet.{u}} (hx : x.IsOrdinal) (h : ZFSet.HF x) :
    ∀ v ∈ ZFSet.tc x h, v.IsOrdinal := by
  intro v hv
  have hmain : ∀ y, ZFSet.Reach x y → y.IsOrdinal := by
    intro y hy
    induction hy with
    | refl => exact hx
    | step _ hz ih => exact ih.mem hz
  exact hmain v (ZFSet.mem_tc.mp hv)

/-- **The closure of an ordinal is a subset-chain.** -/
public theorem subset_chain_of_isOrdinal {x : ZFSet.{u}} (hx : x.IsOrdinal) (h : ZFSet.HF x) :
    ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u :=
  fun u hu v hv =>
    ZFSet.IsOrdinal.subset_total (isOrdinal_of_mem_tc hx h u hu) (isOrdinal_of_mem_tc hx h v hv)

/-- **Hereditarily finite ordinals are exactly the von Neumann numerals.** -/
public theorem exists_vNum_iff_isOrdinal {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∃ n : ℕ, x = vNum.{u} n) ↔ x.IsOrdinal := by
  constructor
  · rintro ⟨n, rfl⟩
    exact isOrdinal_of_chain (vNum_hf n) (subset_chain_vNum n) _ (ZFSet.self_mem_tc (vNum_hf n))
  · intro hx
    exact (exists_vNum_iff_subset_chain h).mpr (subset_chain_of_isOrdinal hx h)

/-- **The encoding reflects inclusion exactly on the (hereditarily finite) ordinals.**  The same statement as
`Von.enc_reflects_iff_vNum` with no numeral in it. -/
public theorem enc_reflects_iff_isOrdinal {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, encTC x h u ≤ encTC x h v → u ⊆ v) ↔ x.IsOrdinal :=
  (enc_reflects_iff_vNum h).trans (exists_vNum_iff_isOrdinal h)

/-- **Under downward closure, two vertices of equal rank coincide.**  Both have as members exactly the vertices of lower rank,
and extensionality finishes.  This is the extensionality step that makes the profile-refined bound have the same extremal family
as the unconditional one. -/
public theorem eq_of_downward_same_rank {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hd : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, ZFSet.rank u < ZFSet.rank v → u ∈ v)
    {u v : ZFSet.{u}} (hu : u ∈ ZFSet.tc x h) (hv : v ∈ ZFSet.tc x h)
    (hr : ZFSet.rank u = ZFSet.rank v) : u = v := by
  classical
  apply ZFSet.ext
  intro w
  constructor
  · intro hw
    have hwtc : w ∈ ZFSet.tc x h := ZFSet.tc_closed h hu hw
    refine hd w hwtc v hv ?_
    rw [← hr]
    exact ZFSet.rank_lt_of_mem hw
  · intro hw
    have hwtc : w ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hw
    refine hd w hwtc u hu ?_
    rw [hr]
    exact ZFSet.rank_lt_of_mem hw

/-- **Downward closure makes the whole closure a `⊆`-chain.**  For `rank u < rank v`, `u ∈ v` by the hypothesis, and every
member of `u` has rank below `u`'s, hence is a member of `v` too; equal ranks coincide by the previous lemma. -/
public theorem subset_chain_of_downward {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hd : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, ZFSet.rank u < ZFSet.rank v → u ∈ v) :
    ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, u ⊆ v ∨ v ⊆ u := by
  intro u hu v hv
  rcases lt_trichotomy (ZFSet.rank u) (ZFSet.rank v) with hlt | heq | hgt
  · left
    intro w hw
    have hwtc : w ∈ ZFSet.tc x h := ZFSet.tc_closed h hu hw
    exact hd w hwtc v hv (lt_trans (ZFSet.rank_lt_of_mem hw) hlt)
  · right
    rw [eq_of_downward_same_rank h hd hu hv heq]
  · right
    intro w hw
    have hwtc : w ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hw
    exact hd w hwtc u hu (lt_trans (ZFSet.rank_lt_of_mem hw) hgt)

/-- **Downward closure already forces a numeral.** -/
public theorem exists_vNum_of_downward {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hd : ∀ u ∈ ZFSet.tc x h, ∀ v ∈ ZFSet.tc x h, ZFSet.rank u < ZFSet.rank v → u ∈ v) :
    ∃ n : ℕ, x = vNum.{u} n :=
  exists_vNum_of_chain h (subset_chain_of_downward h hd)

/-- **A numeral is downward closed in its own rank order**: the lemma `vNum_rank` converts the rank comparison into an
index comparison, and `vNum_mem_iff` finishes. -/
public theorem contains_lower_of_eq_vNum {n : ℕ} :
    ∀ u ∈ ZFSet.tc (vNum.{u} n) (vNum_hf n), ∀ v ∈ ZFSet.tc (vNum.{u} n) (vNum_hf n),
      ZFSet.rank u < ZFSet.rank v → u ∈ v := by
  intro u hu v hv hlt
  obtain ⟨i, -, rfl⟩ := (mem_tc_vNum n u).mp hu
  obtain ⟨j, -, rfl⟩ := (mem_tc_vNum n v).mp hv
  rw [vNum_rank, vNum_rank] at hlt
  exact (vNum_mem_iff j (vNum i)).mpr ⟨i, Nat.cast_lt.mp hlt, rfl⟩

/-- **Equality in the profile-refined bound is attained exactly by the numerals.**  So the refinement of `VON-C-000137`
redistributes the member budget without enlarging the extremal family. -/
public theorem two_mul_edgeCount_eq_iff_numeral {x : ZFSet.{u}} (h : ZFSet.HF x) :
    2 * ZFSet.edgeCount x h
        = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) - (sameRankPairs x h).card
      ↔ ∃ n : ℕ, x = vNum.{u} n := by
  rw [two_mul_edgeCount_eq_iff_contains_lower h]
  constructor
  · exact fun hd => exists_vNum_of_downward h hd
  · rintro ⟨n, rfl⟩
    rw [ZFSet.tc_congr h (vNum_hf n)]
    exact contains_lower_of_eq_vNum

/-- **`vNum n = (n : Ordinal).toZFSet`** — the numeral tower is the ordinal tower.  Mathlib's
`ZFSet.IsOrdinal.toZFSet_rank_eq` gives `x = (rank x).toZFSet` for any ordinal, and `vNum n` is an ordinal with rank `n`
(`Von.vNum_rank`, `Von.exists_vNum_iff_isOrdinal`). This closes without the `Order.succ` lemmas it was blocked on. -/
public theorem vNum_eq_toZFSet (n : ℕ) :
    vNum.{u} n = ((n : Ordinal.{u})).toZFSet := by
  have hord : (vNum.{u} n).IsOrdinal :=
    (exists_vNum_iff_isOrdinal (vNum_hf n)).mp ⟨n, rfl⟩
  rw [← vNum_rank n]
  exact (ZFSet.IsOrdinal.toZFSet_rank_eq hord).symm

/-- **: transitive vertices force a numeral.** -/
public theorem exists_vNum_of_transitive_vertices {x : ZFSet.{u}} (h : ZFSet.HF x)
    (htrans : ∀ v ∈ ZFSet.tc x h, v.IsTransitive) :
    ∃ n : ℕ, x = vNum.{u} n := by
  classical
  have key : ∀ (a : Ordinal.{u}) (v : ZFSet.{u}), ZFSet.rank v = a →
      v ∈ ZFSet.tc x h → ∃ k : ℕ, v = vNum.{u} k := by
    intro a
    refine WellFoundedLT.induction a (motive := fun a => ∀ (v : ZFSet.{u}), ZFSet.rank v = a →
      v ∈ ZFSet.tc x h → ∃ k : ℕ, v = vNum.{u} k) ?_
    intro a ih v hrank hv
    -- every member of `v` is a numeral, by induction on rank
    have hmem_num : ∀ y ∈ v, ∃ k : ℕ, y = vNum.{u} k := by
      intro y hy
      have hytc : y ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hy
      have hlt : ZFSet.rank y < a := by
        rw [← hrank]
        exact ZFSet.rank_lt_of_mem hy
      exact ih (ZFSet.rank y) hlt y rfl hytc
    -- the index of a member
    set f : ZFSet.{u} → ℕ :=
      fun y => if hh : ∃ k : ℕ, y = vNum.{u} k then Classical.choose hh else 0 with hf
    have hf_spec : ∀ y ∈ v, y = vNum.{u} (f y) := by
      intro y hy
      have hh : ∃ k : ℕ, y = vNum.{u} k := hmem_num y hy
      rw [hf]
      simp only [dif_pos hh]
      exact Classical.choose_spec hh
    -- the index set of `v`
    set M : Finset ℕ := (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).image f with hM
    have hM_mem : ∀ k : ℕ, k ∈ M ↔ vNum.{u} k ∈ v := by
      intro k
      constructor
      · intro hk
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        have hyv : y ∈ v := (ZFSet.mem_elems.mp hy)
        rw [← hf_spec y hyv]
        exact hyv
      · intro hk
        refine Finset.mem_image.mpr ⟨vNum.{u} k, ZFSet.mem_elems.mpr hk, ?_⟩
        have h1 : vNum.{u} k = vNum.{u} (f (vNum.{u} k)) := hf_spec (vNum.{u} k) hk
        exact vNum_injective h1.symm
    -- transitivity of `v` makes `M` downward closed
    have hM_down : ∀ k ∈ M, ∀ j ∈ Finset.range k, j ∈ M := by
      intro k hk j hj
      rw [Finset.mem_range] at hj
      have hvk : vNum.{u} k ∈ v := (hM_mem k).mp hk
      have hsub : vNum.{u} k ⊆ v := (htrans v hv).subset_of_mem hvk
      exact (hM_mem j).mpr (hsub ((vNum_mem_iff k (vNum j)).mpr ⟨j, hj, rfl⟩))
    -- `M` has as many elements as `v`
    have hM_card : M.card = (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card := by
      rw [hM]
      refine Finset.card_image_of_injOn ?_
      intro y hy z hz heq
      have hyv : y ∈ v := ZFSet.mem_elems.mp hy
      have hzv : z ∈ v := ZFSet.mem_elems.mp hz
      rw [hf_spec y hyv, hf_spec z hzv, heq]
    -- a downward-closed finite subset of `ℕ` is an initial segment
    have hM_range : M = Finset.range M.card := by
      have hsub : M ⊆ Finset.range M.card := by
        intro k hk
        rw [Finset.mem_range]
        have h1 : Finset.range k ⊆ M := fun j hj => hM_down k hk j hj
        have hk_notin : k ∉ Finset.range k := by simp
        have hstrict : Finset.range k ⊂ M := ⟨h1, fun hsub => hk_notin (hsub hk)⟩
        have h2 := Finset.card_lt_card hstrict
        rwa [Finset.card_range] at h2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])
    refine ⟨M.card, ?_⟩
    apply ZFSet.ext
    intro y
    constructor
    · intro hy
      rw [hf_spec y hy]
      have hk : f y ∈ M := (hM_mem (f y)).mpr (by rw [← hf_spec y hy]; exact hy)
      rw [hM_range, Finset.mem_range] at hk
      exact (vNum_mem_iff M.card (vNum (f y))).mpr ⟨f y, hk, rfl⟩
    · intro hy
      obtain ⟨j, hj, rfl⟩ := (vNum_mem_iff M.card y).mp hy
      exact (hM_mem j).mp (by rw [hM_range]; exact Finset.mem_range.mpr hj)
  exact key (ZFSet.rank x) x rfl (ZFSet.self_mem_tc h)

/-- **, two-sided**: a hereditarily finite set has a closure all of whose vertices are transitive exactly when it is a von
Neumann numeral.  This **weakens the hypothesis** of `Von.exists_vNum_of_chain`: pairwise comparability of the closure is replaced
by transitivity of each vertex separately, a condition with no comparability in it. -/
public theorem transitive_vertices_iff_vNum {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∀ v ∈ ZFSet.tc x h, v.IsTransitive) ↔ ∃ n : ℕ, x = vNum.{u} n := by
  classical
  constructor
  · exact exists_vNum_of_transitive_vertices h
  · rintro ⟨n, rfl⟩
    rw [ZFSet.tc_congr h (vNum_hf n)]
    intro v hv
    obtain ⟨k, -, rfl⟩ := (mem_tc_vNum n v).mp hv
    exact fun y hy =>
      ZFSet.IsOrdinal.subset_of_mem ((exists_vNum_iff_isOrdinal (vNum_hf k)).mp ⟨k, rfl⟩) hy

/-- **At most one set of each rank has a transitive closure.** -/
public theorem eq_of_transitive_vertices {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y)
    (htx : ∀ v ∈ ZFSet.tc x hx, v.IsTransitive) (hty : ∀ v ∈ ZFSet.tc y hy, v.IsTransitive)
    (hr : ZFSet.rank x = ZFSet.rank y) : x = y := by
  obtain ⟨m, rfl⟩ := exists_vNum_of_transitive_vertices hx htx
  obtain ⟨n, rfl⟩ := exists_vNum_of_transitive_vertices hy hty
  have h2 : ((m : Ordinal.{u}) = (n : Ordinal.{u})) := by
    rw [← vNum_rank m, ← vNum_rank n]
    exact hr
  rw [Nat.cast_inj.mp h2]

end Von
