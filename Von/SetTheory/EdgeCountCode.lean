module

public import Mathlib.Tactic
public import Von.Combinatorics.DoubleCount
public import Von.SetTheory.Ackermann
public import Von.SetTheory.ClosureOperator
public import Von.SetTheory.RankTower

set_option autoImplicit false

/-!
# Composing the code and graph bridges: the edge count is a total popcount

`Documentation/Bridges.md` records that `sets → code → arithmetic` has not been composed with anything since
`VON-P-002`. Composing it with the graph bridge's edge count `E(x) = Σ_{v ∈ tc x} |v|` costs one rewrite, because
**cardinality is popcount** (`Von.card_eq_bitIndices_length`):

    E(x) = Σ_{v ∈ tc x} popcount (A v)

The edge count — a graph-theoretic quantity — is the total number of set bits in the codes of the closure. That is a
*translation* between two existing invariants rather than a new one, which is what the inventory said the programme
was missing. It also tells you where to look for bounds on `E`: at the popcounts of the closure's codes, not at the
graph.
-/

open ZFSet Classical
open scoped BigOperators
universe u

namespace Von

/-- **The edge count is the total popcount of the closure's codes.** -/
public theorem edgeCount_eq_sum_bitIndices (x : ZFSet.{u}) (h : ZFSet.HF x) :
    ZFSet.edgeCount x h =
      ∑ v : {v // v ∈ ZFSet.tc x h},
        (enc v.1 (ZFSet.HF.of_mem_tc h v.2)).bitIndices.length := by
  simp only [ZFSet.edgeCount]
  exact Finset.sum_congr rfl fun v _ => card_eq_bitIndices_length _

/-- Anything reachable from `∅` is `∅`. -/
public theorem eq_empty_of_reach_empty (v : ZFSet.{u}) (hr : ZFSet.Reach (∅ : ZFSet.{u}) v) :
    v = ∅ := by
  induction hr with
  | refl => rfl
  | step _ hz ih => exact absurd (ih ▸ hz) (ZFSet.notMem_empty _)

public theorem edgeCount_eq_zero_iff (x : ZFSet.{u}) (h : ZFSet.HF x) :
    ZFSet.edgeCount x h = 0 ↔ x = ∅ := by
  constructor
  · intro hzero
    -- every term of the (vanishing) sum is zero
    have hall : ∀ w : {v // v ∈ ZFSet.tc x h},
        (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card = 0 := by
      intro w
      by_contra hw
      have hpos : 0 < ∑ w ∈ (ZFSet.tc x h).attach,
          (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨w, Finset.mem_attach _ w, Nat.pos_of_ne_zero hw⟩
      simp only [ZFSet.edgeCount] at hzero
      rw [hzero] at hpos
      exact absurd hpos (lt_irrefl 0)
    -- in particular the term for `x` itself
    have hx := hall ⟨x, ZFSet.self_mem_tc h⟩
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y, y ∈ x := by
      by_contra hc
      exact hne (ZFSet.ext fun z =>
        ⟨fun hz => absurd ⟨z, hz⟩ hc, fun hz => absurd hz (ZFSet.notMem_empty z)⟩)
    rw [Finset.card_eq_zero] at hx
    have hy' : y ∈ ZFSet.elems x (ZFSet.HF.of_mem_tc h (ZFSet.self_mem_tc h)) :=
      ZFSet.mem_elems.mpr hy
    rw [hx] at hy'
    exact absurd hy' (Finset.notMem_empty y)
  · intro he
    subst he
    have hzero : ∀ w : {v // v ∈ ZFSet.tc (∅ : ZFSet.{u}) h},
        (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card = 0 := by
      intro w
      have hw : w.1 = ∅ := eq_empty_of_reach_empty w.1 ((ZFSet.mem_tc).mp w.2)
      have hempty : ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2) = ∅ := by
        refine Finset.ext fun y => ⟨fun hy => ?_, fun hy => by simp at hy⟩
        have h1 : y ∈ w.1 := ZFSet.mem_elems.mp hy
        have h2 : y ∈ (∅ : ZFSet.{u}) := (ZFSet.ext_iff.mp hw y).mp h1
        simpa using h2
      rw [hempty, Finset.card_empty]
    simp only [ZFSet.edgeCount]
    exact Finset.sum_eq_zero fun w _ => hzero w

/-- A set with no elements has cardinality zero. -/
public theorem elems_card_eq_zero_of_eq_empty {w : ZFSet.{u}} (hw : w = ∅) (hwf : ZFSet.HF w) :
    (ZFSet.elems w hwf).card = 0 := by
  have hempty : ZFSet.elems w hwf = ∅ := by
    refine Finset.ext fun y => ⟨fun hy => ?_, fun hy => by simp at hy⟩
    have h1 : y ∈ w := ZFSet.mem_elems.mp hy
    have h2 : y ∈ (∅ : ZFSet.{u}) := (ZFSet.ext_iff.mp hw y).mp h1
    simpa using h2
  rw [hempty, Finset.card_empty]

/-- A nonempty set has at least one element. -/
public theorem one_le_elems_card_of_ne_empty {w : ZFSet.{u}} (hw : w ≠ ∅) (hwf : ZFSet.HF w) :
    1 ≤ (ZFSet.elems w hwf).card := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ w := by
    by_contra hc
    exact hw (ZFSet.ext fun z =>
      ⟨fun hz => absurd ⟨z, hz⟩ hc, fun hz => absurd hz (ZFSet.notMem_empty z)⟩)
  exact Finset.card_pos.mpr ⟨y, ZFSet.mem_elems.mpr hy⟩

/-- **The spanning-tree bound: a membership graph has at least `n - 1` edges.** -/
public theorem card_tc_le_edgeCount_succ (x : ZFSet.{u}) (h : ZFSet.HF x) :
    (ZFSet.tc x h).card ≤ ZFSet.edgeCount x h + 1 := by
  have hcard : (ZFSet.tc x h).attach.card = (ZFSet.tc x h).card := Finset.card_attach
  by_cases hex : (∅ : ZFSet.{u}) ∈ ZFSet.tc x h
  · -- the empty set is a vertex: delete it, and every remaining term is at least one
    obtain ⟨w0, hw0⟩ : ∃ w0 : {v // v ∈ ZFSet.tc x h}, w0.1 = ∅ := ⟨⟨∅, hex⟩, rfl⟩
    have hmem : w0 ∈ (ZFSet.tc x h).attach := Finset.mem_attach _ w0
    have hpoint : ∀ w ∈ (ZFSet.tc x h).attach.erase w0,
        1 ≤ (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      intro w hw
      refine one_le_elems_card_of_ne_empty ?_ _
      intro hweq
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext (by rw [hweq, hw0] : w.1 = w0.1))
    have hle : ((ZFSet.tc x h).attach.erase w0).card ≤ ZFSet.edgeCount x h := by
      calc ((ZFSet.tc x h).attach.erase w0).card
          = ∑ _w ∈ (ZFSet.tc x h).attach.erase w0, (1 : ℕ) := by simp
        _ ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase w0,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := Finset.sum_le_sum hpoint
        _ ≤ ∑ w ∈ (ZFSet.tc x h).attach,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
        _ = ZFSet.edgeCount x h := by simp only [ZFSet.edgeCount]
    have hc : ((ZFSet.tc x h).attach.erase w0).card = (ZFSet.tc x h).card - 1 := by
      rw [Finset.card_erase_of_mem hmem, hcard]
    omega
  · -- no empty vertex: every term is at least one, giving the stronger `width ≤ E`
    have hpoint : ∀ w ∈ (ZFSet.tc x h).attach,
        1 ≤ (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      intro w _
      refine one_le_elems_card_of_ne_empty ?_ _
      intro hweq
      exact hex (hweq ▸ w.2)
    have hle : (ZFSet.tc x h).attach.card ≤ ZFSet.edgeCount x h := by
      calc (ZFSet.tc x h).attach.card
          = ∑ _w ∈ (ZFSet.tc x h).attach, (1 : ℕ) := by simp
        _ ≤ ∑ w ∈ (ZFSet.tc x h).attach,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := Finset.sum_le_sum hpoint
        _ = ZFSet.edgeCount x h := by simp only [ZFSet.edgeCount]
    omega

/-- **Equality in the spanning-tree bound forces `x` to be a singleton or empty.** Contrapositive form. -/
public theorem card_tc_le_edgeCount_of_two_le_card (x : ZFSet.{u}) (h : ZFSet.HF x)
    (hx : 2 ≤ (ZFSet.elems x h).card) : (ZFSet.tc x h).card ≤ ZFSet.edgeCount x h := by
  have hxne : x ≠ ∅ := by
    intro he
    have h0 : (ZFSet.elems x h).card = 0 := elems_card_eq_zero_of_eq_empty he h
    omega
  set wx : {v // v ∈ ZFSet.tc x h} := ⟨x, ZFSet.self_mem_tc h⟩ with hwxdef
  have hwx : wx.1 = x := rfl
  have hwxmem : wx ∈ (ZFSet.tc x h).attach := Finset.mem_attach _ wx
  have hself : (ZFSet.elems x (ZFSet.HF.of_mem_tc h wx.2)).card = (ZFSet.elems x h).card := by
    -- both are the cardinality of the members of `x`
    congr 1
  have hsplit : ZFSet.edgeCount x h
      = (ZFSet.elems x (ZFSet.HF.of_mem_tc h wx.2)).card
        + ∑ w ∈ (ZFSet.tc x h).attach.erase wx,
            (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
    rw [ZFSet.edgeCount, ← Finset.sum_erase_add _ _ hwxmem, add_comm]
  by_cases hex : (∅ : ZFSet.{u}) ∈ ZFSet.tc x h
  · -- erase the empty set as well: every surviving term is at least one
    obtain ⟨w0, hw0⟩ : ∃ w0 : {v // v ∈ ZFSet.tc x h}, w0.1 = ∅ := ⟨⟨∅, hex⟩, rfl⟩
    have hw0mem : w0 ∈ (ZFSet.tc x h).attach.erase wx := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ w0⟩
      intro hEq
      have : w0.1 = wx.1 := by rw [hEq]
      rw [hw0, hwx] at this
      exact hxne this.symm
    have hpoint : ∀ w ∈ ((ZFSet.tc x h).attach.erase wx).erase w0,
        1 ≤ (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      intro w hw
      refine one_le_elems_card_of_ne_empty ?_ _
      intro hweq
      have hne : w ≠ w0 := (Finset.mem_erase.mp hw).1
      exact hne (Subtype.ext (by rw [hweq, hw0]))
    have hle : (((ZFSet.tc x h).attach.erase wx).erase w0).card
        ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wx,
            (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      calc (((ZFSet.tc x h).attach.erase wx).erase w0).card
          = ∑ _w ∈ ((ZFSet.tc x h).attach.erase wx).erase w0, (1 : ℕ) := by simp
        _ ≤ ∑ w ∈ ((ZFSet.tc x h).attach.erase wx).erase w0,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := Finset.sum_le_sum hpoint
        _ ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wx,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
    have hcard : (((ZFSet.tc x h).attach.erase wx).erase w0).card
        = (ZFSet.tc x h).card - 2 := by
      rw [Finset.card_erase_of_mem hw0mem, Finset.card_erase_of_mem hwxmem, Finset.card_attach]
      omega
    omega
  · -- no empty set: every term is at least one
    have hpoint : ∀ w ∈ (ZFSet.tc x h).attach.erase wx,
        1 ≤ (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      intro w _
      refine one_le_elems_card_of_ne_empty ?_ _
      intro hweq
      exact hex (hweq ▸ w.2)
    have hle : ((ZFSet.tc x h).attach.erase wx).card
        ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wx,
            (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      calc ((ZFSet.tc x h).attach.erase wx).card
          = ∑ _w ∈ (ZFSet.tc x h).attach.erase wx, (1 : ℕ) := by simp
        _ ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wx,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := Finset.sum_le_sum hpoint
    have hcard : ((ZFSet.tc x h).attach.erase wx).card = (ZFSet.tc x h).card - 1 := by
      rw [Finset.card_erase_of_mem hwxmem, Finset.card_attach]
    omega


/-- **Equality in the spanning-tree bound makes `x` empty or a singleton.** -/
public theorem eq_empty_or_singleton_of_edgeCount_eq (x : ZFSet.{u}) (h : ZFSet.HF x)
    (heq : ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1) :
    x = ∅ ∨ ∃ y, x = {y} := by
  rcases eq_or_ne x ∅ with he | hne
  · exact Or.inl he
  · refine Or.inr ?_
    have hge1 : 1 ≤ (ZFSet.elems x h).card := one_le_elems_card_of_ne_empty hne h
    have hw1 : 1 ≤ (ZFSet.tc x h).card :=
      Finset.card_pos.mpr ⟨x, ZFSet.self_mem_tc h⟩
    have hlt : (ZFSet.elems x h).card < 2 := by
      by_contra hc
      have h2 : 2 ≤ (ZFSet.elems x h).card := by omega
      have hle := card_tc_le_edgeCount_of_two_le_card x h h2
      omega
    have hcard1 : (ZFSet.elems x h).card = 1 := by omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨y, ?_⟩
    refine ZFSet.ext fun z => ?_
    rw [ZFSet.mem_singleton]
    constructor
    · intro hz
      have h1 : z ∈ ZFSet.elems x h := ZFSet.mem_elems.mpr hz
      rw [hy] at h1
      simpa using h1
    · intro hz
      subst hz
      exact ZFSet.mem_elems.mp (by rw [hy]; simp)

/-- **Two members at any vertex of the closure make the spanning-tree bound strict.** -/
public theorem card_tc_le_edgeCount_of_two_le_card_mem (x : ZFSet.{u}) (h : ZFSet.HF x)
    {v : ZFSet.{u}} (hv : v ∈ ZFSet.tc x h) (hv2 : 2 ≤ (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card) :
    (ZFSet.tc x h).card ≤ ZFSet.edgeCount x h := by
  set wv : {w // w ∈ ZFSet.tc x h} := ⟨v, hv⟩ with hwvdef
  have hwv : wv.1 = v := rfl
  have hwvmem : wv ∈ (ZFSet.tc x h).attach := Finset.mem_attach _ wv
  have hself : (ZFSet.elems v (ZFSet.HF.of_mem_tc h wv.2)).card
      = (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card := by
    congr 1
  have hv2' : 2 ≤ (ZFSet.elems v (ZFSet.HF.of_mem_tc h wv.2)).card := hself ▸ hv2
  have hsplit : ZFSet.edgeCount x h
      = (ZFSet.elems v (ZFSet.HF.of_mem_tc h wv.2)).card
        + ∑ w ∈ (ZFSet.tc x h).attach.erase wv,
            (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
    rw [ZFSet.edgeCount, ← Finset.sum_erase_add _ _ hwvmem, add_comm]
  have hvne : v ≠ ∅ := by
    intro he
    have h0 : (ZFSet.elems v (ZFSet.HF.of_mem_tc h wv.2)).card = 0 :=
      elems_card_eq_zero_of_eq_empty he _
    omega
  by_cases hex : (∅ : ZFSet.{u}) ∈ ZFSet.tc x h
  · obtain ⟨w0, hw0⟩ : ∃ w0 : {w // w ∈ ZFSet.tc x h}, w0.1 = ∅ := ⟨⟨∅, hex⟩, rfl⟩
    have hw0mem : w0 ∈ (ZFSet.tc x h).attach.erase wv := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ w0⟩
      intro hEq
      have : w0.1 = wv.1 := by rw [hEq]
      rw [hw0, hwv] at this
      exact hvne this.symm
    have hpoint : ∀ w ∈ ((ZFSet.tc x h).attach.erase wv).erase w0,
        1 ≤ (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      intro w hw
      refine one_le_elems_card_of_ne_empty ?_ _
      intro hweq
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext (by rw [hweq, hw0]))
    have hle : (((ZFSet.tc x h).attach.erase wv).erase w0).card
        ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wv,
            (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      calc (((ZFSet.tc x h).attach.erase wv).erase w0).card
          = ∑ _w ∈ ((ZFSet.tc x h).attach.erase wv).erase w0, (1 : ℕ) := by simp
        _ ≤ ∑ w ∈ ((ZFSet.tc x h).attach.erase wv).erase w0,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := Finset.sum_le_sum hpoint
        _ ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wv,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
    have hcard : (((ZFSet.tc x h).attach.erase wv).erase w0).card
        = (ZFSet.tc x h).card - 2 := by
      rw [Finset.card_erase_of_mem hw0mem, Finset.card_erase_of_mem hwvmem, Finset.card_attach]
      omega
    omega
  · have hpoint : ∀ w ∈ (ZFSet.tc x h).attach.erase wv,
        1 ≤ (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      intro w _
      refine one_le_elems_card_of_ne_empty ?_ _
      intro hweq
      exact hex (hweq ▸ w.2)
    have hle : ((ZFSet.tc x h).attach.erase wv).card
        ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wv,
            (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := by
      calc ((ZFSet.tc x h).attach.erase wv).card
          = ∑ _w ∈ (ZFSet.tc x h).attach.erase wv, (1 : ℕ) := by simp
        _ ≤ ∑ w ∈ (ZFSet.tc x h).attach.erase wv,
              (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card := Finset.sum_le_sum hpoint
    have hcard : ((ZFSet.tc x h).attach.erase wv).card = (ZFSet.tc x h).card - 1 := by
      rw [Finset.card_erase_of_mem hwvmem, Finset.card_attach]
    omega

/-- **The chain condition: every vertex of an extremal closure is a singleton or empty.** -/
public theorem forall_singleton_of_edgeCount_eq (x : ZFSet.{u}) (h : ZFSet.HF x)
    (heq : ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1) :
    ∀ v ∈ ZFSet.tc x h, v = ∅ ∨ ∃ w, v = {w} := by
  intro v hv
  rcases eq_or_ne v ∅ with he | hne
  · exact Or.inl he
  · refine Or.inr ?_
    have hge1 : 1 ≤ (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card :=
      one_le_elems_card_of_ne_empty hne _
    have hw1 : 1 ≤ (ZFSet.tc x h).card := Finset.card_pos.mpr ⟨x, ZFSet.self_mem_tc h⟩
    have hlt : (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card < 2 := by
      by_contra hc
      have h2 : 2 ≤ (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card := by omega
      have := card_tc_le_edgeCount_of_two_le_card_mem x h hv h2
      omega
    have hcard1 : (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card = 1 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨w, ?_⟩
    refine ZFSet.ext fun z => ?_
    rw [ZFSet.mem_singleton]
    constructor
    · intro hz
      have h1 : z ∈ ZFSet.elems v (ZFSet.HF.of_mem_tc h hv) := ZFSet.mem_elems.mpr hz
      rw [hw] at h1
      simpa using h1
    · intro hz
      subst hz
      exact ZFSet.mem_elems.mp (by rw [hw]; simp)

private theorem card_elems_eq_one_of_singleton {v : ZFSet.{u}} (hv : ZFSet.HF v) {y : ZFSet.{u}}
    (hvy : v = {y}) : (ZFSet.elems v hv).card = 1 := by
  have hset : ZFSet.elems v hv = {y} := by
    refine Finset.ext fun z => ?_
    rw [ZFSet.mem_elems, Finset.mem_singleton]
    constructor
    · intro hz
      rw [hvy] at hz
      exact ZFSet.mem_singleton.mp hz
    · intro hz
      rw [hvy, hz]
      exact ZFSet.mem_singleton.mpr rfl
  rw [hset, Finset.card_singleton]

/-- A vertex of least rank in the closure must be `∅`. -/
private theorem empty_mem_tc_of_forall_singleton (x : ZFSet.{u}) (h : ZFSet.HF x)
    (hs : ∀ v ∈ ZFSet.tc x h, v = ∅ ∨ ∃ w, v = {w}) :
    (∅ : ZFSet.{u}) ∈ ZFSet.tc x h := by
  have hne : (ZFSet.tc x h).attach.Nonempty :=
    ⟨⟨x, ZFSet.self_mem_tc h⟩, Finset.mem_attach _ _⟩
  obtain ⟨wmin, -, hmin⟩ := Finset.exists_min_image (ZFSet.tc x h).attach
    (fun w : {v // v ∈ ZFSet.tc x h} => ZFSet.rank w.1) hne
  by_contra hnot
  rcases hs wmin.1 wmin.2 with he | ⟨y, hy⟩
  · exact hnot (he ▸ wmin.2)
  · have hymem : y ∈ wmin.1 := by
      rw [hy]
      exact ZFSet.mem_singleton.mpr rfl
    have hycl : y ∈ ZFSet.tc x h :=
      (ZFSet.mem_tc).mpr (ZFSet.Reach.step ((ZFSet.mem_tc).mp wmin.2) hymem)
    have hlt : ZFSet.rank y < ZFSet.rank wmin.1 := ZFSet.rank_lt_of_mem hymem
    have hle := hmin ⟨y, hycl⟩ (Finset.mem_attach _ _)
    exact absurd hlt (not_lt.mpr hle)

/-- **Singleton closures are extremal: the converse of `VON-C-000093`.** -/
public theorem edgeCount_eq_of_forall_singleton (x : ZFSet.{u}) (h : ZFSet.HF x)
    (hs : ∀ v ∈ ZFSet.tc x h, v = ∅ ∨ ∃ w, v = {w}) :
    ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1 := by
  have hterm : ∀ w : {v // v ∈ ZFSet.tc x h},
      (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card = if w.1 = ∅ then 0 else 1 := by
    intro w
    rcases hs w.1 w.2 with he | ⟨y, hy⟩
    · rw [if_pos he]
      exact elems_card_eq_zero_of_eq_empty he _
    · have hne : w.1 ≠ ∅ := by
        intro hc
        rw [hy] at hc
        exact ZFSet.notMem_empty y (hc ▸ (ZFSet.mem_singleton.mpr rfl))
      rw [if_neg hne]
      exact card_elems_eq_one_of_singleton (ZFSet.HF.of_mem_tc h w.2) hy
  have hempty : (∅ : ZFSet.{u}) ∈ ZFSet.tc x h := empty_mem_tc_of_forall_singleton x h hs
  set w0 : {v // v ∈ ZFSet.tc x h} := ⟨∅, hempty⟩ with hw0def
  have hw0 : w0.1 = ∅ := rfl
  have huniq : ∀ w : {v // v ∈ ZFSet.tc x h}, w = w0 ↔ w.1 = ∅ := by
    intro w
    constructor
    · intro hw; rw [hw]
    · intro hw; exact Subtype.ext (hw.trans hw0.symm)
  have h1 : (∑ w ∈ (ZFSet.tc x h).attach,
        (ZFSet.elems w.1 (ZFSet.HF.of_mem_tc h w.2)).card)
      = ∑ w ∈ (ZFSet.tc x h).attach, (if w.1 ≠ ∅ then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hterm w]
    by_cases hw : w.1 = ∅ <;> simp [hw]
  rw [ZFSet.edgeCount, h1, ← Finset.sum_filter]
  have hfilter : ((ZFSet.tc x h).attach.filter (fun w : {v // v ∈ ZFSet.tc x h} => w.1 ≠ ∅))
      = (ZFSet.tc x h).attach.erase w0 := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_attach, and_true, true_and]
    exact ((huniq w).not).symm
  rw [hfilter, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_attach _ w0), Finset.card_attach]


/-- **The extremal characterisation, as an iff.** -/
public theorem edgeCount_eq_iff_forall_singleton (x : ZFSet.{u}) (h : ZFSet.HF x) :
    ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1 ↔
      ∀ v ∈ ZFSet.tc x h, v = ∅ ∨ ∃ w, v = {w} :=
  ⟨forall_singleton_of_edgeCount_eq x h, edgeCount_eq_of_forall_singleton x h⟩

/-- **The edge count is monotone under inclusion.** -/
public theorem edgeCount_mono {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (h : S ⊆ T) : ZFSet.edgeCount S hS ≤ ZFSet.edgeCount T hT := by
  rcases eq_or_ne T S with hTS | hne
  · subst hTS
    exact le_of_eq (congrArg (fun hh => ZFSet.edgeCount T hh) (Subsingleton.elim hT hS))
  -- `T` cannot be in the closure of `S`: it would have strictly smaller rank
  have hTnot : T ∉ ZFSet.tc S hS := by
    intro hmem
    have hlt := rank_lt_of_mem_tc_of_ne hS hmem hne
    have hle : ZFSet.rank S ≤ ZFSet.rank T := rank_le_of_subset h
    exact absurd hlt (not_lt.mpr hle)
  have hsub : ∀ v ∈ ZFSet.tc S hS, v ≠ S → v ∈ ZFSet.tc T hT := tc_mono hS hT h
  -- the tails are nested
  have htail : (ZFSet.tc S hS).erase S ⊆ (ZFSet.tc T hT).erase T := by
    intro v hv
    obtain ⟨hvne, hvin⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr ⟨fun hEq => hTnot (hEq ▸ hvin), hsub v hvin hvne⟩
  have hcard : ZFSet.setCard S ≤ ZFSet.setCard T := by
    rw [ZFSet.setCard_eq hS, ZFSet.setCard_eq hT]
    exact Finset.card_le_card fun x hx => ZFSet.mem_elems.mpr (h (ZFSet.mem_elems.mp hx))
  have hSsplit : ZFSet.edgeCount S hS
      = ZFSet.setCard S + ∑ v ∈ (ZFSet.tc S hS).erase S, ZFSet.setCard v := by
    rw [ZFSet.edgeCount_eq_sum_setCard, ← Finset.sum_erase_add _ _ (ZFSet.self_mem_tc hS), add_comm]
  have hTsplit : ZFSet.edgeCount T hT
      = ZFSet.setCard T + ∑ v ∈ (ZFSet.tc T hT).erase T, ZFSet.setCard v := by
    rw [ZFSet.edgeCount_eq_sum_setCard, ← Finset.sum_erase_add _ _ (ZFSet.self_mem_tc hT), add_comm]
  rw [hSsplit, hTsplit]
  exact Nat.add_le_add hcard
    (Finset.sum_le_sum_of_subset_of_nonneg htail (fun _ _ _ => Nat.zero_le _))

/-- **Extremality is hereditary**: every vertex of an extremal closure tops its own extremal closure. -/
public theorem edgeCount_eq_of_mem_tc {x v : ZFSet.{u}} (h : ZFSet.HF x)
    (hv : v ∈ ZFSet.tc x h) (heq : ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1) :
    ZFSet.edgeCount v (ZFSet.HF.of_mem_tc h hv) = (ZFSet.tc v (ZFSet.HF.of_mem_tc h hv)).card - 1 := by
  -- the closure of a member of the closure sits inside the closure
  have hsub : ZFSet.tc v (ZFSet.HF.of_mem_tc h hv) ⊆ ZFSet.tc x h := by
    intro w hw
    exact ZFSet.mem_tc.mpr (ZFSet.Reach.trans (ZFSet.mem_tc.mp hv) (ZFSet.mem_tc.mp hw))
  -- and so inherits the singleton-or-empty property
  refine edgeCount_eq_of_forall_singleton v _ fun w hw => ?_
  exact forall_singleton_of_edgeCount_eq x h heq w (hsub hw)

-- **Consolidation note.** This family is `Von.chain` from `Von/SetTheory/RankTower`, where `chain_rank` and
-- `chain_enc` already establish that it is recognised by rank and by Ackermann code. An earlier revision of this module
-- introduced a duplicate `chain`; it was removed (§13: avoid unnecessary duplication). Nothing below depends on the name.

/-- **Extremal sets are chains.** -/
public theorem exists_chain_of_edgeCount_eq {x : ZFSet.{u}} (h : ZFSet.HF x)
    (heq : ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1) : ∃ r : ℕ, x = chain r := by
  have key : ∀ (y : ZFSet.{u}) (hy : ZFSet.HF y),
      ZFSet.edgeCount y hy = (ZFSet.tc y hy).card - 1 → ∃ r : ℕ, y = chain r := by
    intro y hy
    refine WellFoundedLT.induction (ZFSet.rank y) (motive := fun a : Ordinal.{u} =>
      ∀ (z : ZFSet.{u}) (hz : ZFSet.HF z), ZFSet.rank z = a →
        ZFSet.edgeCount z hz = (ZFSet.tc z hz).card - 1 → ∃ r : ℕ, z = chain r) ?_ y hy rfl
    intro a ih z hz hrank heq
    rcases eq_or_ne z ∅ with he | hne
    · exact ⟨0, he⟩
    · -- a non-empty extremal set is a singleton
      obtain ⟨w, hw⟩ : ∃ w, z = {w} :=
        (forall_singleton_of_edgeCount_eq z hz heq z (ZFSet.self_mem_tc hz)).resolve_left hne
      have hwmem : w ∈ z := by rw [hw]; exact ZFSet.mem_singleton.mpr rfl
      have hv : w ∈ ZFSet.tc z hz := (ZFSet.mem_tc).mpr (ZFSet.Reach.of_mem hwmem)
      -- `w` is extremal too, at strictly smaller rank
      have hwext : ZFSet.edgeCount w (ZFSet.HF.of_mem_tc hz hv)
          = (ZFSet.tc w (ZFSet.HF.of_mem_tc hz hv)).card - 1 :=
        edgeCount_eq_of_mem_tc hz hv heq
      have hlt : ZFSet.rank w < a := by
        rw [← hrank]
        exact ZFSet.rank_lt_of_mem hwmem
      obtain ⟨r, hr⟩ := ih (ZFSet.rank w) hlt w (ZFSet.HF.of_mem_tc hz hv) rfl hwext
      refine ⟨Nat.succ r, ?_⟩
      rw [hw, hr]
      rfl
  exact key x h heq

/-- **The closure of a singleton.** -/
public theorem tc_singleton_eq (w : ZFSet.{u}) (hw : ZFSet.HF w) :
    ZFSet.tc ({w} : ZFSet.{u}) (ZFSet.hf_singleton w hw)
      = insert ({w} : ZFSet.{u}) (ZFSet.tc w hw) := by
  have hmem : ({w} : ZFSet.{u}) ∈ ZFSet.tc ({w} : ZFSet.{u}) (ZFSet.hf_singleton w hw) :=
    ZFSet.self_mem_tc _
  have hwmem : w ∈ ZFSet.tc ({w} : ZFSet.{u}) (ZFSet.hf_singleton w hw) :=
    ZFSet.mem_tc_of_mem _ (ZFSet.mem_singleton.mpr rfl)
  refine Finset.ext fun v => ?_
  constructor
  · intro hv
    have hr := (ZFSet.mem_tc).mp hv
    clear hv
    induction hr with
    | refl => exact Finset.mem_insert_self _ _
    | @step y hy z hz ih =>
      rw [Finset.mem_insert] at ih ⊢
      by_cases hy' : y = {w}
      · right
        rw [hy'] at hz
        rw [ZFSet.mem_singleton] at hz
        rw [hz]
        exact ZFSet.self_mem_tc hw
      · right
        rcases ih with ih | ih
        · exact absurd ih hy'
        · exact ZFSet.tc_closed hw ih hz
  · intro hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hmem
    · exact ZFSet.mem_tc.mpr
        (ZFSet.Reach.trans ((ZFSet.mem_tc).mp hwmem) ((ZFSet.mem_tc).mp hv))

/-- Every vertex of a chain's closure is empty or a singleton. -/
private theorem all_singleton_chain : ∀ r : ℕ,
    ∀ v : ZFSet.{u}, v ∈ ZFSet.tc (chain.{u} r) (chain_hf.{u} r) →
      v = ∅ ∨ ∃ y : ZFSet.{u}, v = {y}
  | 0 => by
    intro v hv
    refine Or.inl ?_
    have hr := (ZFSet.mem_tc).mp hv
    clear hv
    induction hr with
    | refl => rfl
    | step _ hz ih => exact absurd (ih ▸ hz) (ZFSet.notMem_empty _)
  | (r + 1) => by
    intro v hv
    change v ∈ ZFSet.tc ({chain.{u} r} : ZFSet.{u})
      (ZFSet.hf_singleton (chain.{u} r) (chain_hf.{u} r)) at hv
    rw [tc_singleton_eq (chain.{u} r) (chain_hf.{u} r), Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact Or.inr ⟨chain.{u} r, rfl⟩
    · exact all_singleton_chain r v hv

/-- **The chains are extremal.** -/
public theorem edgeCount_chain (r : ℕ) :
    ZFSet.edgeCount (chain.{u} r) (chain_hf.{u} r) = (ZFSet.tc (chain.{u} r) (chain_hf.{u} r)).card - 1 :=
  edgeCount_eq_of_forall_singleton (chain.{u} r) (chain_hf.{u} r) (all_singleton_chain r)

/-- **The extremal sets are exactly the chains.** -/
public theorem edgeCount_eq_iff_exists_chain (x : ZFSet.{u}) (h : ZFSet.HF x) :
    ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1 ↔ ∃ r : ℕ, x = chain.{u} r := by
  constructor
  · exact exists_chain_of_edgeCount_eq h
  · rintro ⟨r, rfl⟩
    exact edgeCount_chain r

/-- **Each vertex of the closure has at most `width − 1` members.** -/
public theorem card_elems_le_card_tc_sub_one {x : ZFSet.{u}} (h : ZFSet.HF x) {v : ZFSet.{u}}
    (hv : v ∈ ZFSet.tc x h) :
    (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card ≤ (ZFSet.tc x h).card - 1 := by
  have hsub : ZFSet.elems v (ZFSet.HF.of_mem_tc h hv) ⊆ (ZFSet.tc x h).erase v := by
    intro u hu
    have huv : u ∈ v := ZFSet.mem_elems.mp hu
    refine Finset.mem_erase.mpr ⟨?_, ZFSet.tc_closed h hv huv⟩
    intro hEq
    have hlt := ZFSet.rank_lt_of_mem huv
    rw [hEq] at hlt
    exact absurd hlt (lt_irrefl _)
  calc (ZFSet.elems v (ZFSet.HF.of_mem_tc h hv)).card
      ≤ ((ZFSet.tc x h).erase v).card := Finset.card_le_card hsub
    _ = (ZFSet.tc x h).card - 1 := Finset.card_erase_of_mem hv

/-- **Upper bound: `E ≤ width · (width − 1)`.** -/
public theorem edgeCount_le_card_mul {x : ZFSet.{u}} (h : ZFSet.HF x) :
    ZFSet.edgeCount x h ≤ (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) := by
  rw [ZFSet.edgeCount_eq_sum_setCard]
  have hterm : ∀ v ∈ ZFSet.tc x h, ZFSet.setCard v ≤ (ZFSet.tc x h).card - 1 := by
    intro v hv
    rw [ZFSet.setCard_eq (ZFSet.HF.of_mem_tc h hv)]
    exact card_elems_le_card_tc_sub_one h hv
  calc ∑ v ∈ ZFSet.tc x h, ZFSet.setCard v
      ≤ ∑ _v ∈ ZFSet.tc x h, ((ZFSet.tc x h).card - 1) := Finset.sum_le_sum hterm
    _ = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) := by
        simp [Finset.sum_const, mul_comm]


/-- **The extremal family is recognised by every bridge at once.**

`E = width − 1` pins `x` to the chain `chain r`; and for that family the library already knows the other two
representations: `chain_rank` (rank is `r`) and `chain_enc` (the Ackermann code is `EncTower r`). So the sets extremal for
the *graph* invariant are recognisable in the *arithmetic* and *order* representations as well — the morphism statement
the F18 frontier asked for. -/
public theorem extremal_recognised {x : ZFSet.{u}} (h : ZFSet.HF x)
    (heq : ZFSet.edgeCount x h = (ZFSet.tc x h).card - 1) :
    ∃ r : ℕ, x = chain r ∧ ZFSet.rank x = (r : Ordinal.{u}) ∧ enc x h = EncTower r := by
  obtain ⟨r, rfl⟩ := exists_chain_of_edgeCount_eq h heq
  exact ⟨r, rfl, chain_rank r, by rw [enc_proof_irrel _ _]; exact chain_enc r⟩

/-- **Exactly one extremal set per rank.** -/
public theorem eq_of_extremal_same_rank {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y)
    (heqx : ZFSet.edgeCount x hx = (ZFSet.tc x hx).card - 1)
    (heqy : ZFSet.edgeCount y hy = (ZFSet.tc y hy).card - 1)
    (hrank : ZFSet.rank x = ZFSet.rank y) : x = y := by
  obtain ⟨r, rfl, hr, -⟩ := extremal_recognised hx heqx
  obtain ⟨s, rfl, hs, -⟩ := extremal_recognised hy heqy
  have : (r : Ordinal.{u}) = (s : Ordinal.{u}) := by rw [← hr, ← hs]; exact hrank
  have hrs : r = s := by exact_mod_cast this
  rw [hrs]

/-- The closure of `∅` is `{∅}`. -/
public theorem tc_empty_eq : ZFSet.tc (∅ : ZFSet.{u}) ZFSet.hf_empty = {(∅ : ZFSet.{u})} := by
  ext v
  rw [Finset.mem_singleton, ZFSet.mem_tc]
  exact ⟨eq_empty_of_reach_empty v, fun hv => hv ▸ ZFSet.Reach.refl⟩

/-- **The width of the `r`-th chain is `r + 1`.** -/
public theorem card_tc_chain : ∀ r : ℕ,
    (ZFSet.tc (chain.{u} r) (chain_hf.{u} r)).card = r + 1
  | 0 => by
    show (ZFSet.tc (∅ : ZFSet.{u}) ZFSet.hf_empty).card = 0 + 1
    rw [tc_empty_eq, Finset.card_singleton]
  | (r + 1) => by
    have hstep : ZFSet.tc (chain.{u} (r + 1)) (chain_hf.{u} (r + 1))
        = insert (chain.{u} (r + 1)) (ZFSet.tc (chain.{u} r) (chain_hf.{u} r)) := by
      simpa [chain] using tc_singleton_eq (chain.{u} r) (chain_hf.{u} r)
    have hnot : chain.{u} (r + 1) ∉ ZFSet.tc (chain.{u} r) (chain_hf.{u} r) := by
      intro hmem
      have hne : chain.{u} (r + 1) ≠ chain.{u} r := by
        intro heq
        have hcast : ((r + 1 : ℕ) : Ordinal.{u}) = ((r : ℕ) : Ordinal.{u}) := by
          rw [← chain_rank (r + 1), ← chain_rank r]
          exact congrArg ZFSet.rank heq
        exact Nat.succ_ne_self r (Nat.cast_injective hcast)
      have hlt := rank_lt_of_mem_tc_of_ne (chain_hf.{u} r) hmem hne
      have hcontra : ((r + 1 : ℕ) : Ordinal.{u}) < ((r : ℕ) : Ordinal.{u}) := by
        rw [← chain_rank (r + 1), ← chain_rank r]
        exact hlt
      have hle : ((r : ℕ) : Ordinal.{u}) ≤ ((r + 1 : ℕ) : Ordinal.{u}) := by
        exact_mod_cast Nat.le_succ r
      exact absurd hcontra (not_lt.mpr hle)
    rw [hstep, Finset.card_insert_of_notMem hnot, card_tc_chain r]

/-- **The `r`-th chain has exactly `r` edges: `E = rank`.** -/
public theorem edgeCount_chain_eq_rank (r : ℕ) :
    ZFSet.edgeCount (chain.{u} r) (chain_hf.{u} r) = r := by
  have h := edgeCount_chain r
  rw [h, card_tc_chain r]
  omega

/-- **The sharp upper bound on the edge count: `2·E ≤ width·(width−1)`.** -/
public theorem two_mul_edgeCount_le (x : ZFSet.{u}) (h : ZFSet.HF x) :
    2 * ZFSet.edgeCount x h ≤ (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) := by
  classical
  -- (1) the members of a vertex, as a filter of the closure
  have hfilter : ∀ (v : ZFSet.{u}) (hv : v ∈ ZFSet.tc x h),
      ZFSet.elems v (ZFSet.HF.of_mem_tc h hv) = (ZFSet.tc x h).filter (fun u => u ∈ v) := by
    intro v hv
    refine Finset.ext fun u => ?_
    rw [Finset.mem_filter, ZFSet.mem_elems]
    exact ⟨fun hu => ⟨ZFSet.tc_closed h hv hu, hu⟩, fun hu => hu.2⟩
  -- (2) the edge set as a filtered product, of cardinality `E`
  set P : Finset (ZFSet.{u} × ZFSet.{u}) :=
    ((ZFSet.tc x h).product (ZFSet.tc x h)).filter (fun p => p.2 ∈ p.1) with hP
  have hmove : (ZFSet.edgeCount x h)
      = ∑ v ∈ ZFSet.tc x h, ((ZFSet.tc x h).filter (fun u => u ∈ v)).card := by
    rw [ZFSet.edgeCount_eq_sum_setCard]
    exact Finset.sum_congr rfl fun v hv => by
      rw [← hfilter v hv, ZFSet.setCard_eq (ZFSet.HF.of_mem_tc h hv)]
  have hPcard : P.card = ZFSet.edgeCount x h := by
    rw [hP, ← Finset.sum_card_filter_eq_card_filter_product (s := ZFSet.tc x h) (r := fun v u => u ∈ v), ← hmove]
  -- (3) the transpose, and (4) the diagonal
  set T : Finset (ZFSet.{u} × ZFSet.{u}) := P.image Prod.swap with hT
  set D : Finset (ZFSet.{u} × ZFSet.{u}) :=
    (ZFSet.tc x h).image (fun a => (a, a)) with hD
  have hTcard : T.card = P.card := Finset.card_image_of_injOn (fun a _ b _ hab => by
    have := congrArg Prod.swap hab
    simpa [Prod.swap_swap] using this)
  have hDcard : D.card = (ZFSet.tc x h).card :=
    Finset.card_image_of_injOn (fun a _ b _ hab => by simpa using congrArg Prod.fst hab)
  -- (5) everything sits inside `tc x × tc x`
  have hPsub : P ⊆ (ZFSet.tc x h).product (ZFSet.tc x h) := Finset.filter_subset _ _
  have hTsub : T ⊆ (ZFSet.tc x h).product (ZFSet.tc x h) := by
    intro p hp
    rw [hT, Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hPsub hq)
    exact Finset.mem_product.mpr ⟨h2, h1⟩
  have hDsub : D ⊆ (ZFSet.tc x h).product (ZFSet.tc x h) := by
    intro p hp
    rw [hD, Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨ha, ha⟩
  -- (6) pairwise disjointness
  have hPD : Disjoint P D := by
    rw [Finset.disjoint_left]
    intro p hp hpd
    obtain ⟨a, -, hpa⟩ := Finset.mem_image.mp (hD ▸ hpd)
    have h1 : p.2 ∈ p.1 := (Finset.mem_filter.mp hp).2
    have h1' : a ∈ a := by
      rw [← hpa] at h1
      exact h1
    exact absurd (ZFSet.rank_lt_of_mem h1') (not_lt.mpr (le_refl _))
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro p hp hpt
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hT ▸ hpt)
    have h1 : p.2 ∈ p.1 := (Finset.mem_filter.mp hp).2
    have h2 : q.2 ∈ q.1 := (Finset.mem_filter.mp hq).2
    have h1' : q.1 ∈ q.2 := by
      rw [hqp.symm] at h1
      exact h1
    exact absurd (ZFSet.rank_lt_of_mem h1') (not_lt.mpr (le_of_lt (ZFSet.rank_lt_of_mem h2)))
  have hTD : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro p hp hpd
    obtain ⟨a, -, hpa⟩ := Finset.mem_image.mp (hD ▸ hpd)
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hT ▸ hp)
    have h2 : q.2 ∈ q.1 := (Finset.mem_filter.mp hq).2
    have hs : (a, a) = Prod.swap q := hpa.trans hqp.symm
    have hfst : a = q.2 := congrArg Prod.fst hs
    have hsnd : a = q.1 := congrArg Prod.snd hs
    have heq : q.2 = q.1 := hfst.symm.trans hsnd
    rw [heq] at h2
    exact absurd (ZFSet.rank_lt_of_mem h2) (not_lt.mpr (le_refl _))
  -- (7) the count
  have hdisj1 : Disjoint (P ∪ T) D := Finset.disjoint_union_left.mpr ⟨hPD, hTD⟩
  have hunion_sub : (P ∪ T) ∪ D ⊆ (ZFSet.tc x h).product (ZFSet.tc x h) :=
    Finset.union_subset (Finset.union_subset hPsub hTsub) hDsub
  have hcardunion : ((P ∪ T) ∪ D).card = P.card + T.card + D.card := by
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hPT]
  have hbound : P.card + T.card + D.card ≤ (ZFSet.tc x h).card * (ZFSet.tc x h).card := by
    have hprod : ((ZFSet.tc x h).product (ZFSet.tc x h)).card
        = (ZFSet.tc x h).card * (ZFSet.tc x h).card := Finset.card_product _ _
    rw [← hprod, ← hcardunion]
    exact Finset.card_le_card hunion_sub
  rw [hPcard, hTcard, hDcard] at hbound
  have hV : 1 ≤ (ZFSet.tc x h).card :=
    Finset.card_pos.mpr ⟨x, ZFSet.self_mem_tc h⟩
  have h2 : 2 * ZFSet.edgeCount x h + (ZFSet.tc x h).card
      ≤ (ZFSet.tc x h).card * (ZFSet.tc x h).card := by omega
  have h3 : 2 * ZFSet.edgeCount x h
      ≤ (ZFSet.tc x h).card * (ZFSet.tc x h).card - (ZFSet.tc x h).card :=
    Nat.le_sub_of_add_le h2
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at *
  exact h3

/-- **`E ≤ C(width, 2)`.** -/
public theorem edgeCount_le_choose (x : ZFSet.{u}) (h : ZFSet.HF x) :
    ZFSet.edgeCount x h ≤ (ZFSet.tc x h).card.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
  calc ZFSet.edgeCount x h * 2 = 2 * ZFSet.edgeCount x h := by ring
    _ ≤ _ := two_mul_edgeCount_le x h

/-- **The closure recursion for the von Neumann numerals.** -/
public theorem tc_vNum_succ (n : ℕ) :
    ZFSet.tc (vNum.{u} (n + 1)) (vNum_hf (n + 1))
      = insert (vNum.{u} (n + 1)) (ZFSet.tc (vNum.{u} n) (vNum_hf n)) := by
  classical
  have hmem : vNum.{u} n ∈ vNum.{u} (n + 1) :=
    (vNum_mem_iff (n + 1) (vNum n)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩
  have hmain : ∀ w, ZFSet.Reach (vNum.{u} (n + 1)) w →
      w = vNum.{u} (n + 1) ∨ w ∈ ZFSet.tc (vNum.{u} n) (vNum_hf n) := by
    intro w hw
    induction hw with
    | refl => exact Or.inl rfl
    | @step y hy z hz ih =>
      rcases ih with rfl | ih
      · refine Or.inr ?_
        have hz' : z ∈ insert (vNum n) (vNum n) := hz
        rw [ZFSet.mem_insert_iff] at hz'
        rcases hz' with rfl | h2
        · exact ZFSet.self_mem_tc (vNum_hf n)
        · exact ZFSet.mem_tc_of_mem (vNum_hf n) h2
      · exact Or.inr (ZFSet.tc_closed (vNum_hf n) ih hz)
  refine Finset.ext fun v => ?_
  constructor
  · intro hv
    show v ∈ insert (vNum.{u} (n + 1)) (ZFSet.tc (vNum.{u} n) (vNum_hf n))
    rw [Finset.mem_insert]
    exact hmain v ((ZFSet.mem_tc).mp hv)
  · intro hv
    rw [Finset.mem_insert] at hv
    refine ZFSet.mem_tc.mpr ?_
    rcases hv with rfl | hv
    · exact ZFSet.Reach.refl
    · exact ZFSet.Reach.trans (ZFSet.Reach.of_mem hmem) ((ZFSet.mem_tc).mp hv)

/-- **Equality in the sharp upper bound: the von Neumann numerals attain it.** -/
public theorem two_mul_edgeCount_vNum : ∀ n : ℕ,
    2 * ZFSet.edgeCount (vNum.{u} n) (vNum_hf n) = n * (n + 1)
  | 0 => by
    have h0 : ZFSet.edgeCount (vNum.{u} 0) (vNum_hf 0) = 0 :=
      (edgeCount_eq_zero_iff _ _).mpr rfl
    rw [h0]
  | (n + 1) => by
    have hmem : vNum.{u} n ∈ vNum.{u} (n + 1) :=
      (vNum_mem_iff (n + 1) (vNum n)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩
    have hnotmem : vNum.{u} (n + 1) ∉ ZFSet.tc (vNum.{u} n) (vNum_hf n) := by
      intro hmem'
      have hne : vNum.{u} (n + 1) ≠ vNum.{u} n := by
        intro hEq
        have h1 : ZFSet.rank (vNum n) < ZFSet.rank (vNum n) := by
          have hlt : ZFSet.rank (vNum n) < ZFSet.rank (vNum (n + 1)) := ZFSet.rank_lt_of_mem hmem
          rwa [hEq] at hlt
        exact absurd h1 (lt_irrefl _)
      have h2 := rank_lt_of_mem_tc_of_ne (vNum_hf n) hmem' hne
      exact absurd h2 (not_lt.mpr (le_of_lt (ZFSet.rank_lt_of_mem hmem)))
    have hsplit : ZFSet.edgeCount (vNum.{u} (n + 1)) (vNum_hf (n + 1))
        = (n + 1) + ZFSet.edgeCount (vNum.{u} n) (vNum_hf n) := by
      classical
      rw [ZFSet.edgeCount_eq_sum_setCard, tc_vNum_succ]
      rw [Finset.sum_insert hnotmem, ← ZFSet.edgeCount_eq_sum_setCard,
        ZFSet.setCard_eq (vNum_hf (n + 1)), vNum_card (n + 1)]
    rw [hsplit]
    have hIH := two_mul_edgeCount_vNum n
    nlinarith [hIH]


/-- The width of a von Neumann numeral: `|tc (vNum n)| = n + 1`. -/
public theorem card_tc_vNum : ∀ n : ℕ,
    (ZFSet.tc (vNum.{u} n) (vNum_hf n)).card = n + 1
  | 0 => by
    have h0 : ZFSet.tc (vNum.{u} 0) (vNum_hf 0) = {(∅ : ZFSet.{u})} := tc_empty_eq
    rw [h0, Finset.card_singleton]
  | (n + 1) => by
    have hnotmem : vNum.{u} (n + 1) ∉ ZFSet.tc (vNum.{u} n) (vNum_hf n) := by
      intro hmem'
      have hmem : vNum.{u} n ∈ vNum.{u} (n + 1) :=
        (vNum_mem_iff (n + 1) (vNum n)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩
      have hne : vNum.{u} (n + 1) ≠ vNum.{u} n := by
        intro hEq
        have h1 : ZFSet.rank (vNum n) < ZFSet.rank (vNum n) := by
          have hlt : ZFSet.rank (vNum n) < ZFSet.rank (vNum (n + 1)) := ZFSet.rank_lt_of_mem hmem
          rwa [hEq] at hlt
        exact absurd h1 (lt_irrefl _)
      exact absurd (rank_lt_of_mem_tc_of_ne (vNum_hf n) hmem' hne)
        (not_lt.mpr (le_of_lt (ZFSet.rank_lt_of_mem hmem)))
    rw [tc_vNum_succ, Finset.card_insert_of_notMem hnotmem, card_tc_vNum n]

/-- **Exact equality in the sharp bound**: `2·E = width·(width−1)` for the von Neumann numerals. -/
public theorem two_mul_edgeCount_vNum_eq (n : ℕ) :
    2 * ZFSet.edgeCount (vNum.{u} n) (vNum_hf n)
      = (ZFSet.tc (vNum.{u} n) (vNum_hf n)).card * ((ZFSet.tc (vNum.{u} n) (vNum_hf n)).card - 1) := by
  rw [two_mul_edgeCount_vNum n, card_tc_vNum n]
  have : n + 1 - 1 = n := by omega
  rw [this, Nat.mul_comm]

/-- The **membership pairs** of the closure: `(v,u)` with `u ∈ v`. -/
public noncomputable def edgePairs (x : ZFSet.{u}) (h : ZFSet.HF x) : Finset (ZFSet.{u} × ZFSet.{u}) :=
  ((ZFSet.tc x h).product (ZFSet.tc x h)).filter (fun p => p.2 ∈ p.1)

/-- The **transposed** membership pairs. -/
public noncomputable def edgePairsT (x : ZFSet.{u}) (h : ZFSet.HF x) : Finset (ZFSet.{u} × ZFSet.{u}) :=
  (edgePairs x h).image Prod.swap

/-- The **diagonal** of the closure. -/
public noncomputable def diagPairs (x : ZFSet.{u}) (h : ZFSet.HF x) : Finset (ZFSet.{u} × ZFSet.{u}) :=
  (ZFSet.tc x h).image (fun a => (a, a))

/-- **The edge count is the number of membership pairs.** -/
public theorem edgePairs_card (x : ZFSet.{u}) (h : ZFSet.HF x) :
    (edgePairs x h).card = ZFSet.edgeCount x h := by
  classical
  have hfilter : ∀ (v : ZFSet.{u}) (hv : v ∈ ZFSet.tc x h),
      ZFSet.elems v (ZFSet.HF.of_mem_tc h hv) = (ZFSet.tc x h).filter (fun u => u ∈ v) := by
    intro v hv
    refine Finset.ext fun u => ?_
    rw [Finset.mem_filter, ZFSet.mem_elems]
    exact ⟨fun hu => ⟨ZFSet.tc_closed h hv hu, hu⟩, fun hu => hu.2⟩
  have hmove : ZFSet.edgeCount x h
      = ∑ v ∈ ZFSet.tc x h, ((ZFSet.tc x h).filter (fun u => u ∈ v)).card := by
    rw [ZFSet.edgeCount_eq_sum_setCard]
    exact Finset.sum_congr rfl fun v hv => by
      rw [← hfilter v hv, ZFSet.setCard_eq (ZFSet.HF.of_mem_tc h hv)]
  rw [edgePairs, ← Finset.sum_card_filter_eq_card_filter_product (s := ZFSet.tc x h) (r := fun v u => u ∈ v),
    ← hmove]

public theorem edgePairsT_card (x : ZFSet.{u}) (h : ZFSet.HF x) :
    (edgePairsT x h).card = (edgePairs x h).card :=
  Finset.card_image_of_injOn (fun a _ b _ hab => by
    have := congrArg Prod.swap hab
    simpa [Prod.swap_swap] using this)

public theorem diagPairs_card (x : ZFSet.{u}) (h : ZFSet.HF x) :
    (diagPairs x h).card = (ZFSet.tc x h).card :=
  Finset.card_image_of_injOn (fun a _ b _ hab => by simpa using congrArg Prod.fst hab)

/-- The membership pairs are off the diagonal. -/
public theorem edgePairs_disjoint_diag (x : ZFSet.{u}) (h : ZFSet.HF x) :
    Disjoint (edgePairs x h) (diagPairs x h) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hpd
  rw [diagPairs, Finset.mem_image] at hpd
  obtain ⟨a, -, hpa⟩ := hpd
  have h1 : p.2 ∈ p.1 := (Finset.mem_filter.mp hp).2
  have h1' : a ∈ a := by rw [← hpa] at h1; exact h1
  exact absurd (ZFSet.rank_lt_of_mem h1') (not_lt.mpr (le_refl _))

/-- The membership pairs and their transposes are disjoint: rank antisymmetry. -/
public theorem edgePairs_disjoint_transpose (x : ZFSet.{u}) (h : ZFSet.HF x) :
    Disjoint (edgePairs x h) (edgePairsT x h) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hpt
  rw [edgePairsT, Finset.mem_image] at hpt
  obtain ⟨q, hq, hqp⟩ := hpt
  have h1 : p.2 ∈ p.1 := (Finset.mem_filter.mp hp).2
  have h2 : q.2 ∈ q.1 := (Finset.mem_filter.mp hq).2
  have h1' : q.1 ∈ q.2 := by rw [hqp.symm] at h1; exact h1
  exact absurd (ZFSet.rank_lt_of_mem h1') (not_lt.mpr (le_of_lt (ZFSet.rank_lt_of_mem h2)))

/-- Everything sits in `tc x × tc x`. -/
public theorem edges_subset_product (x : ZFSet.{u}) (h : ZFSet.HF x) :
    edgePairs x h ∪ edgePairsT x h ∪ diagPairs x h
      ⊆ (ZFSet.tc x h).product (ZFSet.tc x h) := by
  classical
  have hP := Finset.filter_subset (fun p : ZFSet.{u} × ZFSet.{u} => p.2 ∈ p.1)
    ((ZFSet.tc x h).product (ZFSet.tc x h))
  have hT : edgePairsT x h ⊆ (ZFSet.tc x h).product (ZFSet.tc x h) := by
    intro p hp
    rw [edgePairsT, Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hP hq)
    exact Finset.mem_product.mpr ⟨h2, h1⟩
  have hD : diagPairs x h ⊆ (ZFSet.tc x h).product (ZFSet.tc x h) := by
    intro p hp
    rw [diagPairs, Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨ha, ha⟩
  exact Finset.union_subset (Finset.union_subset hP hT) hD

/-- **Tightness makes the closure totally ordered by `∈`.**

If the sharp bound is attained, the packing `edgePairs ∪ edgePairsᵀ ∪ diagPairs ⊆ tc x × tc x` is an equality of
cardinalities, hence an equality of sets; so every off-diagonal pair of closure elements carries a membership edge in one
direction. -/
public theorem comparable_of_extremal {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hext : 2 * ZFSet.edgeCount x h
      = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1)) :
    ∀ v ∈ ZFSet.tc x h, ∀ u ∈ ZFSet.tc x h, v ≠ u → u ∈ v ∨ v ∈ u := by
  classical
  have hPT : Disjoint (edgePairs x h) (edgePairsT x h) := edgePairs_disjoint_transpose x h
  have hPD : Disjoint (edgePairs x h) (diagPairs x h) := edgePairs_disjoint_diag x h
  have hTD : Disjoint (edgePairsT x h) (diagPairs x h) := by
    rw [Finset.disjoint_left]
    intro p hp hpd
    rw [diagPairs, Finset.mem_image] at hpd
    obtain ⟨a, -, hpa⟩ := hpd
    rw [edgePairsT, Finset.mem_image] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have h2 : q.2 ∈ q.1 := (Finset.mem_filter.mp hq).2
    have hs : (a, a) = Prod.swap q := hpa.trans hqp.symm
    have hfst : a = q.2 := congrArg Prod.fst hs
    have hsnd : a = q.1 := congrArg Prod.snd hs
    have heq : q.2 = q.1 := hfst.symm.trans hsnd
    rw [heq] at h2
    exact absurd (ZFSet.rank_lt_of_mem h2) (not_lt.mpr (le_refl _))
  have hdisj : Disjoint (edgePairs x h ∪ edgePairsT x h) (diagPairs x h) :=
    Finset.disjoint_union_left.mpr ⟨hPD, hTD⟩
  have hcard : ((edgePairs x h ∪ edgePairsT x h) ∪ diagPairs x h).card
      = (ZFSet.tc x h).card * (ZFSet.tc x h).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hPT, edgePairsT_card,
      edgePairs_card, diagPairs_card]
    have hV : 1 ≤ (ZFSet.tc x h).card := Finset.card_pos.mpr ⟨x, ZFSet.self_mem_tc h⟩
    have h2 : ZFSet.edgeCount x h + ZFSet.edgeCount x h = 2 * ZFSet.edgeCount x h := by ring
    rw [h2, hext, Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hV)
  have hprod : ((ZFSet.tc x h).product (ZFSet.tc x h)).card
      = (ZFSet.tc x h).card * (ZFSet.tc x h).card := Finset.card_product _ _
  have heq : (edgePairs x h ∪ edgePairsT x h) ∪ diagPairs x h
      = (ZFSet.tc x h).product (ZFSet.tc x h) := by
    refine Finset.eq_of_subset_of_card_le (edges_subset_product x h) ?_
    rw [hprod, hcard]
  intro v hv u hu hne
  have hmem : (v, u) ∈ (ZFSet.tc x h).product (ZFSet.tc x h) := Finset.mem_product.mpr ⟨hv, hu⟩
  rw [← heq, Finset.mem_union, Finset.mem_union] at hmem
  rcases hmem with (hp | ht) | hd
  · exact Or.inl (Finset.mem_filter.mp hp).2
  · rw [edgePairsT, Finset.mem_image] at ht
    obtain ⟨q, hq, hqp⟩ := ht
    have hq2 : q.2 ∈ q.1 := (Finset.mem_filter.mp hq).2
    have hfirst : q.2 = v := by
      have := congrArg Prod.fst hqp
      simpa using this
    have hsecond : q.1 = u := by
      have := congrArg Prod.snd hqp
      simpa using this
    exact Or.inr (hfirst ▸ hsecond ▸ hq2)
  · rw [diagPairs, Finset.mem_image] at hd
    obtain ⟨a, -, hpa⟩ := hd
    have h1 : a = v := congrArg Prod.fst hpa
    have h2 : a = u := congrArg Prod.snd hpa
    exact absurd (h1.symm.trans h2) hne

/-- **Each vertex of a totally comparable closure is a transitive set.** -/
public theorem vertex_transitive_of_comparable {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hcomp : ∀ v ∈ ZFSet.tc x h, ∀ u ∈ ZFSet.tc x h, v ≠ u → u ∈ v ∨ v ∈ u)
    {v y z : ZFSet.{u}} (hv : v ∈ ZFSet.tc x h) (hy : y ∈ v) (hz : z ∈ y) : z ∈ v := by
  have hyc : y ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hy
  have hzc : z ∈ ZFSet.tc x h := ZFSet.tc_closed h hyc hz
  rcases hcomp v hv z hzc (by
    intro hEq
    have h1 : ZFSet.rank z < ZFSet.rank v :=
      lt_trans (ZFSet.rank_lt_of_mem hz) (ZFSet.rank_lt_of_mem hy)
    rw [hEq] at h1
    exact absurd h1 (lt_irrefl _)) with hzv | hvz
  · exact hzv
  · -- `v ∈ z` would give `rank v < rank z < rank y < rank v`
    exfalso
    have hlt := ZFSet.rank_lt_of_mem hvz
    have h2 : ZFSet.rank v < ZFSet.rank v :=
      lt_trans hlt (lt_trans (ZFSet.rank_lt_of_mem hz) (ZFSet.rank_lt_of_mem hy))
    exact absurd h2 (lt_irrefl _)

/-- **In a totally comparable closure, a vertex's members are the elements of smaller rank.** -/
public theorem mem_iff_rank_lt_of_comparable {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hcomp : ∀ v ∈ ZFSet.tc x h, ∀ u ∈ ZFSet.tc x h, v ≠ u → u ∈ v ∨ v ∈ u)
    {v u : ZFSet.{u}} (hv : v ∈ ZFSet.tc x h) (hu : u ∈ ZFSet.tc x h) :
    u ∈ v ↔ ZFSet.rank u < ZFSet.rank v := by
  constructor
  · intro hmem
    exact ZFSet.rank_lt_of_mem hmem
  · intro hlt
    rcases hcomp v hv u hu (by
      intro hEq
      rw [hEq] at hlt
      exact absurd hlt (lt_irrefl _)) with hmem | hmem
    · exact hmem
    · exact absurd (ZFSet.rank_lt_of_mem hmem) (not_lt.mpr (le_of_lt hlt))

end Von
