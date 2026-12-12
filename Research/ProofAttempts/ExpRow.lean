import Mathlib.Tactic
import Von.SetTheory.Ackermann

/-!
# The exponential row: `|T ^ S| = |T| ^ |S|`

`ZFSet.funs S T` is the set of function graphs (Mathlib's `IsFunc`), i.e. subsets of `S × T` that relate
each `a ∈ S` to a unique `b ∈ T`.  Counting them gives the exponential law for cardinality, completing the
arithmetic trio `+`, `·`, `^` whose set-theoretic counterparts are disjoint union, product and function space.

The work is an equivalence between function graphs and actual functions on the element sets.
-/

open ZFSet Classical
universe u
namespace Von

/-- The value a function graph assigns to an element. -/
noncomputable def graphEval {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (a : ↥(ZFSet.elems S hS)) : ↥(ZFSet.elems T hT) :=
  ⟨Classical.choose (hf.2 a.1 (ZFSet.mem_elems.mp a.2)),
    (by
      have hmem : ZFSet.pair a.1 (Classical.choose (hf.2 a.1 (ZFSet.mem_elems.mp a.2))) ∈ f :=
        (Classical.choose_spec (hf.2 a.1 (ZFSet.mem_elems.mp a.2))).1
      have hprod : ZFSet.pair a.1 (Classical.choose (hf.2 a.1 (ZFSet.mem_elems.mp a.2))) ∈
          ZFSet.prod S T := hf.1 hmem
      obtain ⟨a', -, b, hb, hab⟩ := ZFSet.mem_prod.mp hprod
      have h2 := (ZFSet.pair_inj.mp hab).2
      rw [h2]
      exact ZFSet.mem_elems.mpr hb)⟩

theorem graphEval_mem {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (a : ↥(ZFSet.elems S hS)) :
    ZFSet.pair a.1 (graphEval hS hT hf a).1 ∈ f :=
  (Classical.choose_spec (hf.2 a.1 (ZFSet.mem_elems.mp a.2))).1

theorem graphEval_unique {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (a : ↥(ZFSet.elems S hS)) {w : ZFSet.{u}}
    (hw : ZFSet.pair a.1 w ∈ f) : w = (graphEval hS hT hf a).1 :=
  (Classical.choose_spec (hf.2 a.1 (ZFSet.mem_elems.mp a.2))).2 w hw

/-- The graph of a function, as a set of Kuratowski pairs. -/
noncomputable def graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) : ZFSet.{u} :=
  ZFSet.ofFinset ((ZFSet.elems S hS).attach.image (fun a => ZFSet.pair a.1 (g a).1))

theorem mem_graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) {z : ZFSet.{u}} :
    z ∈ graphOf hS hT g ↔ ∃ a : ↥(ZFSet.elems S hS), z = ZFSet.pair a.1 (g a).1 := by
  rw [graphOf, ZFSet.mem_ofFinset, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, Finset.mem_attach _ _, rfl⟩

theorem isFunc_graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) : ZFSet.IsFunc S T (graphOf hS hT g) := by
  constructor
  · intro z hz
    obtain ⟨a, rfl⟩ := (mem_graphOf hS hT g).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_elems.mp a.2, ZFSet.mem_elems.mp (g a).2⟩
  · intro z hz
    refine ⟨(g ⟨z, ZFSet.mem_elems.mpr hz⟩).1, ?_, ?_⟩
    · exact (mem_graphOf hS hT g).mpr ⟨⟨z, ZFSet.mem_elems.mpr hz⟩, rfl⟩
    · intro w hw
      obtain ⟨a, ha⟩ := (mem_graphOf hS hT g).mp hw
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp ha.symm
      have hae : a = ⟨z, ZFSet.mem_elems.mpr hz⟩ := Subtype.ext h1
      rw [hae] at h2
      exact h2.symm


theorem graphOf_graphEval {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) :
    graphOf hS hT (fun a => graphEval hS hT hf a) = f := by
  apply ZFSet.ext
  intro z
  rw [mem_graphOf]
  constructor
  · rintro ⟨a, rfl⟩
    exact graphEval_mem hS hT hf a
  · intro hz
    obtain ⟨a', ha', b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hz)
    refine ⟨⟨a', ZFSet.mem_elems.mpr ha'⟩, ?_⟩
    have hb_eq : b = (graphEval hS hT hf ⟨a', ZFSet.mem_elems.mpr ha'⟩).1 :=
      graphEval_unique hS hT hf ⟨a', ZFSet.mem_elems.mpr ha'⟩ hz
    rw [hb_eq]

theorem graphEval_graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) :
    (fun a => graphEval hS hT (isFunc_graphOf hS hT g) a) = g := by
  funext a
  apply Subtype.ext
  exact (graphEval_unique hS hT (isFunc_graphOf hS hT g) a
    ((mem_graphOf hS hT g).mpr ⟨a, rfl⟩)).symm

/-- **Function graphs are functions**: the elements of `funs S T` are in bijection with the functions
`elems S → elems T`. -/
noncomputable def funsEquivFun {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    ↥(ZFSet.elems (ZFSet.funs S T) (ZFSet.HF.funs hS hT)) ≃
      (↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) where
  toFun f := fun a => graphEval hS hT ((ZFSet.mem_funs).mp (ZFSet.mem_elems.mp f.2)) a
  invFun g := ⟨graphOf hS hT g,
    ZFSet.mem_elems.mpr ((ZFSet.mem_funs).mpr (isFunc_graphOf hS hT g))⟩
  left_inv f := by
    apply Subtype.ext
    exact graphOf_graphEval hS hT ((ZFSet.mem_funs).mp (ZFSet.mem_elems.mp f.2))
  right_inv g := graphEval_graphOf hS hT g

/-- **The exponential row**: `|T ^ S| = |T| ^ |S|`, and with `popcount` as cardinality,
`popcount (A (funs S T)) = popcount (A T) ^ popcount (A S)`. -/
theorem card_elems_funs {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    (ZFSet.elems (ZFSet.funs S T) (ZFSet.HF.funs hS hT)).card =
      (ZFSet.elems T hT).card ^ (ZFSet.elems S hS).card := by
  have hcoe : ∀ s : Finset ZFSet.{u}, Nat.card ↥s = s.card := by
    intro s
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have heq : Nat.card ↥(ZFSet.elems (ZFSet.funs S T) (ZFSet.HF.funs hS hT)) =
      Nat.card (↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) :=
    Nat.card_congr (funsEquivFun hS hT)
  rw [← hcoe, heq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_coe]

end Von