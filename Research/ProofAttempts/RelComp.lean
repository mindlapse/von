import Mathlib.Tactic
import Von.SetTheory.FunctionSpace

/-!
# Relations as function graphs, and composition

Mathlib's `ZFSet` layer has `IsFunc`, `funs` and `map` but no relational composition, so the category
structure of hereditary sets has to be built.  This file defines the composition of two relations —
`{⟨a,c⟩ | ∃ b, ⟨a,b⟩ ∈ f ∧ ⟨b,c⟩ ∈ g}` — and proves:

* `IsFunc.comp` : function graphs are closed under composition;
* `graphEval_comp` : evaluation commutes with composition (the functor from graphs to functions preserves it);
* `relComp_assoc` : composition is associative, so function graphs form a category.

Together these say `funs` is not merely a set of subsets but an *operation-closed* family, which is the
level-3 statement the programme was missing.
-/

open ZFSet Classical
universe u

namespace Von

/-- Relational composition: `z ∈ relComp f g` iff `z = ⟨a, c⟩` with `a ∈ S`, `c ∈ U` and some `b` with
`⟨a,b⟩ ∈ f`, `⟨b,c⟩ ∈ g`.  The `b` is existentially quantified — nothing is assumed about totality. -/
noncomputable def relComp {S T U : ZFSet.{u}} (hS : ZFSet.HF S) (_hT : ZFSet.HF T) (hU : ZFSet.HF U)
    (f g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.ofFinset ((((ZFSet.elems S hS).attach.product (ZFSet.elems U hU).attach).filter
    (fun q => ∃ b : ZFSet.{u}, ZFSet.pair q.1.1 b ∈ f ∧ ZFSet.pair b q.2.1 ∈ g)).image
      (fun q => ZFSet.pair q.1.1 q.2.1))

theorem mem_relComp {S T U : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hU : ZFSet.HF U)
    {f g z : ZFSet.{u}} :
    z ∈ relComp hS hT hU f g ↔
      ∃ a : ↥(ZFSet.elems S hS), ∃ c : ↥(ZFSet.elems U hU),
        z = ZFSet.pair a.1 c.1 ∧ ∃ b : ZFSet.{u}, ZFSet.pair a.1 b ∈ f ∧ ZFSet.pair b c.1 ∈ g := by
  rw [relComp, ZFSet.mem_ofFinset, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Finset.mem_filter] at hq
    exact ⟨q.1, q.2, rfl, hq.2⟩
  · rintro ⟨a, c, rfl, b, h1, h2⟩
    refine ⟨(a, c), ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, b, h1, h2⟩

/-- **Function graphs are closed under composition.** -/
theorem isFunc_relComp {S T U : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hU : ZFSet.HF U)
    {f g : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) (hg : ZFSet.IsFunc T U g) :
    ZFSet.IsFunc S U (relComp hS hT hU f g) := by
  constructor
  · intro z hz
    obtain ⟨a, c, rfl, -, -, -⟩ := (mem_relComp hS hT hU).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_elems.mp a.2, ZFSet.mem_elems.mp c.2⟩
  · intro a ha
    set a' : ↥(ZFSet.elems S hS) := ⟨a, ZFSet.mem_elems.mpr ha⟩ with ha'
    set b : ZFSet.{u} := (graphEval hS hT hf a').1 with hb
    have hbT : b ∈ T := (graphEval hS hT hf a').2 |> ZFSet.mem_elems.mp
    set c : ZFSet.{u} := (graphEval hT hU hg ⟨b, ZFSet.mem_elems.mpr hbT⟩).1 with hc
    have hcU : c ∈ U := (graphEval hT hU hg ⟨b, ZFSet.mem_elems.mpr hbT⟩).2 |> ZFSet.mem_elems.mp
    refine ⟨c, ?_, ?_⟩
    · exact (mem_relComp hS hT hU).mpr
        ⟨a', ⟨c, ZFSet.mem_elems.mpr hcU⟩, rfl, b, graphEval_mem hS hT hf a',
          graphEval_mem hT hU hg ⟨b, ZFSet.mem_elems.mpr hbT⟩⟩
    · intro c' hc'
      obtain ⟨a₂, c₂, heq, b₂, h1, h2⟩ := (mem_relComp hS hT hU).mp hc'
      obtain ⟨rfl, hc'eq⟩ := ZFSet.pair_inj.mp heq.symm
      have hb₂ : b₂ = b := graphEval_unique hS hT hf a' h1
      rw [hb₂, hc'eq] at h2
      exact graphEval_unique hT hU hg ⟨b, ZFSet.mem_elems.mpr hbT⟩ h2

/-- **Evaluation commutes with composition**: the graph-to-function map is a functor. -/
theorem graphEval_comp {S T U : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hU : ZFSet.HF U)
    {f g : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) (hg : ZFSet.IsFunc T U g)
    (a : ↥(ZFSet.elems S hS)) :
    (graphEval hS hU (isFunc_relComp hS hT hU hf hg) a).1 =
      (graphEval hT hU hg ⟨(graphEval hS hT hf a).1,
        ZFSet.mem_elems.mpr ((graphEval hS hT hf a).2 |> ZFSet.mem_elems.mp)⟩).1 := by
  symm
  refine graphEval_unique hS hU (isFunc_relComp hS hT hU hf hg) a ?_
  have hbT : (graphEval hS hT hf a).1 ∈ T := (graphEval hS hT hf a).2 |> ZFSet.mem_elems.mp
  refine (mem_relComp hS hT hU).mpr
    ⟨a, ⟨(graphEval hT hU hg ⟨(graphEval hS hT hf a).1, ZFSet.mem_elems.mpr hbT⟩).1, ?_⟩, rfl,
      (graphEval hS hT hf a).1, graphEval_mem hS hT hf a, ?_⟩
  · exact ZFSet.mem_elems.mpr
      ((graphEval hT hU hg ⟨_, ZFSet.mem_elems.mpr hbT⟩).2 |> ZFSet.mem_elems.mp)
  · exact graphEval_mem hT hU hg ⟨_, ZFSet.mem_elems.mpr hbT⟩

/-- **Composition is associative** for relations inside the relevant products — and, as the hypotheses show,
*only the first two* inclusions are needed.  `f ⊆ S × T` supplies `b ∈ T` when a middle element found on the
right of the equation must be exhibited as a witness drawn from `elems T`; `g ⊆ T × U` supplies `u ∈ U` for
the same reason.  The third inclusion `h ⊆ U × W` is never used: the rightmost relation is only ever consulted
through elements already known to be in `W`.  Recording this because the naive expectation is that all three
relations need typing, and hypothesis minimization is only convincing when the unused ones are deleted. -/
theorem relComp_assoc {S T U W : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hU : ZFSet.HF U)
    (hW : ZFSet.HF W) {f g h : ZFSet.{u}}
    (hf : f ⊆ ZFSet.prod S T) (hg : g ⊆ ZFSet.prod T U) :
    relComp hS hU hW (relComp hS hT hU f g) h =
      relComp hS hT hW f (relComp hT hU hW g h) := by
  apply ZFSet.ext
  intro z
  rw [mem_relComp, mem_relComp]
  constructor
  · rintro ⟨a, w, rfl, u, hu1, hu2⟩
    obtain ⟨a', c', heq, b, hb1, hb2⟩ := (mem_relComp hS hT hU).mp hu1
    obtain ⟨ha, hu⟩ := ZFSet.pair_inj.mp heq
    rw [hu] at hu2
    rw [← ha] at hb1
    have hbT : b ∈ T := (ZFSet.pair_mem_prod.mp (hf hb1)).2
    exact ⟨a, w, rfl, b, hb1, (mem_relComp hT hU hW).mpr
      ⟨⟨b, ZFSet.mem_elems.mpr hbT⟩, w, rfl, c'.1, hb2, hu2⟩⟩
  · rintro ⟨a, w, rfl, b, hb1, hb2⟩
    obtain ⟨t', c', heq, u, hug, huh⟩ := (mem_relComp hT hU hW).mp hb2
    obtain ⟨hb, hw⟩ := ZFSet.pair_inj.mp heq
    rw [← hb] at hug
    rw [← hw] at huh
    have huU : u ∈ U := (ZFSet.pair_mem_prod.mp (hg hug)).2
    exact ⟨a, w, rfl, u, (mem_relComp hS hT hU).mpr
      ⟨a, ⟨u, ZFSet.mem_elems.mpr huU⟩, rfl, b, hb1, hug⟩, huh⟩

end Von