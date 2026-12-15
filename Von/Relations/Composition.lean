module

public import Mathlib.Tactic
public import Von.SetTheory.FunctionSpace

set_option autoImplicit false

/-!
# Composition of relations, and the category of hereditary function graphs

Mathlib's `ZFSet` layer provides `IsFunc`, `funs` and `map` but **no relational composition**.  This file
supplies it, because composition is where the set-theoretic and algebraic readings of a function meet: a
function graph is a relation, so composing functions ought to be composing relations.

* `Von.relComp f g` — the relation `{⟨a,c⟩ | ∃ b, ⟨a,b⟩ ∈ f ∧ ⟨b,c⟩ ∈ g}`, with witnesses drawn from the
  element sets, so the definition is typed and stays hereditarily finite.
* `Von.isFunc_relComp` — function graphs are **closed** under composition.
* `Von.graphEval_comp` — **evaluation commutes with composition**: the graph-to-function map
  (`Von.funsEquivFun`) is a functor.
* `Von.relComp_assoc` — composition is **associative**, giving the category laws.

The unit laws show the same one-sided typing as associativity: the inclusions `relComp id f ⊆ f` and
`relComp f id ⊆ f` need no hypotheses (the diagonal forces the middle element to equal its partner), while the
reverse inclusions need `f ⊆ S × T`, because an element of `f` must be exhibited as a pair whose components
are drawn from `elems`.

Associativity turned out to need fewer hypotheses than expected: only `f ⊆ S × T` and `g ⊆ T × U`, because
`relComp` draws its witnesses from `elems`, so a middle element has to be known to lie in `T` (resp. `U`)
before it can be exhibited on the other side of the equation.  The rightmost relation's typing is never
consulted.  That economy is the interesting part of the statement: the obstruction is not associativity of
the underlying existential but the *typing of witnesses*.
-/

@[expose] public section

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

/-- Composition of function graphs is associative — the category laws, in set-theoretic form. -/
theorem isFunc_relComp_assoc {S T U W : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (hU : ZFSet.HF U) (hW : ZFSet.HF W) {f g h : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (hg : ZFSet.IsFunc T U g) (hh : ZFSet.IsFunc U W h) :
    relComp hS hU hW (relComp hS hT hU f g) h =
      relComp hS hT hW f (relComp hT hU hW g h) :=
  relComp_assoc hS hT hU hW hf.1 hg.1

/-- The diagonal relation on `S` — the graph of the identity function. -/
noncomputable def idGraph {S : ZFSet.{u}} (hS : ZFSet.HF S) : ZFSet.{u} :=
  ZFSet.ofFinset ((ZFSet.elems S hS).attach.image (fun a => ZFSet.pair a.1 a.1))

theorem mem_idGraph {S : ZFSet.{u}} (hS : ZFSet.HF S) {z : ZFSet.{u}} :
    z ∈ idGraph hS ↔ ∃ a : ↥(ZFSet.elems S hS), z = ZFSet.pair a.1 a.1 := by
  rw [idGraph, ZFSet.mem_ofFinset, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, Finset.mem_attach _ _, rfl⟩

/-- The diagonal is a function graph. -/
theorem isFunc_idGraph {S : ZFSet.{u}} (hS : ZFSet.HF S) : ZFSet.IsFunc S S (idGraph hS) := by
  constructor
  · intro z hz
    obtain ⟨a, rfl⟩ := (mem_idGraph hS).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_elems.mp a.2, ZFSet.mem_elems.mp a.2⟩
  · intro z hz
    refine ⟨z, (mem_idGraph hS).mpr ⟨⟨z, ZFSet.mem_elems.mpr hz⟩, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨a, ha⟩ := (mem_idGraph hS).mp hw
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp ha
    exact h2.trans h1.symm

/-- **Left unit.**  `idGraph S` followed by `f` is `f`. -/
theorem relComp_idGraph_left {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : f ⊆ ZFSet.prod S T) : relComp hS hS hT (idGraph hS) f = f := by
  apply ZFSet.ext
  intro z
  rw [mem_relComp]
  constructor
  · rintro ⟨a, c, rfl, b, hb1, hb2⟩
    obtain ⟨a', ha'⟩ := (mem_idGraph hS).mp hb1
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp ha'
    have hb : b = a.1 := h2.trans h1.symm
    rw [hb] at hb2
    exact hb2
  · intro hz
    obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (hf hz)
    exact ⟨⟨a, ZFSet.mem_elems.mpr ha⟩, ⟨c, ZFSet.mem_elems.mpr hc⟩, rfl, a,
      (mem_idGraph hS).mpr ⟨⟨a, ZFSet.mem_elems.mpr ha⟩, rfl⟩, hz⟩

/-- **Right unit.**  `f` followed by `idGraph T` is `f`. -/
theorem relComp_idGraph_right {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : f ⊆ ZFSet.prod S T) : relComp hS hT hT f (idGraph hT) = f := by
  apply ZFSet.ext
  intro z
  rw [mem_relComp]
  constructor
  · rintro ⟨a, c, rfl, b, hb1, hb2⟩
    obtain ⟨a', ha'⟩ := (mem_idGraph hT).mp hb2
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp ha'
    have hc : c.1 = b := h2.trans h1.symm
    rw [← hc] at hb1
    exact hb1
  · intro hz
    obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (hf hz)
    exact ⟨⟨a, ZFSet.mem_elems.mpr ha⟩, ⟨c, ZFSet.mem_elems.mpr hc⟩, rfl, c, hz,
      (mem_idGraph hT).mpr ⟨⟨c, ZFSet.mem_elems.mpr hc⟩, rfl⟩⟩

/-- **An isomorphism is a bijection.**  If a function graph is invertible under `relComp` — with both
composites equal to the diagonal — then the function it encodes is bijective.  This is the extraction
direction of the iso ↔ bijection characterization; the converse needs the inverse to be *constructed* and is
recorded separately. -/
theorem bijective_of_relComp_eq_idGraph {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    {f g : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) (hg : ZFSet.IsFunc T S g)
    (h1 : relComp hS hT hS f g = idGraph hS) (h2 : relComp hT hS hT g f = idGraph hT) :
    Function.Bijective (graphEval hS hT hf) := by
  constructor
  · intro a₁ a₂ heq
    have key : ∀ a : ↥(ZFSet.elems S hS),
        ZFSet.pair (graphEval hS hT hf a).1 a.1 ∈ g := by
      intro a
      have hmem : ZFSet.pair a.1 a.1 ∈ relComp hS hT hS f g := by
        rw [h1]
        exact (mem_idGraph hS).mpr ⟨a, rfl⟩
      obtain ⟨a', c', heq', m, hm1, hm2⟩ := (mem_relComp hS hT hS).mp hmem
      obtain ⟨hleft, hright⟩ := ZFSet.pair_inj.mp heq'
      have ha' : a'.1 = a.1 := hleft.symm
      have hc' : c'.1 = a.1 := hright.symm
      rw [ha'] at hm1
      rw [hc'] at hm2
      have hm : m = (graphEval hS hT hf a).1 := graphEval_unique hS hT hf a hm1
      rwa [hm] at hm2
    set b : ZFSet.{u} := (graphEval hS hT hf a₁).1 with hb
    have hbT : b ∈ T := (graphEval hS hT hf a₁).2 |> ZFSet.mem_elems.mp
    have h1' : ZFSet.pair b a₁.1 ∈ g := key a₁
    have h2' : ZFSet.pair b a₂.1 ∈ g := by
      have hk := key a₂
      rwa [show (graphEval hS hT hf a₂).1 = b from (congrArg Subtype.val heq).symm] at hk
    have e1 : a₁.1 = (graphEval hT hS hg ⟨b, ZFSet.mem_elems.mpr hbT⟩).1 :=
      graphEval_unique hT hS hg ⟨b, ZFSet.mem_elems.mpr hbT⟩ h1'
    have e2 : a₂.1 = (graphEval hT hS hg ⟨b, ZFSet.mem_elems.mpr hbT⟩).1 :=
      graphEval_unique hT hS hg ⟨b, ZFSet.mem_elems.mpr hbT⟩ h2'
    exact Subtype.ext (e1.trans e2.symm)
  · intro c
    have hmem : ZFSet.pair c.1 c.1 ∈ relComp hT hS hT g f := by
      rw [h2]
      exact (mem_idGraph hT).mpr ⟨c, rfl⟩
    obtain ⟨a', c', heq', m, hm1, hm2⟩ := (mem_relComp hT hS hT).mp hmem
    obtain ⟨hleft, hright⟩ := ZFSet.pair_inj.mp heq'
    rw [hright.symm] at hm2
    have hmS : m ∈ S := (ZFSet.pair_mem_prod.mp (hg.1 hm1)).2
    refine ⟨⟨m, ZFSet.mem_elems.mpr hmS⟩, ?_⟩
    exact Subtype.ext (graphEval_unique hS hT hf ⟨m, ZFSet.mem_elems.mpr hmS⟩ hm2).symm

/-- The identity graph is a left unit for composition. -/
theorem isFunc_relComp_idGraph_left {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    {f : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) :
    relComp hS hS hT (idGraph hS) f = f :=
  relComp_idGraph_left hS hT hf.1

/-- The identity graph is a right unit for composition. -/
theorem isFunc_relComp_idGraph_right {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    {f : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) :
    relComp hS hT hT f (idGraph hT) = f :=
  relComp_idGraph_right hS hT hf.1

/-- The value a graph constructed from a function assigns. -/
theorem graphEval_isFunc_graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) (a : ↥(ZFSet.elems S hS)) :
    graphEval hS hT (isFunc_graphOf hS hT g) a = g a := by
  apply Subtype.ext
  exact (graphEval_unique hS hT (isFunc_graphOf hS hT g) a ((mem_graphOf hS hT g).mpr ⟨a, rfl⟩)).symm

/-- **A bijection is an isomorphism.**  The converse of `Von.bijective_of_relComp_eq_idGraph`: from a
bijective function graph, construct its inverse graph and check both composites are the identity graphs. -/
theorem exists_relComp_eq_idGraph_of_bijective {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    {f : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) (hb : Function.Bijective (graphEval hS hT hf)) :
    ∃ g : ZFSet.{u}, ZFSet.IsFunc T S g ∧ relComp hS hT hS f g = idGraph hS ∧
      relComp hT hS hT g f = idGraph hT := by
  set e : ↥(ZFSet.elems S hS) ≃ ↥(ZFSet.elems T hT) := Equiv.ofBijective _ hb with he
  have hee : ∀ a, (e a).1 = (graphEval hS hT hf a).1 := fun a => rfl
  refine ⟨graphOf hT hS e.symm, isFunc_graphOf hT hS e.symm, ?_, ?_⟩
  · apply ZFSet.ext
    intro z
    rw [mem_relComp]
    constructor
    · rintro ⟨a, c, rfl, m, hm1, hm2⟩
      obtain ⟨b, hbeq⟩ := (mem_graphOf hT hS e.symm).mp hm2
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hbeq
      have hmv : m = (graphEval hS hT hf a).1 := graphEval_unique hS hT hf a hm1
      have hbae : b = e a := Subtype.ext (by rw [← h1, hmv, hee])
      exact (mem_idGraph hS).mpr ⟨a, by rw [h2, hbae, e.symm_apply_apply]⟩
    · intro hz
      obtain ⟨a, ha⟩ := (mem_idGraph hS).mp hz
      refine ⟨a, a, ha, (e a).1, graphEval_mem hS hT hf a, ?_⟩
      exact (mem_graphOf hT hS e.symm).mpr ⟨e a, by rw [e.symm_apply_apply]⟩
  · apply ZFSet.ext
    intro z
    rw [mem_relComp]
    constructor
    · rintro ⟨c, c₂, rfl, m, hm1, hm2⟩
      obtain ⟨b, hbeq⟩ := (mem_graphOf hT hS e.symm).mp hm1
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hbeq
      have hmS : m ∈ S := (ZFSet.pair_mem_prod.mp (hf.1 hm2)).1
      have hmv : c₂.1 = (graphEval hS hT hf ⟨m, ZFSet.mem_elems.mpr hmS⟩).1 :=
        graphEval_unique hS hT hf ⟨m, ZFSet.mem_elems.mpr hmS⟩ hm2
      have hbm : (⟨m, ZFSet.mem_elems.mpr hmS⟩ : ↥(ZFSet.elems S hS)) = e.symm b := Subtype.ext h2
      have hgoal : c₂.1 = c.1 := by
        rw [hmv, ← hee]
        rw [show e ⟨m, ZFSet.mem_elems.mpr hmS⟩ = b from (congrArg e hbm).trans (e.apply_symm_apply b)]
        exact h1.symm
      exact (mem_idGraph hT).mpr ⟨c, by rw [hgoal]⟩
    · intro hz
      obtain ⟨c, hc⟩ := (mem_idGraph hT).mp hz
      refine ⟨c, c, hc, (e.symm c).1, ?_, ?_⟩
      · exact (mem_graphOf hT hS e.symm).mpr ⟨c, rfl⟩
      · have hmS : (e.symm c).1 ∈ S := (e.symm c).2 |> ZFSet.mem_elems.mp
        have hval : (graphEval hS hT hf ⟨(e.symm c).1, ZFSet.mem_elems.mpr hmS⟩).1 = c.1 := by
          rw [← hee, e.apply_symm_apply]
        exact hval ▸ graphEval_mem hS hT hf ⟨(e.symm c).1, ZFSet.mem_elems.mpr hmS⟩

/-- **The quantitative shadow**: isomorphic sets have equal cardinality. -/
theorem card_eq_of_relComp_eq_idGraph {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    {f g : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) (hg : ZFSet.IsFunc T S g)
    (h1 : relComp hS hT hS f g = idGraph hS) (h2 : relComp hT hS hT g f = idGraph hT) :
    (ZFSet.elems S hS).card = (ZFSet.elems T hT).card := by
  have hb := bijective_of_relComp_eq_idGraph hS hT hf hg h1 h2
  rw [← Fintype.card_coe (ZFSet.elems S hS), ← Fintype.card_coe (ZFSet.elems T hT)]
  exact Fintype.card_of_bijective hb

/-- **Isomorphism ↔ bijection, completed.**  A function graph is invertible under `relComp` (with both
composites equal to the diagonals) exactly when the function it encodes is bijective. -/
theorem relComp_invertible_iff_bijective {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    {f : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) :
    (∃ g : ZFSet.{u}, ZFSet.IsFunc T S g ∧ relComp hS hT hS f g = idGraph hS ∧
        relComp hT hS hT g f = idGraph hT) ↔
      Function.Bijective (graphEval hS hT hf) :=
  ⟨fun ⟨_, hg, h1, h2⟩ => bijective_of_relComp_eq_idGraph hS hT hf hg h1 h2,
    exists_relComp_eq_idGraph_of_bijective hS hT hf⟩

/-- **Left cancellation.**  A relation with a left inverse can be cancelled from a composition. -/
theorem relComp_cancel_left {S T U : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hU : ZFSet.HF U)
    {f f' g h : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) (hf' : ZFSet.IsFunc T S f')
    (hinv : relComp hT hS hT f' f = idGraph hT)
    (hg : g ⊆ ZFSet.prod T U) (hh : h ⊆ ZFSet.prod T U)
    (heq : relComp hS hT hU f g = relComp hS hT hU f h) : g = h := by
  calc g = relComp hT hT hU (idGraph hT) g := (relComp_idGraph_left hT hU hg).symm
    _ = relComp hT hT hU (relComp hT hS hT f' f) g := by rw [hinv]
    _ = relComp hT hS hU f' (relComp hS hT hU f g) := relComp_assoc hT hS hT hU hf'.1 hf.1
    _ = relComp hT hS hU f' (relComp hS hT hU f h) := by rw [heq]
    _ = relComp hT hT hU (relComp hT hS hT f' f) h := (relComp_assoc hT hS hT hU hf'.1 hf.1).symm
    _ = relComp hT hT hU (idGraph hT) h := by rw [hinv]
    _ = h := relComp_idGraph_left hT hU hh

/-- **The inverse is unique.**  If `g₁` and `g₂` are both inverse to `f`, they are equal — an immediate
consequence of cancellation, not a separate argument. -/
theorem relComp_inv_unique {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f g₁ g₂ : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (hg₁ : ZFSet.IsFunc T S g₁)
    (h1 : relComp hS hT hS f g₁ = idGraph hS) (h1' : relComp hT hS hT g₁ f = idGraph hT)
    (hg₂ : ZFSet.IsFunc T S g₂) (h2 : relComp hS hT hS f g₂ = idGraph hS) : g₁ = g₂ :=
  relComp_cancel_left hS hT hS hf hg₁ h1' hg₁.1 hg₂.1 (h1.trans h2.symm)

/-- `f` is an **isomorphism** of hereditary finite sets: invertible under `relComp`. -/
def IsIso {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (f : ZFSet.{u}) : Prop :=
  ∃ g : ZFSet.{u}, ZFSet.IsFunc T S g ∧ relComp hS hT hS f g = idGraph hS ∧
    relComp hT hS hT g f = idGraph hT

/-- `IsIso` is exactly bijectivity of the encoded function. -/
theorem isIso_iff_bijective {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) : IsIso hS hT f ↔ Function.Bijective (graphEval hS hT hf) :=
  relComp_invertible_iff_bijective hS hT hf

/-- The identity is an isomorphism. -/
theorem isIso_idGraph {S : ZFSet.{u}} (hS : ZFSet.HF S) : IsIso hS hS (idGraph hS) :=
  ⟨idGraph hS, isFunc_idGraph hS, relComp_idGraph_left hS hS (isFunc_idGraph hS).1,
    relComp_idGraph_right hS hS (isFunc_idGraph hS).1⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem IsIso.symm {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (h : IsIso hS hT f) : ∃ g, ZFSet.IsFunc T S g ∧ IsIso hT hS g := by
  obtain ⟨g, hg, h1, h2⟩ := h
  exact ⟨g, hg, ⟨f, hf, h2, h1⟩⟩

/-- **Isomorphisms compose** — the groupoid law.  The proof goes through the *bijection* characterization
rather than through associativity: `eval (relComp f g) = eval g ∘ eval f` (`Von.graphEval_comp`), and
bijections compose.  The algebraic route (rebracketing `(g' then f') then (f then g)`) is available but far
longer; this is the practical payoff of having established the iso ↔ bijection equivalence first. -/
theorem isIso_relComp {S T U : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hU : ZFSet.HF U)
    {f g : ZFSet.{u}} (hf : ZFSet.IsFunc S T f) (hg : ZFSet.IsFunc T U g)
    (hif : IsIso hS hT f) (hig : IsIso hT hU g) : IsIso hS hU (relComp hS hT hU f g) := by
  refine (isIso_iff_bijective hS hU (isFunc_relComp hS hT hU hf hg)).mpr ?_
  have hbf : Function.Bijective (graphEval hS hT hf) := (isIso_iff_bijective hS hT hf).mp hif
  have hbg : Function.Bijective (graphEval hT hU hg) := (isIso_iff_bijective hT hU hg).mp hig
  have hcomp : Function.Bijective
      (fun a : ↥(ZFSet.elems S hS) => graphEval hT hU hg (graphEval hS hT hf a)) := hbg.comp hbf
  convert hcomp using 2
  exact Subtype.ext (graphEval_comp hS hT hU hf hg _)

end Von
