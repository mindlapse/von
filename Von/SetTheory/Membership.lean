/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.HF
public import Von.SetTheory.TransitiveClosure
public import Von.GraphTheory.Digraph
public import Mathlib.Logic.Relation

set_option autoImplicit false

@[expose] public section

/-!
# Membership graphs and the Mostowski collapse

This file establishes the central bridge of the Von set-theory horizon: the correspondence
between hereditarily finite material sets and finite rooted directed graphs.

A finite directed graph on a vertex type `α` is *extensional* when distinct vertices have distinct
sets of predecessors (`Von.Extensional`), and is *well founded* when the edge relation admits no
infinite descending chain.  The **Mostowski collapse** of such a graph sends a vertex `a` to the
material set of collapses of its predecessors:

`collapse a = {collapse c | c → a}`.

## Main results

* `Von.mem_collapse : y ∈ collapse a ↔ ∃ c, c → a ∧ collapse c = y`
* `Von.collapse_injective` — for extensional well founded graphs the collapse is injective.
* `Von.collapse_memGraph` — the collapse of the membership graph of a hereditarily finite set `x`
  is `x` itself.  Together with injectivity this is the finite Mostowski collapse theorem: the
  hereditarily finite sets are exactly the collapses of finite extensional well founded rooted
  graphs, and the collapse is a bijection on isomorphism classes.
-/

universe u v

namespace Von

open Classical

variable {α : Type v} [Fintype α]

/-! ### The Mostowski collapse -/

variable {E : α → α → Prop}

/-- The Mostowski collapse of a well founded directed graph: a vertex is sent to the material set
of the collapses of its predecessors. -/
noncomputable def collapse (hwf : WellFounded E) : α → ZFSet.{u} :=
  WellFounded.fix hwf fun a rec =>
    ZFSet.ofFinset ((preds E a).attach.image fun c => rec c.1 (mem_preds.mp c.2))

theorem collapse_eq (hwf : WellFounded E) (a : α) :
    collapse hwf a = ZFSet.ofFinset ((preds E a).attach.image fun c => collapse hwf c.1) := by
  rw [collapse, WellFounded.fix_eq]

/-- Membership in the collapse: the elements of `collapse a` are exactly the collapses of the
predecessors of `a`. -/
theorem mem_collapse {hwf : WellFounded E} {a : α} {y : ZFSet.{u}} :
    y ∈ collapse hwf a ↔ ∃ c, E c a ∧ collapse hwf c = y := by
  rw [collapse_eq, ZFSet.mem_ofFinset, Finset.mem_image]
  constructor
  · rintro ⟨c, -, hc⟩
    exact ⟨c.1, mem_preds.mp c.2, hc⟩
  · rintro ⟨c, hc, hceq⟩
    exact ⟨⟨c, mem_preds.mpr hc⟩, Finset.mem_attach _ _, hceq⟩

/-! ### Injectivity of the collapse -/

/-- **Finite Mostowski collapse, injectivity.**  For an extensional well founded graph, the
collapse map is injective: the material set of a vertex determines the vertex. -/
theorem collapse_injective (hext : Extensional E) (hwf : WellFounded E) :
    Function.Injective (collapse (E := E) hwf) := by
  have key : ∀ (n : ℕ) (a b : α), height hwf a + height hwf b = n →
      collapse hwf a = collapse hwf b → a = b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hn hab
      apply hext
      intro c
      constructor
      · intro hca
        have hmem : collapse hwf c ∈ collapse hwf a := mem_collapse.mpr ⟨c, hca, rfl⟩
        rw [hab] at hmem
        obtain ⟨c', hc'b, hc'eq⟩ := mem_collapse.mp hmem
        have hlt : height hwf c' + height hwf c < n := by
          have h1 := height_lt (hwf := hwf) hc'b
          have h2 := height_lt (hwf := hwf) hca
          omega
        have : c' = c := ih _ hlt c' c rfl hc'eq
        rw [this] at hc'b
        exact hc'b
      · intro hcb
        have hmem : collapse hwf c ∈ collapse hwf b := mem_collapse.mpr ⟨c, hcb, rfl⟩
        rw [← hab] at hmem
        obtain ⟨c', hc'a, hc'eq⟩ := mem_collapse.mp hmem
        have hlt : height hwf c' + height hwf c < n := by
          have h1 := height_lt (hwf := hwf) hc'a
          have h2 := height_lt (hwf := hwf) hcb
          omega
        have : c' = c := ih _ hlt c' c rfl hc'eq
        rw [this] at hc'a
        exact hc'a
  intro a b hab
  exact key _ a b rfl hab

/-! ### Round trip: sets from membership graphs -/

section MemGraph

variable (x : ZFSet.{u}) (h : ZFSet.HF x)

/-- The vertex set of the membership graph of a hereditarily finite set: the witnessing finite
transitive set. -/
abbrev memVerts : Type (u + 1) := {v : ZFSet.{u} // v ∈ Classical.choose h}

noncomputable instance : Fintype (memVerts x h) := (Finset.finite_toSet _).fintype

/-- The membership graph of a hereditarily finite set. -/
def memGraph : memVerts x h → memVerts x h → Prop := fun a b => (a : ZFSet.{u}) ∈ (b : ZFSet.{u})

theorem memGraph_wf : WellFounded (memGraph x h) :=
  ZFSet.mem_wf.onFun (f := Subtype.val)

theorem mem_choose_memVerts {y : ZFSet.{u}} (hy : y ∈ (x : ZFSet.{u})) :
    y ∈ Classical.choose h :=
  (Classical.choose_spec h).2 x (Classical.choose_spec h).1 y hy

theorem mem_choose_of_mem {v : ZFSet.{u}} (hv : v ∈ Classical.choose h) {y : ZFSet.{u}}
    (hy : y ∈ v) : y ∈ Classical.choose h :=
  (Classical.choose_spec h).2 v hv y hy

def memGraph_root : memVerts x h := ⟨x, (Classical.choose_spec h).1⟩

/-- The collapse of the membership graph of a hereditarily finite set is that set.  This is the
finite Mostowski collapse theorem. -/
theorem collapse_memGraph : collapse (memGraph_wf x h) (memGraph_root x h) = x := by
  have key : ∀ v : memVerts x h, collapse (memGraph_wf x h) v = (v : ZFSet.{u}) := by
    intro v
    induction v using WellFounded.induction (memGraph_wf x h) with
    | h v ih =>
      apply ZFSet.ext
      intro y
      rw [mem_collapse]
      constructor
      · rintro ⟨c, hc, hceq⟩
        rw [ih c hc] at hceq
        rw [← hceq]
        exact hc
      · intro hy
        refine ⟨⟨y, mem_choose_of_mem x h v.2 hy⟩, hy, ?_⟩
        exact ih ⟨y, mem_choose_of_mem x h v.2 hy⟩ hy
  exact key _

/-! ### Accessibility and the transitive closure of a collapse -/

/-- Every vertex is reachable from the root by a path that descends the edge relation, i.e. the
whole graph lies in the "transitive closure" of the root.  This is the hypothesis that rules out
unreachable junk, and it is exactly what the isomorphism statement needs. -/
def Accessible (E : α → α → Prop) (r : α) : Prop :=
  ∀ v, Relation.ReflTransGen (fun a b => E b a) r v

section Accessible

variable {E : α → α → Prop} {r : α}

/-- Collapses of vertices are hereditarily finite. -/
theorem hf_collapse {hwf : WellFounded E} (a : α) : ZFSet.HF (collapse hwf a) := by
  induction a using WellFounded.induction hwf with
  | h a ih =>
    rw [collapse_eq]
    exact ZFSet.HF.ofFinset (fun y hy => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
      exact ih c.1 (mem_preds.mp c.2))

/-- Accessibility puts every vertex's collapse inside the transitive closure of the root's. -/
theorem collapse_mem_tc (hwf : WellFounded E) (hacc : Accessible E r) (a : α) :
    collapse hwf a ∈ ZFSet.tc (collapse hwf r) (hf_collapse (hwf := hwf) (E := E) r) := by
  have hr : Relation.ReflTransGen (fun a b => E b a) r a := hacc a
  induction hr with
  | refl => exact ZFSet.self_mem_tc _
  | tail _ hstep ih =>
    exact ZFSet.tc_closed _ ih (mem_collapse.mpr ⟨_, hstep, rfl⟩)

/-- Every member of the transitive closure of the root's collapse is itself the collapse of a
vertex.  This direction needs no accessibility: it is the surjectivity of the collapse onto the
transitive closure. -/
theorem exists_collapse_eq (hwf : WellFounded E) {y : ZFSet.{u}}
    (hy : y ∈ ZFSet.tc (collapse hwf r) (hf_collapse (hwf := hwf) (E := E) r)) :
    ∃ a : α, collapse hwf a = y := by
  have hr : ZFSet.Reach (collapse hwf r) y := ZFSet.mem_tc.mp hy
  clear hy
  induction hr with
  | refl => exact ⟨r, rfl⟩
  | step _ hmem ih =>
    obtain ⟨b, hb⟩ := ih
    rw [← hb] at hmem
    obtain ⟨a, -, hay⟩ := mem_collapse.mp hmem
    exact ⟨a, hay⟩

end Accessible

/-! ### Rooted isomorphism -/

section RootedIso

variable {β : Type v} [Fintype β]

/-- Two rooted directed graphs are *rooted-isomorphic* when a bijection of vertex types carries the
root to the root and preserves the edge relation. -/
def RootedIso {α : Type v} [Fintype α] {β : Type v} [Fintype β]
    (E₁ : α → α → Prop) (r₁ : α) (E₂ : β → β → Prop) (r₂ : β) : Prop :=
  ∃ e : α ≃ β, e r₁ = r₂ ∧ ∀ a b, E₁ a b ↔ E₂ (e a) (e b)

/-- For an extensional graph, membership of a vertex's collapse is exactly the edge relation. -/
theorem collapse_mem_iff {hwf : WellFounded E} (hext : Extensional E) {a b : α} :
    collapse hwf a ∈ collapse hwf b ↔ E a b := by
  constructor
  · intro h
    obtain ⟨c, hc, hce⟩ := mem_collapse.mp h
    rwa [collapse_injective hext hwf hce] at hc
  · intro h
    exact mem_collapse.mpr ⟨a, h, rfl⟩

/-- **The collapse is invariant under rooted isomorphism.** -/
theorem collapse_eq_of_rootedIso {E₁ : α → α → Prop} {E₂ : β → β → Prop} {r₁ : α} {r₂ : β}
    (hwf₁ : WellFounded E₁) (hwf₂ : WellFounded E₂) (hiso : RootedIso E₁ r₁ E₂ r₂) :
    collapse hwf₁ r₁ = collapse hwf₂ r₂ := by
  obtain ⟨e, hroot, hedge⟩ := hiso
  have key : ∀ a : α, collapse hwf₁ a = collapse hwf₂ (e a) := by
    intro a
    induction a using WellFounded.induction hwf₁ with
    | h a ih =>
      apply ZFSet.ext
      intro y
      rw [mem_collapse, mem_collapse]
      constructor
      · rintro ⟨c, hc, hcy⟩
        refine ⟨e c, (hedge c a).mp hc, ?_⟩
        rw [← hcy, ih c hc]
      · rintro ⟨b, hb, hby⟩
        have hsb : E₁ (e.symm b) a := (hedge _ _).mpr (by rwa [Equiv.apply_symm_apply])
        refine ⟨e.symm b, hsb, ?_⟩
        rw [ih (e.symm b) hsb, Equiv.apply_symm_apply, hby]
  rw [← hroot]
  exact key r₁

/-- **Finite Mostowski, rooted-isomorphism form.**  For extensional well founded graphs in which
every vertex is reachable from the root, two rooted graphs have the same collapse at the root if and
only if they are rooted-isomorphic. -/
theorem rootedIso_iff_collapse_eq {E₁ : α → α → Prop} {E₂ : β → β → Prop} {r₁ : α} {r₂ : β}
    (hext₁ : Extensional E₁) (hext₂ : Extensional E₂)
    (hwf₁ : WellFounded E₁) (hwf₂ : WellFounded E₂)
    (hacc₁ : Accessible E₁ r₁) (hacc₂ : Accessible E₂ r₂) :
    collapse hwf₁ r₁ = collapse hwf₂ r₂ ↔ RootedIso E₁ r₁ E₂ r₂ := by
  refine ⟨fun hc => ?_, fun hiso => collapse_eq_of_rootedIso hwf₁ hwf₂ hiso⟩
  -- every collapse value in one graph is attained in the other
  have himg₁ : ∀ a : α, ∃ b : β, collapse hwf₂ b = collapse hwf₁ a := by
    intro a
    refine exists_collapse_eq (E := E₂) (r := r₂) hwf₂ ?_
    rw [ZFSet.mem_tc, ← hc]
    exact ZFSet.mem_tc.mp (collapse_mem_tc hwf₁ hacc₁ a)
  have himg₂ : ∀ b : β, ∃ a : α, collapse hwf₁ a = collapse hwf₂ b := by
    intro b
    refine exists_collapse_eq (E := E₁) (r := r₁) hwf₁ ?_
    rw [ZFSet.mem_tc, hc]
    exact ZFSet.mem_tc.mp (collapse_mem_tc hwf₂ hacc₂ b)
  let e : α → β := fun a => (himg₁ a).choose
  have he : ∀ a, collapse hwf₂ (e a) = collapse hwf₁ a := fun a => (himg₁ a).choose_spec
  let e' : β → α := fun b => (himg₂ b).choose
  have he' : ∀ b, collapse hwf₁ (e' b) = collapse hwf₂ b := fun b => (himg₂ b).choose_spec
  have hinj₁ : Function.Injective (collapse (E := E₁) hwf₁) := collapse_injective hext₁ hwf₁
  have hinj₂ : Function.Injective (collapse (E := E₂) hwf₂) := collapse_injective hext₂ hwf₂
  have hleft : ∀ a, e' (e a) = a := by
    intro a
    refine hinj₁ ?_
    rw [he' (e a), he a]
  have hright : ∀ b, e (e' b) = b := by
    intro b
    refine hinj₂ ?_
    rw [he (e' b), he' b]
  let eqv : α ≃ β := { toFun := e, invFun := e', left_inv := hleft, right_inv := hright }
  have hroot : eqv r₁ = r₂ := by
    refine hinj₂ ?_
    show collapse hwf₂ (e r₁) = collapse hwf₂ r₂
    rw [he r₁, hc]
  refine ⟨eqv, hroot, fun a b => ?_⟩
  show E₁ a b ↔ E₂ (e a) (e b)
  rw [← collapse_mem_iff (hwf := hwf₁) hext₁, ← collapse_mem_iff (hwf := hwf₂) hext₂, he a, he b]

end RootedIso

end MemGraph

end Von
