/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.HF
public import Mathlib.SetTheory.Lists


universe u
set_option autoImplicit false

@[expose] public section

/-!
# A computable interpretation of Mathlib's ZFA prelists in `ZFSet`

Mathlib's `Mathlib/SetTheory/Lists.lean` carries a hereditarily finite universe with a *computable*
carrier: the inductive `Lists' α Bool` of ZFA prelists (atoms drawn from `α`), a setoid
`Lists.Equiv` of extensional equality with decidable instances, and `Finsets α := Quotient …`.  That
file contains no map into `ZFSet`, and this module supplies one.

The interpretation is **structural**, not well founded:

    A (atom a)   = f a
    A nil        = ∅
    A (cons' a l) = insert (A a) (A l)

so it involves no measure, no `WellFounded.fix` and no `Classical.choose`: every definition here is
computable.  (Measuring the recursion by `sizeOf`, which forces `WellFounded.fix`, is possible but
pointless; the structural recursion is the right description.)

## Main results

* `Lists'.toZFSet`, `Lists.toZFSet` — the interpretation.
* `Lists'.toZFSet_hf` — the image of hereditarily finite atoms is hereditarily finite.
* `Lists'.toZFSet_ofList` — a prelist built from a list interprets as the fold of insertions.
* `mem_foldr_insert` — membership in such a fold is membership of the list.
* `exists_lists_empty_of_hf` — **every hereditarily finite set is the interpretation of a prelist of
  `Lists PEmpty`**.

## What is *not* here

The interpretation is not yet shown to respect `Lists.Equiv`, so it does **not** descend to
`Finsets α`.  That statement needs an induction over a pair of prelists, because `Lists.Equiv` and
`Lists'.Subset` are *mutual* inductives whose constructors mention each other (`VON-C-000013`).
Consequently this module is about **prelists**, not about the quotient: it says that the class of
hereditarily finite sets is computably presentable, not that `Finsets ∅ ≃ {x // HF x}`.

The asymmetry is worth stating plainly: `Von.enc` is a *verified bijection* that does not compute,
and the map here is a *computable surjection* that is not (yet) a bijection.  Neither subsumes the
other.
-/

namespace Von

open Lists

variable {α : Type*}

/-- **The interpretation of a ZFA prelist as a material set.**  Structural recursion:
`cons' a l` is the set whose elements are those of `a` and of `l`. -/
def Lists'.toZFSet (f : α → ZFSet.{u}) : ∀ {b : Bool}, Lists' α b → ZFSet.{u}
  | _, Lists'.atom a => f a
  | _, Lists'.nil => ∅
  | _, Lists'.cons' a l => Insert.insert (toZFSet f a) (toZFSet f l)

/-- The interpretation of a ZFA list. -/
def Lists.toZFSet (f : α → ZFSet.{u}) (l : Lists α) : ZFSet.{u} :=
  Lists'.toZFSet f l.2

@[simp]
theorem Lists'.toZFSet_atom (f : α → ZFSet.{u}) (a : α) :
    Lists'.toZFSet f (Lists'.atom a) = f a := rfl

@[simp]
theorem Lists'.toZFSet_nil (f : α → ZFSet.{u}) :
    Lists'.toZFSet f (Lists'.nil : Lists' α true) = (∅ : ZFSet.{u}) := rfl

theorem Lists'.toZFSet_cons' (f : α → ZFSet.{u}) {b : Bool} (a : Lists' α b) (l : Lists' α true) :
    Lists'.toZFSet f (Lists'.cons' a l) =
      Insert.insert (Lists'.toZFSet f a) (Lists'.toZFSet f l) := rfl

/-- **The interpretation of a hereditarily finite prelist is hereditarily finite**, whenever the atoms
are.  Structural induction, with the three closure lemmas of `Von/SetTheory/HF.lean`. -/
theorem Lists'.toZFSet_hf (f : α → ZFSet.{u}) (hf : ∀ a, ZFSet.HF (f a)) :
    ∀ {b : Bool} (l : Lists' α b), ZFSet.HF (Lists'.toZFSet f l)
  | _, Lists'.atom a => hf a
  | _, Lists'.nil => ZFSet.hf_empty
  | _, Lists'.cons' a l => (toZFSet_hf f hf a).insert (toZFSet_hf f hf l)

/-- The same for `Lists`. -/
theorem Lists.toZFSet_hf (f : α → ZFSet.{u}) (hf : ∀ a, ZFSet.HF (f a)) (l : Lists α) :
    ZFSet.HF (Lists.toZFSet f l) :=
  Lists'.toZFSet_hf f hf l.2


/-- Folding insertions over a list of prelists builds the material set of the images. -/
theorem Lists'.toZFSet_ofList (f : α → ZFSet.{u}) (L : List (Lists α)) :
    Lists'.toZFSet f (Lists'.ofList L) =
      L.foldr (fun a s => Insert.insert (Lists.toZFSet f a) s) (∅ : ZFSet.{u}) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    show Lists'.toZFSet f (Lists'.cons' x.2 (Lists'.ofList L)) = _
    rw [Lists'.toZFSet_cons', ih, List.foldr_cons]
    rfl

/-- Membership in a folded chain of insertions, for an arbitrary insertion map. -/
theorem mem_foldr_insert {β : Type*} (f : β → ZFSet.{u}) (L : List β) (y : ZFSet.{u}) :
    y ∈ L.foldr (fun a s => Insert.insert (f a) s) (∅ : ZFSet.{u}) ↔ ∃ a ∈ L, f a = y := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.foldr_cons, ZFSet.mem_insert_iff, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact ⟨x, Or.inl rfl, h.symm⟩
      · exact ⟨a, Or.inr ha, h⟩
    · rintro ⟨a, rfl | ha, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨a, ha, h⟩

/-- **Every hereditarily finite set is the interpretation of a prelist of `Lists PEmpty`.**

So `Lists PEmpty` is a *computable* presentation of `ZFSet.HF`: the interpretation `toZFSet` is a
computable function — structural recursion, no `Classical.choose`, no well-founded recursion — from an
inductive type onto all hereditarily finite sets.  This is exactly what `Von.enc` is not: `enc` is a
verified bijection but a noncomputable one. -/
theorem exists_lists_empty_of_hf : ∀ x : ZFSet.{u}, ZFSet.HF x →
    ∃ l : Lists PEmpty.{u + 1}, Lists.toZFSet (f := PEmpty.elim) l = x := by
  intro x
  induction x using WellFounded.induction ZFSet.mem_wf with
  | h x ih =>
    intro hx
    choose g hg using fun p : ↥(ZFSet.elems x hx) =>
      ih p.1 (ZFSet.mem_elems.mp p.2) (hx.mem (ZFSet.mem_elems.mp p.2))
    refine ⟨⟨true, Lists'.ofList ((ZFSet.elems x hx).attach.toList.map g)⟩, ?_⟩
    show Lists'.toZFSet PEmpty.elim
      (Lists'.ofList ((ZFSet.elems x hx).attach.toList.map g)) = x
    rw [Lists'.toZFSet_ofList]
    apply ZFSet.ext
    intro y
    rw [List.foldr_map, mem_foldr_insert]
    constructor
    · rintro ⟨a, -, ha⟩
      rw [hg a] at ha
      rw [← ha]
      exact ZFSet.mem_elems.mp a.2
    · intro hy
      refine ⟨⟨y, ZFSet.mem_elems.mpr hy⟩, ?_, hg ⟨y, ZFSet.mem_elems.mpr hy⟩⟩
      rw [Finset.mem_toList]
      exact Finset.mem_attach _ _

/-- **The number of nodes of a prelist**, used as the recursion measure.  Defined by structural
recursion, so its unfolding equations are clean — unlike `sizeOf`, whose atoms `omega` refuses to
identify across differing instance arguments. -/
def Lists'.rankNat : ∀ {b : Bool}, Lists' α b → ℕ
  | _, Lists'.atom _ => 0
  | _, Lists'.nil => 0
  | _, Lists'.cons' a l => 1 + rankNat a + rankNat l

/-- The rank of a ZFA list. -/
def Lists.rankNat (l : Lists α) : ℕ := Lists'.rankNat l.2

theorem Lists.rankNat_mk (b : Bool) (l : Lists' α b) : Lists.rankNat ⟨b, l⟩ = Lists'.rankNat l := rfl

theorem rankNat_lt_of_mem_ofList : ∀ (L : List (Lists α)) {a : Lists α}, a ∈ L →
    Lists.rankNat a < Lists'.rankNat (Lists'.ofList L)
  | [], a, h => by simp at h
  | x :: L, a, h => by
    rcases List.mem_cons.mp h with heq | h'
    · rw [heq]
      show Lists'.rankNat x.2 < 1 + Lists'.rankNat x.2 + Lists'.rankNat (Lists'.ofList L)
      omega
    · have hlt := rankNat_lt_of_mem_ofList L h'
      show Lists.rankNat a < 1 + Lists'.rankNat x.2 + Lists'.rankNat (Lists'.ofList L)
      omega

/-- **An element of a prelist is strictly smaller than the prelist.** -/
theorem rankNat_lt_of_mem_toList {l : Lists' α true} {a : Lists α} (h : a ∈ l.toList) :
    Lists.rankNat a < Lists'.rankNat l := by
  rw [(Lists'.of_toList l).symm]
  exact rankNat_lt_of_mem_ofList l.toList h


/-! ### What blocks respect for `Lists.Equiv` (diagnosis, not a proof)

Attempting `induction hsub with ...` on a `Lists'.Subset` derivation fails outright:

    The `induction` tactic does not support the type `Lists'.Subset` because it is mutually inductive

and the same for `Lists.Equiv`.  Both are declared in a `mutual` block, so their recursors are mutual:
Lean will not generate a one-sided induction principle, and `induction` therefore refuses.  This is a
harder obstruction than the `sizeOf` bookkeeping recorded earlier, and it is the actual reason the
quotient map is missing.

The three available routes, none of them bounded:

1. **Use the mutual recursor by hand.**  `Lists'.Subset.rec` (or `recOn`) with a motive that
   simultaneously covers `Lists.Equiv`, i.e. prove both statements in one application of the mutual
   recursor with `Lists.rankNat` bounds threaded through the motive.  This is the route Mathlib's own
   `Equiv.trans` takes in spirit; its `sizeOf` induction exists precisely because it avoids the
   recursor.

2. **Prove the two statements as one induction on the *pair of derivations*** using `cases` plus an
   outer strong induction on `max (rankNat l₁) (rankNat l₂)`, rebuilding the missing inductive
   hypotheses by hand at each step.  Verbose but mechanical.

3. **Avoid `Equiv` entirely** by quotienting differently: define the map on `Finsets α` through
   `Quot.lift` with a *different* well-definedness proof — e.g. show that `toZFSet` is determined by
   an order-independent fold, or use `Lists.Equiv.antisymm_iff` and prove the two `Subset` inclusions
   by `cases`-recursion on the derivation with an explicit rank-decreasing recursion added by hand.

`rankNat` and `rankNat_lt_of_mem_toList` above are the measure lemmas any of these routes needs, and
they are proved: `rankNat` is defined by structural recursion so its unfolding equations are clean,
which is exactly what `sizeOf` failed to provide (two atoms for the same term, differing only in
instance arguments).  That part of the route was right; the "just needs a sizeOf induction" claim was
not.
-/


/-! ### Respect for `Lists.Equiv`, via `cases` and a rank bound

`induction` is refused on the mutual inductives, but `cases` is not.  Strong induction on a rank bound
supplies exactly the hypotheses that `cases` withholds: every recursive appeal goes to a strictly
smaller bound, which `ih` provides.

Note the shape of `Lists'.Subset.cons`:

    cons {a a' l l'} : Equiv a a' → a' ∈ l'.toList → Subset l l' → Subset (cons a l) l'

— the right index is *unchanged*, and a membership witness is carried instead.  Guessing the more
obvious `Subset (cons a l) (cons a' l')` costs an iteration. -/

variable (f : α → ZFSet.{u})

theorem Lists'.toZFSet_cons (a : Lists α) (l : Lists' α true) :
    Lists'.toZFSet f (Lists'.cons a l) =
      Insert.insert (Lists.toZFSet f a) (Lists'.toZFSet f l) := rfl

/-- **Membership in the interpretation**: exactly the interpretations of the prelist's elements. -/
theorem Lists'.mem_toZFSet {l : Lists' α true} {y : ZFSet.{u}} :
    y ∈ Lists'.toZFSet f l ↔ ∃ a ∈ l.toList, Lists.toZFSet f a = y := by
  conv_lhs => rw [← Lists'.of_toList l]
  rw [Lists'.toZFSet_ofList, mem_foldr_insert]

/-! ### Respect for `Lists.Equiv`

`induction` is refused on the mutual inductives, but `cases` is not, and strong induction on a rank
bound supplies the hypotheses that `cases` withholds.  The obstacle is that after `cases` on a mutual
inductive the constructor's implicit arguments are inaccessible — `rename_i` must be given exactly the
right number of names.  Probing with `trace_state` shows `Subset.cons` introduces **three**:
`a a' : Lists α` and `l : Lists' α true`, because the constructor's last index `l'` unifies with the
statement's own argument and so is not re-introduced.

With the names in hand the plan works: prove the elementwise characterisation of `Subset` first, then the
two halves of the equivalence statement. -/

variable (f : α → ZFSet.{u})

theorem Lists'.toList_cons (a : Lists α) (l : Lists' α true) :
    Lists'.toList (Lists'.cons a l) = a :: Lists'.toList l := rfl

theorem Lists'.rankNat_lt_cons (a : Lists α) (l : Lists' α true) :
    Lists'.rankNat l < Lists'.rankNat (Lists'.cons a l) := by
  show Lists'.rankNat l < 1 + Lists'.rankNat a.2 + Lists'.rankNat l
  omega

/-- **Elementwise characterisation of `Subset`**: every element of the left prelist is equivalent to
some element of the right one.  This is the statement that the `Subset.cons` case actually provides, and
stating it separately keeps every later proof from having to name an inaccessible constructor argument. -/
theorem subset_mem (k : ℕ) :
    ∀ (l₁ l₂ : Lists' α true), Lists'.rankNat l₁ ≤ k → Lists'.Subset l₁ l₂ →
      ∀ a ∈ Lists'.toList l₁, ∃ a' ∈ Lists'.toList l₂, Lists.Equiv a a' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l₁ l₂ hk h
    cases h with
    | nil => intro a ha; simp at ha
    | cons heq hmem hsub' =>
      rename_i a a' l
      intro b hb
      rw [Lists'.toList_cons] at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨a', hmem, heq⟩
      · refine ih _ ?_ l l₂ le_rfl hsub' b hb'
        have h1 := Lists'.rankNat_lt_cons a l
        omega

/-- Both halves at a rank bound.  The subset half at bound `k` is available to the equivalence half at the
same bound, which is exactly what `antisymm` needs. -/
theorem bridge (k : ℕ) :
    (∀ (l₁ l₂ : Lists' α true), max (Lists'.rankNat l₁) (Lists'.rankNat l₂) ≤ k →
        Lists'.Subset l₁ l₂ → Lists'.toZFSet f l₁ ⊆ Lists'.toZFSet f l₂) ∧
      (∀ (l₁ l₂ : Lists α), max (Lists.rankNat l₁) (Lists.rankNat l₂) ≤ k →
        Lists.Equiv l₁ l₂ → Lists.toZFSet f l₁ = Lists.toZFSet f l₂) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hE : ∀ (l₁ l₂ : Lists α), max (Lists.rankNat l₁) (Lists.rankNat l₂) < k →
        Lists.Equiv l₁ l₂ → Lists.toZFSet f l₁ = Lists.toZFSet f l₂ :=
      fun l₁ l₂ hlt h => (ih _ hlt).2 l₁ l₂ le_rfl h
    have hS' : ∀ (l₁ l₂ : Lists' α true), max (Lists'.rankNat l₁) (Lists'.rankNat l₂) ≤ k →
        Lists'.Subset l₁ l₂ → Lists'.toZFSet f l₁ ⊆ Lists'.toZFSet f l₂ := by
      intro l₁ l₂ hle hsub y hy
      obtain ⟨a, ha, rfl⟩ := (Lists'.mem_toZFSet f).mp hy
      obtain ⟨a', ha', heq⟩ :=
        subset_mem (max (Lists'.rankNat l₁) (Lists'.rankNat l₂)) l₁ l₂ (le_max_left _ _) hsub a ha
      have hlt : max (Lists.rankNat a) (Lists.rankNat a') < k := by
        have h1 : Lists.rankNat a < Lists'.rankNat l₁ := rankNat_lt_of_mem_toList ha
        have h2 : Lists.rankNat a' < Lists'.rankNat l₂ := rankNat_lt_of_mem_toList ha'
        simp only [Lists.rankNat] at h1 h2 ⊢
        omega
      rw [hE a a' hlt heq]
      exact (Lists'.mem_toZFSet f).mpr ⟨a', ha', rfl⟩
    refine ⟨hS', ?_⟩
    intro l₁ l₂ hle heq
    cases heq with
    | refl => rfl
    | antisymm h1 h2 =>
      apply ZFSet.ext
      intro y
      refine ⟨fun hy => hS' _ _ ?_ h1 hy, fun hy => hS' _ _ ?_ h2 hy⟩
      · simpa only [Lists.rankNat_mk] using hle
      · rw [Nat.max_comm]
        simpa only [Lists.rankNat_mk] using hle

/-- **The missing map: Mathlib's finite sets into `ZFSet`.**  `Finsets α` is a quotient of prelists by
`Lists.Equiv`; `bridge` is what makes the interpretation descend to it. -/
def Finsets.toZFSet (f : α → ZFSet.{u}) (s : Finsets α) : ZFSet.{u} :=
  Quot.lift (Lists.toZFSet f)
    (fun l₁ l₂ h => (bridge f (max (Lists.rankNat l₁) (Lists.rankNat l₂))).2 l₁ l₂ le_rfl h) s

@[simp]
theorem Finsets.toZFSet_mk (f : α → ZFSet.{u}) (l : Lists α) :
    Finsets.toZFSet f (Quot.mk _ l) = Lists.toZFSet f l := rfl

theorem Finsets.toZFSet_hf (f : α → ZFSet.{u}) (hf : ∀ a, ZFSet.HF (f a)) (s : Finsets α) :
    ZFSet.HF (Finsets.toZFSet f s) := by
  induction s using Quot.ind with
  | _ l => exact Lists.toZFSet_hf f hf l

/-- **Every hereditarily finite set is the interpretation of a finite set.**  With
`Finsets.toZFSet_hf` this says the map is a well-defined surjection of `Finsets` onto the hereditarily
finite sets.

Injectivity is **not** proved, and it cannot hold for an arbitrary `f`: `Lists.Equiv` is `refl` plus
`antisymm (Subset l₁ l₂) (Subset l₂ l₁)`, i.e. mutual elementwise containment, so `Finsets` is a genuine
finite-*set* type in which duplicates collapse (`[x, x]` and `[x]` are the *same* element) — but an
`atom a` is `Equiv` only to itself, so if `f a` happens to equal a set buildable without atoms, an atom
and a prelist land on the same image.  `Finsets.toZFSet_surjective_on_hf` is stated over `PEmpty`, where
no atoms exist, precisely to sidestep that. -/
theorem Finsets.toZFSet_surjective_on_hf (x : ZFSet.{u}) (hx : ZFSet.HF x) :
    ∃ s : Finsets PEmpty.{u + 1}, Finsets.toZFSet PEmpty.elim s = x := by
  obtain ⟨l, hl⟩ := exists_lists_empty_of_hf x hx
  exact ⟨Quot.mk _ l, by rw [Finsets.toZFSet_mk]; exact hl⟩


/-! ### The pure fragment: injectivity, and an equivalence

The results above give a well-defined map out of `Finsets α`.  On the *pure* fragment — `α = PEmpty`, so
no atoms — it is also injective, and the map is a bijection with the hereditarily finite sets.  This is
the precise sense in which `Lists` is a computable presentation of `HF`.

Two ideas make the proof work.  First, `subset_ofList`: a `Subset` derivation is *constructed* by
recursion on the element list, never destructed, so the mutual-inductive obstruction that blocks
`induction` on `Lists'.Subset` never arises.  Second, `PEmpty` has no atoms, so every `Lists' PEmpty b`
at `b = false` is uninhabited and `cases` closes it — that is what lets a `Sigma`-typed prelist be used
where a `true`-indexed one is required.  For general `α` no such statement holds: an `atom a` is `Equiv`
only to itself, so if `f a` coincides with a set buildable without atoms, an atom and a prelist collide.
-/

/-- **A `Subset` derivation from elementwise witnesses.**  Built by recursion on the list of elements,
which sidesteps the mutual-inductive obstruction entirely: the derivation is *constructed*, never
destructed. -/
theorem subset_ofList {l : Lists' α true} :
    ∀ (L : List (Lists α)),
      (∀ a ∈ L, ∃ a' ∈ l.toList, Lists.Equiv a a') → Lists'.Subset (Lists'.ofList L) l
  | [], _ => Lists'.Subset.nil
  | x :: L, h => by
    obtain ⟨x', hx', heq⟩ := h x (by simp)
    exact Lists'.Subset.cons heq hx' (subset_ofList L fun a ha => h a (by simp [ha]))

/-- The same, with the prelist presented by its own element list. -/
theorem subset_of_forall {l₁ l₂ : Lists' α true}
    (h : ∀ a ∈ Lists'.toList l₁, ∃ a' ∈ Lists'.toList l₂, Lists.Equiv a a') :
    Lists'.Subset l₁ l₂ :=
  (Lists'.of_toList l₁) ▸ subset_ofList (l := l₂) (Lists'.toList l₁) h


/-- **Injectivity on the pure fragment.**  Two prelists with the same image are equivalent.

`PEmpty` is what makes this work: with no atoms, every prelist is `true`-indexed, so `cases` on the
`Sigma` index closes the `false` branches outright rather than needing an atom-avoidance hypothesis.
The recursion is on `rankNat`, which strictly decreases on both sides at the elementwise step. -/
theorem inj_aux (k : ℕ) :
    ∀ (l₁ l₂ : Lists PEmpty.{u + 1}),
      Lists.rankNat l₁ + Lists.rankNat l₂ ≤ k →
      Lists.toZFSet PEmpty.elim l₁ = Lists.toZFSet PEmpty.elim l₂ → Lists.Equiv l₁ l₂ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l₁ l₂ hk hA
    obtain ⟨b₁, l₁'⟩ := l₁
    obtain ⟨b₂, l₂'⟩ := l₂
    cases b₁ with
    | false => cases l₁' with
      | atom a => exact a.elim
    | true =>
      cases b₂ with
      | false => cases l₂' with
        | atom a => exact a.elim
      | true =>
        -- the elementwise induction hypothesis, on `Sigma`-typed prelists
        have hih : ∀ (a a' : Lists PEmpty.{u + 1}), Lists.rankNat a + Lists.rankNat a' < k →
            Lists.toZFSet PEmpty.elim a = Lists.toZFSet PEmpty.elim a' → Lists.Equiv a a' :=
          fun a a' hlt h => ih _ hlt a a' le_rfl h
        -- one direction, from a rank decrease at each element
        have step : ∀ (p q : Lists' PEmpty.{u + 1} true),
            Lists'.rankNat p + Lists'.rankNat q ≤ k →
            Lists'.toZFSet PEmpty.elim p = Lists'.toZFSet PEmpty.elim q → Lists'.Subset p q := by
          intro p q hpqk hpq
          refine subset_of_forall (fun a ha => ?_)
          have hmem : Lists.toZFSet PEmpty.elim a ∈ Lists'.toZFSet PEmpty.elim p :=
            (Lists'.mem_toZFSet PEmpty.elim).mpr ⟨a, ha, rfl⟩
          rw [hpq] at hmem
          obtain ⟨a', ha', hEq⟩ := (Lists'.mem_toZFSet PEmpty.elim).mp hmem
          refine ⟨a', ha', hih a a' ?_ hEq.symm⟩
          show Lists'.rankNat a.2 + Lists'.rankNat a'.2 < k
          have h1 : Lists'.rankNat a.2 < Lists'.rankNat p := rankNat_lt_of_mem_toList ha
          have h2 : Lists'.rankNat a'.2 < Lists'.rankNat q := rankNat_lt_of_mem_toList ha'
          have hk' : Lists'.rankNat p + Lists'.rankNat q ≤ k := hpqk
          omega
        have hk' : Lists'.rankNat l₁' + Lists'.rankNat l₂' ≤ k := hk
        refine Lists.Equiv.antisymm (step l₁' l₂' hk' hA) (step l₂' l₁' ?_ hA.symm)
        omega


/-- The interpretation is injective on `Finsets PEmpty`: `Finsets` is the quotient by mutual containment,
so injectivity is exactly `inj_aux` transported through `Quot.sound`. -/
theorem finsets_injective_pe :
    Function.Injective fun s : Finsets PEmpty.{u + 1} => Finsets.toZFSet PEmpty.elim s := by
  intro s₁ s₂ h
  induction s₁ using Quot.ind with
  | _ l₁ =>
    induction s₂ using Quot.ind with
    | _ l₂ =>
      simp only [Finsets.toZFSet_mk] at h
      exact Quot.sound (inj_aux _ l₁ l₂ le_rfl h)

/-- **The pure hereditarily finite sets, computably.**  `Finsets PEmpty` — Mathlib's quotient of
prelists, with decidable equality — is in bijection with the hereditarily finite sets of `ZFSet`.

Together with `Finsets.toZFSet_surjective_on_hf` and `inj_aux`, this is the precise content of "`Lists`
is a computable presentation of `HF`": not merely that every HF set has a code, but that the codes
modulo extensional equality are exactly the HF sets.  Atoms are what obstruct the corresponding
statement for general `α`. -/
noncomputable def finsetsEquivHF :
    Finsets PEmpty.{u + 1} ≃ {x : ZFSet.{u} // ZFSet.HF x} where
  toFun s :=
    ⟨Finsets.toZFSet PEmpty.elim s,
      Finsets.toZFSet_hf PEmpty.elim (fun a => PEmpty.elim a) s⟩
  invFun x := Classical.choose (Finsets.toZFSet_surjective_on_hf x.1 x.2)
  left_inv s := by
    apply finsets_injective_pe
    exact Classical.choose_spec (Finsets.toZFSet_surjective_on_hf
      (Finsets.toZFSet PEmpty.elim s) (Finsets.toZFSet_hf PEmpty.elim (fun a => PEmpty.elim a) s))
  right_inv x := by
    apply Subtype.ext
    exact Classical.choose_spec (Finsets.toZFSet_surjective_on_hf x.1 x.2)

end Von
