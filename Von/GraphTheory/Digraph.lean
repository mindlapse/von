/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Mathlib.Order.WellFounded
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

@[expose] public section

/-!
# Finite directed graphs: predecessors, extensionality, height

The graph-theoretic vocabulary shared by the set-theory bridge (`Von.SetTheory.Membership`) and the
linear-algebra bridge (`Von.LinearAlgebra.WalkMatrix`).

## Main definitions

* `Von.preds E a` — the finset of vertices with an edge into `a`.
* `Von.Extensional E` — distinct vertices have distinct predecessor sets.
* `Von.height E hwf a` — the length of the longest edge chain ending at `a`.

## Main results

* `Von.mem_preds`, `Von.height_eq`, `Von.height_lt : E c a → height c < height a`.
-/

universe v

namespace Von

open Classical

variable {α : Type v} [Fintype α]

/-- The finset of vertices with an edge into `a`. -/
noncomputable def preds (E : α → α → Prop) (a : α) : Finset α :=
  Finset.univ.filter (fun c => E c a)

@[simp]
theorem mem_preds {E : α → α → Prop} {a c : α} : c ∈ preds E a ↔ E c a := by
  simp [preds]

/-- A relation is extensional when distinct vertices have distinct predecessor sets.  This is the
graph-theoretic counterpart of the axiom of extensionality. -/
def Extensional (E : α → α → Prop) : Prop := ∀ a b, (∀ c, E c a ↔ E c b) → a = b

/-- The height of a vertex: the length of the longest descending edge chain ending at it.  A
vertex with no predecessors has height `0`. -/
noncomputable def height {E : α → α → Prop} (hwf : WellFounded E) : α → ℕ :=
  WellFounded.fix hwf fun a rec =>
    (preds E a).attach.sup fun c => rec c.1 (mem_preds.mp c.2) + 1

theorem height_eq {E : α → α → Prop} (hwf : WellFounded E) (a : α) :
    height hwf a = (preds E a).attach.sup (fun c => height hwf c.1 + 1) := by
  rw [height, WellFounded.fix_eq]

theorem height_lt {E : α → α → Prop} {hwf : WellFounded E} {c a : α} (hc : E c a) :
    height hwf c < height hwf a := by
  have h1 : height hwf c + 1 ≤ height hwf a := by
    conv_rhs => rw [height_eq]
    exact Finset.le_sup (f := fun c => height hwf c.1 + 1)
      (Finset.mem_attach _ ⟨c, mem_preds.mpr hc⟩)
  omega

end Von
