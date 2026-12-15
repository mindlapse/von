module

public import Mathlib


universe u
set_option autoImplicit false

/-!
# Rebuilding a pre-set tree: replacing a subterm by one insertion

`Von.rebuild a b t` replaces every subterm of `t` that is **structurally equal** to `b` by `insert a b`.  This is the move the
experimental workspace performs on interned trees (`node == target`), and it is the operation needed to state connectivity
questions about classes of hereditarily finite sets: "add `a` as a member of `b`, rebuild every ancestor".

Two things are worth recording about *why this lives on `PSet`*:

* `ZFSet` does not expose its element index type or function, so "rebuild every child" has no recursive form there;
* `ZFSet.image` requires a `ZFSet.Definable₁` witness, a **`Type`**, which a noncomputable recursion cannot supply — this is
  ZF replacement, faithfully encoded.

On `PSet`, `PSet.mk` is an inductive constructor, the descent obligation is `PSet.func_mem`, and structural `=` plus classical
decidability suffice: the recursion need only be total, not definable.

**The move is not extensional.**  `rebuild` compares its argument by structure, so it does not descend to `ZFSet`; see
`VON-C-000270` for the construction (`{∅}` and its doubled-index twin rebuild differently) and `VON-C-000272` for the
machine-checked witness.

* `Von.rebuild` — the move
* `Von.rebuild_self` — on its own target, it is one insertion
* `Von.rebuild_mk` — away from the target, it is structural
* `Von.rebuild_empty` — it never touches the empty set
-/

namespace Von

open Classical

attribute [local instance] Classical.decEq

/-- **The ancestor-rebuild move.**  Replace every subterm of `t` structurally equal to `b` by `insert a b`, rebuilding the
ancestors. -/
public noncomputable def rebuild (a b : PSet.{u}) : PSet.{u} → PSet.{u}
  | t => if t = b then PSet.insert a b else PSet.mk t.Type (fun i => rebuild a b (t.Func i))
termination_by t => PSet.rank t
decreasing_by exact PSet.rank_lt_of_mem (PSet.func_mem t i)

/-- On its own target, the move is exactly one insertion. -/
public theorem rebuild_self (a b : PSet.{u}) : rebuild a b b = PSet.insert a b := by
  rw [rebuild]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Away from the target, the move is structural. -/
public theorem rebuild_mk (a b : PSet.{u}) (α : Type u) (F : α → PSet.{u})
    (h : (PSet.mk α F : PSet.{u}) ≠ b) :
    rebuild a b (PSet.mk α F) = PSet.mk α (fun i => rebuild a b (F i)) := by
  rw [rebuild]
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- The move never touches the empty set: rebuilding it returns an empty-indexed node, which is the empty set. -/
public theorem rebuild_empty (a b : PSet) (h : (PSet.mk Empty (fun i => i.elim) : PSet) ≠ b) :
    rebuild a b (PSet.mk Empty (fun i => i.elim)) = PSet.mk Empty (fun i => i.elim) := by
  have hmk := rebuild_mk a b Empty (fun i => i.elim) h
  rw [hmk]
  congr 1
  funext i
  exact i.elim

/-- **Subterm.**  `IsSubterm b t` holds when `b` occurs in the tree of `t` (including `t` itself), i.e. exactly when `rebuild`
can see it.  Stated inductively so that its constructors are usable without unfolding a well-founded recursion. -/
public inductive IsSubterm (b : PSet.{u}) : PSet.{u} → Prop
  | self {α : Type u} (F : α → PSet.{u}) (h : (PSet.mk α F : PSet.{u}) = b) : IsSubterm b (PSet.mk α F)
  | child {α : Type u} (F : α → PSet.{u}) (i : α) : IsSubterm b (F i) → IsSubterm b (PSet.mk α F)

/-- **The move is the identity away from its target.**  If `b` does not occur in `t`, rebuilding with target `b` changes nothing —
so the move's entire effect is localised to the occurrences of `b`, which is the "changes at exactly one place" property in its
precise form. -/
public theorem rebuild_eq_self {a b t : PSet.{u}} (h : ¬ IsSubterm b t) : rebuild a b t = t := by
  revert h
  refine PSet.rec (motive := fun t => ¬ IsSubterm b t → rebuild a b t = t) ?_ t
  intro α F ih h
  have hne : (PSet.mk α F : PSet.{u}) ≠ b := by
    intro hb
    exact h (IsSubterm.self F hb)
  rw [rebuild_mk a b α F hne]
  congr 1
  funext i
  exact ih i (fun hs => h (IsSubterm.child F i hs))

end Von
