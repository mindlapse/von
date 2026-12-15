/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.HF

set_option autoImplicit false

@[expose] public section

/-!
# The transitive closure of a hereditarily finite set

`ZFSet.HF x` is an existential statement: it asserts that *some* finite set containing `x` is closed
under taking elements.  That witness is not canonical, and this file supplies the canonical one.

`ZFSet.Reach x y` is the reflexive-transitive closure of the relation "`z ∈ y`": `y` is reachable
from `x` by a finite descending membership chain.  `ZFSet.tc x h` is the finset of sets reachable
from `x`, which is the transitive closure of `x`.

The definition is deliberately not recursive: `Reach` is an inductive predicate, and `tc` filters a
known finite witness by it.  The resulting finset is independent of which witness of `HF x` is
chosen (`ZFSet.tc_congr`), so downstream definitions can be canonical.

## Main definitions

* `ZFSet.Reach x y` — reachability by a descending membership chain.
* `ZFSet.tc x h` — the transitive closure of `x`, as a finset.

## Main results

* `ZFSet.mem_tc : y ∈ tc x h ↔ Reach x y`
* `ZFSet.tc_congr` — the transitive closure does not depend on the chosen witness of `HF x`.
* `ZFSet.tc_closed` — the transitive closure is closed under elements.
* `ZFSet.rank_le_of_mem_tc : y ∈ tc x h → rank y ≤ rank x`

The last is the fact that makes the transitive closure the right vertex set for the membership
graph: with an arbitrary witness, junk of large rank can inflate graph invariants such as the
nilpotency index of the adjacency matrix (see `Research/Conjectures/VON-C-000005.md`).
-/

universe u

namespace ZFSet

/-- `Reach x y` holds when `y` is obtained from `x` by a finite descending membership chain:
`x = a₀ ∋ a₁ ∋ ⋯ ∋ aₙ = y`. -/
inductive Reach (x : ZFSet.{u}) : ZFSet.{u} → Prop
  | refl : Reach x x
  | step {y : ZFSet.{u}} (hy : Reach x y) {z : ZFSet.{u}} (hz : z ∈ y) : Reach x z

namespace Reach

variable {x y z : ZFSet.{u}}

public theorem of_mem (hy : y ∈ x) : Reach x y := step refl hy

public theorem trans (hxy : Reach x y) (hyz : Reach y z) : Reach x z := by
  induction hyz generalizing x with
  | refl => exact hxy
  | step _ hz ih => exact step (ih hxy) hz

/-- Reachable sets are elements of every witness of hereditarily finiteness. -/
public theorem mem_choose (h : HF x) (hy : Reach x y) : y ∈ Classical.choose h := by
  induction hy with
  | refl => exact (Classical.choose_spec h).1
  | step _ hz ih => exact (Classical.choose_spec h).2 _ ih _ hz

end Reach

noncomputable section

open Classical

/-- The transitive closure of a hereditarily finite set: the finset of sets reachable from it by a
descending membership chain. -/
public noncomputable def tc (x : ZFSet.{u}) (h : HF x) : Finset ZFSet.{u} :=
  (Classical.choose h).filter (fun y => Reach x y)

variable {x y z : ZFSet.{u}}

public theorem mem_tc {h : HF x} : y ∈ tc x h ↔ Reach x y := by
  rw [tc, Finset.mem_filter]
  exact ⟨fun hy => hy.2, fun hy => ⟨Reach.mem_choose h hy, hy⟩⟩

/-- The transitive closure does not depend on the witness of hereditarily finiteness. -/
public theorem tc_congr (h h' : HF x) : tc x h = tc x h' := by
  ext y
  simp only [mem_tc]

public theorem self_mem_tc (h : HF x) : x ∈ tc x h := mem_tc.mpr Reach.refl

public theorem mem_tc_of_mem (h : HF x) (hy : y ∈ x) : y ∈ tc x h := mem_tc.mpr (Reach.of_mem hy)

/-- The transitive closure is closed under taking elements. -/
public theorem tc_closed (h : HF x) (hy : y ∈ tc x h) (hz : z ∈ y) : z ∈ tc x h :=
  mem_tc.mpr (Reach.step (mem_tc.mp hy) hz)

/-- Every element of the transitive closure has rank at most that of the root. -/
public theorem rank_le_of_mem_tc (h : HF x) (hy : y ∈ tc x h) : rank y ≤ rank x := by
  have hr : Reach x y := mem_tc.mp hy
  clear hy
  induction hr with
  | refl => exact le_rfl
  | step _ hz ih => exact (rank_lt_of_mem hz).le.trans ih

/-- The elements of `x` all lie in the transitive closure of `x`. -/
public theorem elems_subset_tc (h : HF x) : elems x h ⊆ tc x h := fun _ hy =>
  mem_tc_of_mem h ((mem_elems (x := x) (h := h)).mp hy)

/-- Any element of `x` is in the transitive closure of `x`. -/
public theorem mem_tc_of_mem_elems (h : HF x) {w : ZFSet.{u}} (hw : w ∈ elems x h) : w ∈ tc x h :=
  elems_subset_tc h hw

end


/-- **The transitive closure of `x` is at least as large as `rank x + 1`.**

A membership chain `x ∋ x₁ ∋ ⋯ ∋ xₙ` of length `n` contributes `n` distinct elements below `x`, and `x`
itself is in `tc x`, giving `n + 1`.  Distinctness comes from the ranks strictly decreasing along the chain;
`x` is not in `tc xᵢ` because everything in `tc xᵢ` has rank at most `rank xᵢ < rank x`. -/
public theorem memChain_succ_le_card_tc {x : ZFSet.{u}} (hx : HF x) {n : ℕ}
    (hc : MemChain x n) : n + 1 ≤ (tc x hx).card := by
  induction n generalizing x with
  | zero =>
    exact Finset.card_pos.mpr ⟨x, self_mem_tc hx⟩
  | succ n ih =>
    obtain ⟨y, hyx, hcy⟩ := hc
    have hy : HF y := hx.mem hyx
    -- `tc y ⊆ tc x`
    have hsub : tc y hy ⊆ tc x hx := by
      intro z hz
      rw [mem_tc] at hz ⊢
      exact Reach.trans (Reach.of_mem hyx) hz
    -- `x ∉ tc y`
    have hnot : x ∉ tc y hy := by
      intro hxmem
      have h1 : rank x ≤ rank y := rank_le_of_mem_tc hy hxmem
      have h2 : rank y < rank x := rank_lt_of_mem hyx
      exact absurd h1 (not_le.mpr h2)
    have hlt : (tc y hy).card < (tc x hx).card :=
      Finset.card_lt_card ⟨hsub, fun heq => hnot (heq (self_mem_tc hx))⟩
    have hle : n + 1 ≤ (tc y hy).card := ih hy hcy
    omega

/-- The same with the rank as the parameter. -/
public theorem rank_succ_le_card_tc {x : ZFSet.{u}} (hx : HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : r + 1 ≤ (tc x hx).card := by
  have hc : MemChain x r := (memChain_iff x r).mpr (le_of_eq hr.symm)
  exact memChain_succ_le_card_tc hx hc

/-- **Reachability is monotone away from the root.**  If `x ⊆ y`, then everything reachable from `x` other
than `x` itself is reachable from `y`: the first step of any nonempty chain lands inside `x`, hence inside
`y`. -/
public theorem Reach.mono_of_ne {x y : ZFSet.{u}} (hxy : x ⊆ y) :
    ∀ {v : ZFSet.{u}}, Reach x v → v ≠ x → Reach y v := by
  intro v hv
  induction hv with
  | refl => intro hne; exact absurd rfl hne
  | @step w hw z hz ih =>
    intro _
    by_cases hwx : w = x
    · rw [hwx] at hz
      exact Reach.of_mem (hxy hz)
    · exact Reach.step (ih hwx) hz

/-- **Everything in the transitive closure of a hereditarily finite set is hereditarily finite.** -/
public theorem HF.of_mem_tc {x : ZFSet.{u}} (h : HF x) {v : ZFSet.{u}} (hv : v ∈ tc x h) : HF v := by
  have hr : Reach x v := mem_tc.mp hv
  clear hv
  induction hr with
  | refl => exact h
  | step hw hz ih => exact ih.mem hz

/-- **The edge count**: the number of membership edges of `x`, summed over its whole closure. -/
public noncomputable def edgeCount (x : ZFSet.{u}) (h : ZFSet.HF x) : ℕ :=
  Finset.sum (ZFSet.tc x h).attach
    (fun v : {v // v ∈ ZFSet.tc x h} => (ZFSet.elems v.1 (ZFSet.HF.of_mem_tc h v.2)).card)

/-- **Totalised cardinality.**  `|v|` for hereditarily finite `v`, and `0` for anything else.

`elems` needs a proof of `HF v`, which makes sums over closures *dependently typed*: the index type of
`edgeCount`'s sum is `{v // v ∈ tc x h}`, so two closures cannot be compared term by term.  This totalisation removes
the dependency: `setCard` is a plain function `ZFSet → ℕ`, and on HF sets it agrees with `elems.card`. -/
public noncomputable def setCard (v : ZFSet.{u}) : ℕ := by
  classical
  exact if h : HF v then (ZFSet.elems v h).card else 0

/-- `setCard` agrees with the cardinality of the element set on hereditarily finite sets. -/
public theorem setCard_eq {v : ZFSet.{u}} (hv : HF v) : setCard v = (ZFSet.elems v hv).card := by
  simp only [setCard]
  split
  · next h => exact congrArg Finset.card (congrArg (ZFSet.elems v) (Subsingleton.elim _ _))
  · next h => exact absurd hv h

/-- **The edge count as a sum over the closure.** -/
public theorem edgeCount_eq_sum_setCard (x : ZFSet.{u}) (h : ZFSet.HF x) :
    edgeCount x h = ∑ v ∈ tc x h, setCard v := by
  rw [edgeCount, ← Finset.sum_attach (f := setCard)]
  exact Finset.sum_congr rfl fun v _ => (setCard_eq (HF.of_mem_tc h v.2)).symm

/-- **Membership form of "inserting an element"**: no `Finset` insert in the type, so no `DecidableEq` instance is needed
where this lemma is stated. -/
public theorem mem_elems_insert {a s : ZFSet.{u}} (hs : HF s) (h : HF (insert a s)) {z : ZFSet.{u}} :
    z ∈ elems (insert a s) h ↔ z = a ∨ z ∈ elems s hs := by
  rw [mem_elems, mem_insert_iff, mem_elems]

end ZFSet
