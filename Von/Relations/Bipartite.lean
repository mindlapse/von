/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false

@[expose] public section

/-!
# Relations as bipartite graphs

A relation `R : α → β → Prop` between finite types is the same data as a bipartite graph with left
part `α`, right part `β` and an edge `a — b` exactly when `R a b`.  This file records the dictionary
and the transfer that makes it useful: degrees are computable, the two degree sums agree by double
counting, and the elementary properties of `R` as a *relation* are exactly degree conditions.

The point is not the dictionary but the transfer.  The double-counting identity
`∑ a, leftDeg a = ∑ b, rightDeg b` is proved once, and the cardinality statements about functions
(`|α| = |β|` for a bijection, `|range R| ≤ |α|` in general) are corollaries of it rather than
fresh `Finset` manipulation.

## Main definitions

* `Von.edgeFinset R` — the edge set of the bipartite graph, a finset of pairs.
* `Von.leftDeg R a`, `Von.rightDeg R b` — degrees, as cardinalities of the neighbour finsets.

## Main results

* `Von.sum_leftDeg`, `Von.sum_rightDeg`, `Von.sum_leftDeg_eq_sum_rightDeg` — double counting.
* `Von.functional_iff_leftDeg` — `R` is functional iff every left degree is one.
* `Von.injective_iff_rightDeg_le_one` — at most one preimage iff right degrees are `≤ 1`.
* `Von.surjective_iff_rightDeg_pos` — every right vertex is hit iff right degrees are positive.
* `Von.card_eq_of_bijective` — a bijective relation forces `#α = #β`, by transport along the
  double-counting identity.
-/

universe u v

namespace Von

open Classical

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- The edge set of the bipartite graph of a relation. -/
noncomputable def edgeFinset (R : α → β → Prop) : Finset (α × β) :=
  Finset.univ.filter (fun p : α × β => R p.1 p.2)

theorem mem_edgeFinset {R : α → β → Prop} {a : α} {b : β} : (a, b) ∈ edgeFinset R ↔ R a b := by
  simp [edgeFinset]

/-- The right neighbours of `a`: the vertices `b` with `R a b`. -/
noncomputable def rightNeighbours (R : α → β → Prop) (a : α) : Finset β :=
  Finset.univ.filter (R a)

/-- The left neighbours of `b`: the vertices `a` with `R a b`. -/
noncomputable def leftNeighbours (R : α → β → Prop) (b : β) : Finset α :=
  Finset.univ.filter (fun a => R a b)

omit [Fintype α] in
@[simp]
theorem mem_rightNeighbours {R : α → β → Prop} {a : α} {b : β} :
    b ∈ rightNeighbours R a ↔ R a b := by
  simp [rightNeighbours]

omit [Fintype β] in
@[simp]
theorem mem_leftNeighbours {R : α → β → Prop} {a : α} {b : β} :
    a ∈ leftNeighbours R b ↔ R a b := by
  simp [leftNeighbours]

/-- The out-degree of a left vertex. -/
noncomputable def leftDeg (R : α → β → Prop) (a : α) : ℕ := (rightNeighbours R a).card

/-- The in-degree of a right vertex. -/
noncomputable def rightDeg (R : α → β → Prop) (b : β) : ℕ := (leftNeighbours R b).card

/-! ### Double counting -/

theorem sum_leftDeg (R : α → β → Prop) : ∑ a, leftDeg R a = (edgeFinset R).card := by
  have h1 : ∑ a, leftDeg R a = ∑ p : α × β, (if R p.1 p.2 then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [leftDeg, rightNeighbours, Finset.card_filter]
  rw [h1, ← Finset.card_filter]
  rfl

theorem sum_rightDeg (R : α → β → Prop) : ∑ b, rightDeg R b = (edgeFinset R).card := by
  have h1 : ∑ b, rightDeg R b = ∑ b, ∑ a, (if R a b then 1 else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [rightDeg, leftNeighbours, Finset.card_filter]
  have h2 : ∑ b, ∑ a, (if R a b then (1 : ℕ) else 0)
      = ∑ a, ∑ b, (if R a b then 1 else 0) := Finset.sum_comm
  rw [h1, h2, ← sum_leftDeg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [leftDeg, rightNeighbours, Finset.card_filter]

/-- **Double counting**: the sum of the out-degrees equals the sum of the in-degrees, because both
count the edges. -/
theorem sum_leftDeg_eq_sum_rightDeg (R : α → β → Prop) :
    ∑ a, leftDeg R a = ∑ b, rightDeg R b := by
  rw [sum_leftDeg, sum_rightDeg]

/-! ### The dictionary -/

omit [Fintype α] in
/-- `R` is functional exactly when every left vertex has degree one. -/
theorem functional_iff_leftDeg (R : α → β → Prop) :
    (∀ a, ∃! b, R a b) ↔ ∀ a, leftDeg R a = 1 := by
  constructor
  · intro h a
    obtain ⟨b, hb, huniq⟩ := h a
    rw [leftDeg, rightNeighbours, Finset.card_eq_one]
    refine ⟨b, ?_⟩
    ext b'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hb' => huniq b' hb', fun h => by rw [h]; exact hb⟩
  · intro h a
    have hc : (rightNeighbours R a).card = 1 := h a
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    refine ⟨b, ?_, ?_⟩
    · have hmem : b ∈ rightNeighbours R a := by
        rw [hb]
        exact Finset.mem_singleton_self b
      exact mem_rightNeighbours.mp hmem
    · intro b' hb'
      have hmem : b' ∈ ({b} : Finset β) := by
        rw [← hb]
        exact mem_rightNeighbours.mpr hb'
      simpa using hmem

omit [Fintype β] in
/-- At most one preimage per vertex, expressed as a degree bound. -/
theorem injective_iff_rightDeg_le_one (R : α → β → Prop) :
    (∀ b a a', R a b → R a' b → a = a') ↔ ∀ b, rightDeg R b ≤ 1 := by
  constructor
  · intro h b
    rw [rightDeg, leftNeighbours, Finset.card_le_one]
    intro a ha a' ha'
    exact h b a a' (mem_leftNeighbours.mp ha) (mem_leftNeighbours.mp ha')
  · intro h b a a' ha ha'
    have hc : (leftNeighbours R b).card ≤ 1 := h b
    rw [Finset.card_le_one] at hc
    exact hc a (mem_leftNeighbours.mpr ha) a' (mem_leftNeighbours.mpr ha')

omit [Fintype β] in
/-- Every right vertex is hit exactly when all right degrees are positive. -/
theorem surjective_iff_rightDeg_pos (R : α → β → Prop) :
    (∀ b, ∃ a, R a b) ↔ ∀ b, 0 < rightDeg R b := by
  constructor
  · intro h b
    obtain ⟨a, ha⟩ := h b
    rw [rightDeg, leftNeighbours, Finset.card_pos]
    exact ⟨a, mem_leftNeighbours.mpr ha⟩
  · intro h b
    have hpos : 0 < (leftNeighbours R b).card := by
      simpa [rightDeg] using h b
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, mem_leftNeighbours.mp ha⟩

/-- **A bijective relation forces `#α = #β`.**  The proof is the double-counting identity, not a
second bijection argument: both sides of the identity compute `#α` and `#β`. -/
theorem card_eq_of_bijective (R : α → β → Prop) (hfun : ∀ a, ∃! b, R a b)
    (hinj : ∀ b a a', R a b → R a' b → a = a') (hsurj : ∀ b, ∃ a, R a b) :
    Fintype.card α = Fintype.card β := by
  have h1 : ∀ a, leftDeg R a = 1 := functional_iff_leftDeg R |>.mp hfun
  have h2 : ∀ b, rightDeg R b = 1 := by
    intro b
    have hpos : 0 < rightDeg R b := surjective_iff_rightDeg_pos R |>.mp hsurj b
    have hle : rightDeg R b ≤ 1 := injective_iff_rightDeg_le_one R |>.mp hinj b
    omega
  have hL : (edgeFinset R).card = Fintype.card α := by
    rw [← sum_leftDeg, Finset.sum_congr rfl fun a _ => h1 a]
    simp
  have hR : (edgeFinset R).card = Fintype.card β := by
    rw [← sum_rightDeg, Finset.sum_congr rfl fun b _ => h2 b]
    simp
  rw [← hL, hR]

end Von
