/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.Digraph
public import Von.GraphTheory.Chain
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

@[expose] public section

/-!
# Matrix powers count directed walks

For a relation `E` on a finite type, the `0/1` adjacency matrix `A` satisfies

`(A ^ n) i j = number of walks of length n from i to j`.

This file proves that identity by the elementary recurrence, and deduces nilpotency of the
adjacency matrix of a well founded relation via the vertex height: no walk can be longer than the
height of its endpoint.

Mathlib has the corresponding statement for `SimpleGraph`
(`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`); the directed version is what the membership
graph bridge needs.

## Main definitions

* `Von.adjMatrix E R` — the `0/1` adjacency matrix of `E` over `R`.
* `Von.walkCount E n i j` — the number of walks of length `n` from `i` to `j`, defined by the
  recurrence that splits off the last step.

## Main results

* `Von.pow_adjMatrix_eq_walkCount : (adjMatrix E R ^ n) i j = (walkCount E n i j : R)`
* `Von.walkCount_eq_zero_of_height_lt` — a walk cannot end above its own height.
* `Von.pow_adjMatrix_eq_zero` — if `E` is well founded then the adjacency matrix is nilpotent, with
  exponent the maximum height plus one.
-/

universe v w

namespace Von

open Classical Matrix

variable {α : Type v} [Fintype α] [DecidableEq α]

/-! ### The adjacency matrix and walk counts -/

/-- The `0/1` adjacency matrix of a relation. -/
def adjMatrix (E : α → α → Prop) [DecidableRel E] (R : Type w) [Zero R] [One R] :
    Matrix α α R :=
  fun i j => if E i j then 1 else 0

/-- The number of walks of length `n` from `i` to `j`.  A walk of length `n + 1` from `i` to `j`
is a walk of length `n` from `i` to some `k` followed by an edge `k → j`. -/
def walkCount (E : α → α → Prop) [DecidableRel E] : ℕ → α → α → ℕ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑ k, walkCount E n i k * (if E k j then 1 else 0)

/-! ### Matrix powers count walks -/

/-- **Matrix powers count directed walks.** -/
theorem pow_adjMatrix_eq_walkCount (E : α → α → Prop) [DecidableRel E] (R : Type w)
    [Semiring R] (n : ℕ) (i j : α) :
    (adjMatrix E R ^ n) i j = (walkCount E n i j : R) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j <;> simp [walkCount, h]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [walkCount, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adjMatrix, ih]
    by_cases h : E k j <;> simp [h]

/-! ### Nilpotency -/

/-- A walk of length `n` cannot end at a vertex of height below `n`. -/
theorem walkCount_eq_zero_of_height_lt {E : α → α → Prop} [DecidableRel E] {hwf : WellFounded E} :
    ∀ (n : ℕ) (i j : α), height hwf j < n → walkCount E n i j = 0 := by
  intro n
  induction n with
  | zero => intro i j h; omega
  | succ n ih =>
    intro i j h
    simp only [walkCount]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : E k j
    · have h1 : height hwf k < height hwf j := height_lt hk
      simp [hk, ih i k (by omega)]
    · simp [hk]

/-- **The adjacency matrix of a well founded relation is nilpotent**, with exponent the maximum
height plus one. -/
theorem pow_adjMatrix_eq_zero {E : α → α → Prop} [DecidableRel E] (hwf : WellFounded E)
    (R : Type w) [Semiring R] :
    (adjMatrix E R) ^ (Finset.univ.sup (height hwf) + 1) = 0 := by
  ext i j
  have hsup : height hwf j ≤ Finset.univ.sup (height hwf) :=
    Finset.le_sup (f := height hwf) (Finset.mem_univ j)
  have h0 : walkCount E (Finset.univ.sup (height hwf) + 1) i j = 0 :=
    walkCount_eq_zero_of_height_lt (hwf := hwf) _ i j (by omega)
  rw [pow_adjMatrix_eq_walkCount, h0, Matrix.zero_apply]
  simp

/-! ### Strict orders -/

omit [DecidableEq α] in
/-- A strict order on a finite type is well founded. -/
theorem wellFounded_of_isStrictOrder {E : α → α → Prop} [IsStrictOrder α E] :
    WellFounded E :=
  (Set.wellFoundedOn_univ (r := E)).mp (Set.finite_univ.wellFoundedOn (r := E))

/-- **The adjacency matrix of a finite strict order is nilpotent**, with exponent the maximum
vertex height plus one.  This is the linear-algebraic shadow of acyclicity: an irreflexive
transitive relation has no long chains, so no long walks, so the matrix power vanishes. -/
theorem pow_adjMatrix_eq_zero_of_isStrictOrder (R : Type w) [Semiring R]
    {E : α → α → Prop} [DecidableRel E] [IsStrictOrder α E] :
    (adjMatrix E R) ^ (Finset.univ.sup (height (wellFounded_of_isStrictOrder (E := E))) + 1) = 0 :=
  pow_adjMatrix_eq_zero (wellFounded_of_isStrictOrder (E := E)) R

/-- **The exponent `Fintype.card α`.**  Since every vertex height is less than the vertex count
(`Von.height_lt_card`), the maximum height is at most `card - 1`, so no walk of length `card` can
exist.  The hypothesis `1 ≤ Fintype.card α` is necessary: on the empty type `A ^ 0 = 1`. -/
theorem pow_adjMatrix_eq_zero_of_card (R : Type w) [Semiring R]
    {E : α → α → Prop} [DecidableRel E] [IsStrictOrder α E] (hcard : 1 ≤ Fintype.card α) :
    (adjMatrix E R) ^ Fintype.card α = 0 := by
  have hsup : Finset.univ.sup (height (wellFounded_of_isStrictOrder (E := E))) + 1 ≤
      Fintype.card α := by
    have hle : Finset.univ.sup (height (wellFounded_of_isStrictOrder (E := E))) ≤
        Fintype.card α - 1 :=
      Finset.sup_le (f := height (wellFounded_of_isStrictOrder (E := E))) fun v _ =>
        Nat.le_sub_one_of_lt (height_lt_card (wellFounded_of_isStrictOrder (E := E))
          (inferInstance : Std.Irrefl E) (inferInstance : IsTrans α E) v)
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsup
  rw [hd, pow_add, pow_adjMatrix_eq_zero_of_isStrictOrder (E := E) (R := R), zero_mul]

end Von
