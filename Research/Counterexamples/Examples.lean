/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
import Mathlib
import Von.LinearAlgebra.WalkMatrix

/-!
# Both hypotheses of the nilpotency theorem are necessary

`Von.pow_adjMatrix_eq_zero_of_isStrictOrder` needs the adjacency relation to be *irreflexive*
(`Std.Irrefl`) and *transitive* (`IsTrans`).  This file records a verified counterexample to each of
the two obvious weakenings:

* `top2` is transitive but not irreflexive on two points, and its adjacency matrix squares to twice
  itself, so it is not nilpotent;
* `cyc` is irreflexive but not transitive on three points, and it is a permutation matrix of order
  three, so its cube is the identity.

Together they show neither hypothesis can be dropped.  This is the formal version of the informal
notes in `Research/Counterexamples/README.md`.
-/

namespace Von.Counterexamples

open Matrix

/-! ### Transitivity alone is not enough -/

/-- The universal relation on two points. -/
def top2 : Fin 2 → Fin 2 → Prop := fun _ _ => True

instance : DecidableRel top2 := fun _ _ => isTrue trivial

theorem top2_isTrans : IsTrans (Fin 2) top2 := ⟨fun _ _ _ _ _ => trivial⟩

theorem top2_not_irrefl : ¬ Std.Irrefl top2 := fun h => h.irrefl 0 trivial

/-- The square of the all-ones `2 × 2` matrix has entries `2`, so it is not zero. -/
theorem top2_pow_two_ne_zero : (adjMatrix top2 ℚ) ^ 2 ≠ 0 := by
  intro h
  have h00 : ((adjMatrix top2 ℚ) ^ 2) 0 0 = 2 := by
    rw [pow_two, Matrix.mul_apply]
    native_decide
  rw [h] at h00
  norm_num at h00

/-! ### Irreflexivity alone is not enough -/

/-- The three-cycle `0 → 1 → 2 → 0`. -/
def cyc : Fin 3 → Fin 3 → Prop := fun a b => b = a + 1

instance : DecidableRel cyc := fun a b => inferInstanceAs (Decidable (b = a + 1))

theorem cyc_irrefl : Std.Irrefl cyc := by
  constructor
  intro a h
  fin_cases a <;> exact absurd h (by decide)

theorem cyc_not_isTrans : ¬ IsTrans (Fin 3) cyc := by
  intro h
  have h01 : cyc 0 1 := rfl
  have h12 : cyc 1 2 := rfl
  have h02 := h.trans 0 1 2 h01 h12
  exact absurd h02 (by decide)

/-- The cube of the cycle's adjacency matrix is the identity, so it is not zero. -/
theorem cyc_pow_three_ne_zero : (adjMatrix cyc ℚ) ^ 3 ≠ 0 := by
  intro h
  have h00 : ((adjMatrix cyc ℚ) ^ 3) 0 0 = 1 := by
    native_decide
  rw [h] at h00
  norm_num at h00

end Von.Counterexamples