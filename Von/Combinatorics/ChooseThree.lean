/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

set_option autoImplicit false

/-!
# Vandermonde for three blocks

Mathlib's `Nat.add_choose_eq` splits a binomial coefficient into **two** blocks:

    (m + n).choose k = ∑ ij ∈ antidiagonal k, m.choose ij.1 * n.choose ij.2

The capacity formula of `VON-C-000421` needs **three**: a chain spends its spare nodes over the levels below the first edge, between the two edges, and above the
second, so the count is `∑_{i+j+k=s} C(A,i)·C(B,j)·C(C,k)`, which Vandermonde collapses to `C(A+B+C, s)`. `add_choose_eq_three` is that collapse, with the
triples indexed by a nested `antidiagonal` so that no division or reindexing is needed:

    (A + B + C).choose s
      = ∑ ij ∈ antidiagonal s, ∑ jk ∈ antidiagonal ij.2, C(A, ij.1) · C(B, jk.1) · C(C, jk.2)

The proof is `Nat.add_choose_eq` twice — once for `A + (B + C)`, once for `B + C` — with the outer factor pulled through the inner sum. Mathlib's file was found
only after a probe of `Data/Nat/Choose/Sum` missed it: the lesson of `VON-C-000415` (search by object, not by the file you expect) applied again.
-/

@[expose] public section

namespace Von

/-- **Vandermonde for three blocks.** The coefficient of `x^s` in `(1+x)^A (1+x)^B (1+x)^C` is `C(A+B+C, s)`, and reading it block by block gives the double sum
over triples `(i, j, k)` with `i + j + k = s`. -/
public theorem add_choose_eq_three (A B C s : ℕ) :
    (A + B + C).choose s
      = ∑ ij ∈ Finset.antidiagonal s, ∑ jk ∈ Finset.antidiagonal ij.2,
          A.choose ij.1 * B.choose jk.1 * C.choose jk.2 := by
  rw [Nat.add_assoc, Nat.add_choose_eq]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Nat.add_choose_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk _ => ?_
  ring

end Von
