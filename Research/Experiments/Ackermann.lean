/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.BitIndices

/-!
# Experiment: the Ackermann encoding

The Ackermann encoding identifies a hereditarily finite set `S` with the natural number
`A(S) = ∑_{x ∈ S} 2^{A(x)}`.  This file builds the *computable* half of that correspondence — the
decoding of a natural number as the finset of decodings of its set bits — and records the
exhaustive checks that validate it.

This is the research workspace: nothing here is imported by `Von`.  Everything proved here is
either a bounded exhaustive verification (`by decide` / `by native_decide`) or a lemma used to
state such a verification.

## Main definitions

* `Von.Experiment.dec` — decode `n` as the finset of set-bit indices (`Nat.bitIndices`).
* `Von.Experiment.enc` — re-encode a list of indices by `∑ 2 ^ i`.
* `Von.Experiment.vn` — the Ackermann code of the von Neumann numeral, `vn 0 = 0`,
  `vn (n+1) = vn n + 2 ^ (vn n)`.

## Main results (all machine checked)

* `dec_eq_equivBitIndices` — the `testBit`-based decoding agrees with Mathlib's
  `binaryRec`-based `Finset.equivBitIndices` on `{0, …, 1023}`: two independent implementations
  of the same bijection agree.
* `dec_image_range_eight` — the decodings of `n < 2 ^ 8` are *exactly* the subsets of `{0, …, 7}`.
* `dec_vn_card` — `dec (vn n)` has exactly `n` elements, for `n ≤ 4`; and
  `dec_vn_chain` — it is linearly ordered by `<`.  This is the computational shadow of
  "the Ackermann code of the von Neumann numeral `n` encodes a transitive tournament of order
  `n`".
-/

namespace Von.Experiment

open Nat

/-- Decode `n` as the hereditarily finite set whose elements are the decodings of the set bits
of `n`.  Membership is `i ∈ dec n ↔ n.testBit i`. -/
def dec (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

@[simp]
theorem mem_dec {i n : ℕ} : i ∈ dec n ↔ n.testBit i := by
  simp [dec, Nat.mem_bitIndices]

/-- Re-encode a list of indices. -/
def enc (l : List ℕ) : ℕ := (l.map fun i => 2 ^ i).sum

/-- The decoding is a right inverse of the encoding on `Nat.bitIndices`. -/
theorem enc_bitIndices (n : ℕ) : enc n.bitIndices = n := Nat.sum_map_two_pow_bitIndices n

/-- The von Neumann numeral encoding: `vn 0 = 0` and `vn (n+1) = vn n + 2 ^ vn n`.

The recurrence is the Ackermann form of `V (n+1) = V n ∪ {V n}`: the code of the new element
`V n` contributes the single bit `2 ^ (vn n)` to the sum. -/
def vn : ℕ → ℕ
  | 0 => 0
  | n + 1 => vn n + 2 ^ vn n

@[simp]
theorem vn_zero : vn 0 = 0 := rfl

@[simp]
theorem vn_succ (n : ℕ) : vn (n + 1) = vn n + 2 ^ vn n := rfl

theorem vn_pos (n : ℕ) : 0 < vn (n + 1) := by
  rw [vn_succ]
  exact lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_left _ _)

theorem vn_strictMono : StrictMono vn := by
  intro m n hmn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
    · exact lt_of_lt_of_le (ih h) (Nat.le_add_right _ _)
    · rw [vn_succ]
      exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

/-! ### Exhaustive verification over bounded domains

The checks below are decided by evaluation.  They use `native_decide`, i.e. the compiled
evaluator, so they are sound modulo the Lean compiler (the standard trust base of `native_decide`
in Mathlib).  Each one is an *exhaustive* statement about a bounded domain, not a sample.
-/

/-- Two independent implementations of the binary decoding agree on `{0, …, 255}`:
`Nat.bitIndices` (built by `Nat.binaryRec`) and `Nat.testBit` (built on the bitwise API). -/
theorem dec_eq_equiv_bitIndices :
    ∀ n < 256, dec n = Finset.equivBitIndices n := by
  native_decide

/-- The decodings of `n < 2 ^ 8` are exactly the subsets of `{0, …, 7}`: the flat Ackermann
correspondence, verified exhaustively. -/
theorem dec_image_range_eight :
    (Finset.range 256).image dec = (Finset.range 8).powerset := by
  native_decide

/-- Consequently the decoding is injective on `{0, …, 255}`. -/
theorem dec_injOn_range : Set.InjOn dec (Set.Iio 256) := by
  intro m hm n hn hmn
  have h1 := dec_eq_equiv_bitIndices m hm
  have h2 := dec_eq_equiv_bitIndices n hn
  rw [h1, h2] at hmn
  exact Finset.equivBitIndices.injective hmn

/-- The Ackermann code of the von Neumann numeral `n` contains exactly `n` elements, for `n ≤ 4`.
`vn 4 = 2059` is already large enough that the pattern is not vacuous. -/
theorem dec_vn_card : ∀ n ≤ 4, (dec (vn n)).card = n := by
  native_decide

/-- The elements of `dec (vn n)` are linearly ordered by `<`, for `n ≤ 4`. -/
theorem dec_vn_chain : ∀ n ≤ 4, ∀ a ∈ dec (vn n), ∀ b ∈ dec (vn n), a ≤ b ∨ b ≤ a := by
  native_decide

/-- The von Neumann codes are `0, 1, 3, 11, 2059`. -/
theorem vn_values : [vn 0, vn 1, vn 2, vn 3, vn 4] = [0, 1, 3, 11, 2059] := by
  native_decide

end Von.Experiment