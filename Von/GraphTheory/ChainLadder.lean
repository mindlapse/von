/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ProfileBound

set_option autoImplicit false

/-!
# The chain ladder, and its values on the numerals

`VON-C-000389` measured that on a chain profile the ladder of membership chains is binomial. This module makes that exact.

A *chain of `r + 1` nodes* ends at a top vertex: `codeChainCount r v` counts the chains of `r + 1` nodes whose highest vertex is `v`
(`codeChainCount 0 v = 1`, `codeChainCount (r+1) v = Σ_{u ∈ kids v} codeChainCount r u`), and `codeChainTotal r t` sums that over the closure. Then

* `codeChainTotal 0 t = |closure t|` — the width,
* `codeChainTotal 1 t = edgeSum t` — the edge count of `VON-P-010`, so the ladder really does start at the programme's existing invariant,
* `codeChainTotal r (numCode n) = (n+1).choose (r+1)` — the binomial row of `VON-C-000389`, via the hockey-stick identity
  `Σ_{i<n} i.choose r = n.choose (r+1)`, which is proved here because Mathlib's `Nat.sum_range_choose` is the full row sum `2^n`, not the
  partial one.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- `codeChainCount r v` is the number of chains of `r + 1` nodes whose highest vertex is `v`. -/
public noncomputable def codeChainCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, v => (kids v).sum (fun u => codeChainCount r u)

/-- `codeChainTotal r t` counts the chains of `r + 1` nodes inside `tc t`. -/
public noncomputable def codeChainTotal (r t : ℕ) : ℕ :=
  (closure t).sum (fun v => codeChainCount r v)

public theorem codeChainCount_zero (v : ℕ) : codeChainCount 0 v = 1 := rfl

public theorem codeChainCount_succ (r v : ℕ) :
    codeChainCount (r + 1) v = (kids v).sum (fun u => codeChainCount r u) := rfl

/-- The hockey stick: the partial sums of a binomial column.  Mathlib has the full row sum, not this. -/
public theorem sum_range_choose (n r : ℕ) :
    (∑ i ∈ Finset.range n, i.choose r) = n.choose (r + 1) := by
  induction n with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact (Nat.choose_eq_zero_of_lt (Nat.succ_pos r)).symm
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]

/-- Membership in a numeral's closure: exactly the numerals below it. -/
public theorem mem_closure_numCode {v n : ℕ} : v ∈ closure (numCode n) ↔ ∃ i, i ≤ n ∧ numCode i = v := by
  induction n with
  | zero =>
      rw [numCode_zero, closure_zero, Finset.mem_singleton]
      constructor
      · intro hv
        exact ⟨0, Nat.le_refl 0, by rw [numCode_zero]; exact hv.symm⟩
      · rintro ⟨i, hi, hiv⟩
        rw [Nat.le_zero.mp hi, numCode_zero] at hiv
        exact hiv.symm
  | succ n ih =>
      rw [closure_numCode_succ, Finset.mem_insert, ih]
      constructor
      · rintro (h | ⟨i, hi, hiv⟩)
        · exact ⟨n + 1, Nat.le_refl _, h.symm⟩
        · exact ⟨i, Nat.le_succ_of_le hi, hiv⟩
      · rintro ⟨i, hi, hiv⟩
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · exact Or.inr ⟨i, Nat.lt_succ_iff.mp h, hiv⟩
        · have hie : i = n + 1 := Nat.le_antisymm hi h
          exact Or.inl (by rw [hie] at hiv; exact hiv.symm)

/-- The numeral's closure is the set of all numerals up to it. -/
public theorem closure_numCode (n : ℕ) :
    closure (numCode n) = (Finset.range (n + 1)).image numCode := by
  refine Finset.ext (fun v => ?_)
  rw [mem_closure_numCode, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), rfl⟩

/-- **The numeral's chain counts are binomial.** -/
public theorem codeChainCount_numCode (r n : ℕ) : codeChainCount r (numCode n) = n.choose r := by
  induction r generalizing n with
  | zero =>
      rw [codeChainCount_zero, Nat.choose_zero_right]
  | succ r ih =>
      rw [codeChainCount_succ, kids_numCode,
        Finset.sum_image (fun a _ b _ hab => numCode_injective hab)]
      rw [Finset.sum_congr rfl (fun i _ => ih i), sum_range_choose]

/-- **The ladder's zeroth rung is the width.** -/
public theorem codeChainTotal_zero (t : ℕ) : codeChainTotal 0 t = (closure t).card := by
  rw [codeChainTotal, Finset.sum_congr rfl (fun v _ => codeChainCount_zero v), Finset.sum_const, smul_eq_mul,
    mul_one]

/-- **The ladder's first rung is the edge count** — the ladder starts where `VON-P-010` left off. -/
public theorem codeChainTotal_one (t : ℕ) : codeChainTotal 1 t = edgeSum t := by
  rw [codeChainTotal, edgeSum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [codeChainCount_succ, Finset.sum_congr rfl (fun u _ => codeChainCount_zero u), Finset.sum_const,
    smul_eq_mul, mul_one]

/-- **The binomial ladder**: on a numeral every rung is a binomial coefficient. -/
public theorem codeChainTotal_numCode (r n : ℕ) : codeChainTotal r (numCode n) = (n + 1).choose (r + 1) := by
  rw [codeChainTotal, closure_numCode,
    Finset.sum_image (fun a _ b _ hab => numCode_injective hab),
    Finset.sum_congr rfl (fun i _ => codeChainCount_numCode r i), sum_range_choose]

end Von
