/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ChainFibre
public import Von.Combinatorics.PowersetSum
public import Mathlib.Algebra.Polynomial.Coeff

set_option autoImplicit false

/-!
# The edge-count distribution on a chain-profile fibre

`VON-C-000370` counted the *members* of the chain-profile fibre: `|chainLevel n| = 2 ^ n.choose 2`.  Its edge counts are not
constant over that fibre, and `VON-C-000329` measured their distribution as the binomial `C(C(n,2), k)`.  This module proves it.

The step is the recursion of `VON-C-000370` read on the edge count.  Above a member `v` with extra member set `S`,

    edgeSum (code (insert v S)) = edgeSum v + 1 + S.card,

because the new top contributes `1 + |S|` edges and nothing below it moves (`closure_code_insert`).  So the generating function
`s ↦ ∑_{t ∈ s} X ^ edgeSum t` multiplies by `X · (X + 1)^n` at each level — the `(X+1)^n` is the generalised three-state identity
`sum_pow_card_powerset` at `k = X`, summed over the `n` optional memberships.  Therefore

    ∑_{t ∈ chainLevel n} X ^ edgeSum t = X ^ n * (X + 1) ^ n.choose 2,

and reading off the coefficient of `X ^ (n + k)` — on the left a count of members, on the right `coeff_X_add_one_pow` — gives

    |{t ∈ chainLevel n : edgeSum t = n + k}| = (n.choose 2).choose k.

Two consequences are immediate and are recorded below: the extremes of the edge count on the fibre are attained **uniquely**
(`k = 0` and `k = C(n,2)` both give a count of `1`), and the fibre-level squeeze `n ≤ edgeSum t ≤ n + C(n,2)` is exactly the
global `width − 1 ≤ E ≤ C(width,2)` at `width = n + 1`.  Identifying the two extremal members with the Zermelo and von Neumann
numerals is the successor; `VON-E-201` measures that identification at `n ≤ 5`.
-/

@[expose] public section

namespace Von

open Polynomial

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The edge count of a code: the number of membership edges in its subtree closure, `Σ_v |kids v|`.  This is
`ZFSet.edgeCount` transported to the interned representation (the same quantity that `card_crossPairs_add_edges` calls
`Σ_v |kids v|`). -/
public noncomputable def edgeSum (t : ℕ) : ℕ := (closure t).sum fun v => (kids v).card

/-- The empty tree has no edges. -/
public theorem edgeSum_zero : edgeSum 0 = 0 := by
  rw [edgeSum, closure_zero, Finset.sum_singleton, kids_zero]
  simp

/-- **One level up costs exactly the new members plus one.**  Adding `S` to the children of `v` adds `|S| + 1` edges at the new
top and changes nothing below, because the new members are drawn from the closure of `v`. -/
public theorem edgeSum_code_insert {v : ℕ} {S : Finset ℕ} (hS : S ⊆ (closure v).erase v) :
    edgeSum (code (insert v S)) = edgeSum v + 1 + S.card := by
  have hSsub : S ⊆ closure v := hS.trans (Finset.erase_subset v (closure v))
  have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  have hwout : code (insert v S) ∉ closure v := by
    have hvkid : v ∈ kids (code (insert v S)) := by
      rw [kids_code]
      exact Finset.mem_insert_self v S
    have hlt : v < code (insert v S) := kid_lt hvkid
    intro hc
    have hle : code (insert v S) ≤ v := subtree_le (mem_closure_iff.mp hc)
    omega
  rw [edgeSum, closure_code_insert hSsub, Finset.sum_insert hwout, kids_code,
    Finset.card_insert_of_notMem hvS, edgeSum]
  omega

/-- **The generating function of the edge count on a chain level.**  The whole distribution is this one polynomial identity. -/
public theorem sum_pow_edgeSum (n : ℕ) :
    ∑ t ∈ chainLevel n, (Polynomial.X : ℕ[X]) ^ edgeSum t
      = (Polynomial.X : ℕ[X]) ^ n * ((Polynomial.X : ℕ[X]) + 1) ^ n.choose 2 := by
  induction n with
  | zero =>
      rw [chainLevel_zero, Finset.sum_singleton, edgeSum_zero, pow_zero,
        Nat.choose_eq_zero_of_lt (by omega : 0 < 2), pow_zero, mul_one]
  | succ n ih =>
      have hdisj : (chainLevel n : Set ℕ).PairwiseDisjoint chainStep := by
        intro v hv v' hv' hne
        exact chainStep_disjoint (isChainTop_of_mem_chainLevel n v hv)
          (isChainTop_of_mem_chainLevel n v' hv') hne
      have hstep : ∀ v ∈ chainLevel n,
          (∑ t ∈ chainStep v, (Polynomial.X : ℕ[X]) ^ edgeSum t)
            = (Polynomial.X : ℕ[X]) ^ edgeSum v
                * ((Polynomial.X : ℕ[X]) * ((Polynomial.X : ℕ[X]) + 1) ^ n) := by
        intro v hv
        have hct := isChainTop_of_mem_chainLevel n v hv
        have hcard : ((closure v).erase v).card = n := by
          have hvmem : v ∈ closure v := mem_closure_iff.mpr (Subtree.self v)
          rw [Finset.card_erase_of_mem hvmem, hct.2.2.2]
          omega
        have hinj : ∀ S ∈ ((closure v).erase v).powerset, ∀ S' ∈ ((closure v).erase v).powerset,
            code (insert v S) = code (insert v S') → S = S' := by
          intro S hS S' hS' heq
          rw [Finset.mem_powerset] at hS hS'
          have hins : insert v S = insert v S' := code_injective heq
          have hSne : v ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
          have hS'ne : v ∉ S' := fun h => (Finset.mem_erase.mp (hS' h)).1 rfl
          rw [← Finset.erase_insert hSne, ← Finset.erase_insert hS'ne, hins]
        have hterm : ∀ S ∈ ((closure v).erase v).powerset,
            (Polynomial.X : ℕ[X]) ^ edgeSum (code (insert v S))
              = (Polynomial.X : ℕ[X]) ^ edgeSum v
                  * ((Polynomial.X : ℕ[X]) * (Polynomial.X : ℕ[X]) ^ S.card) := by
          intro S hS
          rw [Finset.mem_powerset] at hS
          rw [edgeSum_code_insert hS, pow_add, pow_add, pow_one]
          ring
        rw [chainStep, Finset.sum_image hinj, Finset.sum_congr rfl hterm,
          ← Finset.mul_sum, ← Finset.mul_sum, sum_pow_card_powerset, hcard]
      rw [chainLevel_succ, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hstep,
        ← Finset.sum_mul, ih]
      have hch : (n + 1).choose 2 = n.choose 2 + n := by
        rw [show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ' n 1,
          Nat.choose_one_right, Nat.add_comm]
      rw [hch, pow_add, pow_succ]
      ring

/-- The coefficient of `X ^ m` in `∑_{t ∈ s} X ^ edgeSum t` counts the members of `s` with `edgeSum = m`. -/
public theorem coeff_sum_pow_edgeSum (s : Finset ℕ) (m : ℕ) :
    (∑ t ∈ s, (Polynomial.X : ℕ[X]) ^ edgeSum t).coeff m
      = (s.filter (fun t => edgeSum t = m)).card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih]
      by_cases h : edgeSum a = m
      · have hc : ((insert a s).filter (fun t => edgeSum t = m)).card
            = (s.filter (fun t => edgeSum t = m)).card + 1 := by
          rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem
            (fun hmem => ha (Finset.mem_filter.mp hmem).1)]
        rw [Polynomial.coeff_X_pow, if_pos h.symm, hc]
        omega
      · have hc : ((insert a s).filter (fun t => edgeSum t = m)).card
            = (s.filter (fun t => edgeSum t = m)).card := by
          rw [Finset.filter_insert, if_neg h]
        rw [Polynomial.coeff_X_pow, if_neg (fun h' => h h'.symm), hc]
        omega

/-- **The edge-count distribution on a chain-profile fibre is binomial.**  Exactly `C(C(n,2), k)` members of `chainLevel n`
have edge count `n + k` — `VON-C-000329`'s `(1+q)^C(n,2)`, proved. -/
public theorem card_filter_edgeSum (n k : ℕ) :
    ((chainLevel n).filter (fun t => edgeSum t = n + k)).card = (n.choose 2).choose k := by
  have h := congrArg (fun p : ℕ[X] => p.coeff (n + k)) (sum_pow_edgeSum n)
  rw [coeff_sum_pow_edgeSum] at h
  have hrhs : ((Polynomial.X : ℕ[X]) ^ n * ((Polynomial.X : ℕ[X]) + 1) ^ n.choose 2).coeff (n + k)
      = (n.choose 2).choose k := by
    rw [Nat.add_comm n k, Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_add_one_pow]
    simp
  rw [hrhs] at h
  simpa using h

/-- **Both extremes of the edge count on a fibre are attained uniquely.**  Exactly one member of `chainLevel n` has the minimum
edge count `n`, and exactly one has the maximum `n + C(n,2)` — the two ends of the binomial.  (Identifying them with the Zermelo
and von Neumann numerals is the successor; `VON-E-201` measures the identification.) -/
public theorem existsUnique_edgeSum_extremes (n : ℕ) :
    (∃! t, t ∈ chainLevel n ∧ edgeSum t = n) ∧
      (∃! t, t ∈ chainLevel n ∧ edgeSum t = n + n.choose 2) := by
  constructor
  · have h0 : ((chainLevel n).filter (fun t => edgeSum t = n)).card = 1 := by
      have := card_filter_edgeSum n 0
      rw [Nat.add_zero] at this
      rw [this, Nat.choose_zero_right]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h0
    have hamem : a ∈ (chainLevel n).filter (fun t => edgeSum t = n) := by
      rw [ha]
      exact Finset.mem_singleton_self a
    obtain ⟨hac, hae⟩ := Finset.mem_filter.mp hamem
    refine ⟨a, ⟨hac, hae⟩, ?_⟩
    intro b hb
    have hbmem : b ∈ (chainLevel n).filter (fun t => edgeSum t = n) := Finset.mem_filter.mpr hb
    rw [ha] at hbmem
    exact Finset.mem_singleton.mp hbmem
  · have h0 : ((chainLevel n).filter (fun t => edgeSum t = n + n.choose 2)).card = 1 := by
      rw [card_filter_edgeSum n (n.choose 2), Nat.choose_self]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h0
    have hamem : a ∈ (chainLevel n).filter (fun t => edgeSum t = n + n.choose 2) := by
      rw [ha]
      exact Finset.mem_singleton_self a
    obtain ⟨hac, hae⟩ := Finset.mem_filter.mp hamem
    refine ⟨a, ⟨hac, hae⟩, ?_⟩
    intro b hb
    have hbmem : b ∈ (chainLevel n).filter (fun t => edgeSum t = n + n.choose 2) := Finset.mem_filter.mpr hb
    rw [ha] at hbmem
    exact Finset.mem_singleton.mp hbmem

/-- The Zermelo numeral `sp n` is a member of the chain level `n`. -/
public theorem sp_mem_chainLevel (n : ℕ) : sp n ∈ chainLevel n := by
  induction n with
  | zero =>
      rw [chainLevel_zero]
      simp [sp]
  | succ n ih =>
      rw [chainLevel_succ, Finset.mem_biUnion]
      refine ⟨sp n, ih, ?_⟩
      rw [chainStep, Finset.mem_image]
      refine ⟨∅, by simp, ?_⟩
      simp [sp, code_singleton]

/-- **The Zermelo numeral has the minimal edge count**: `edgeSum (sp n) = n`.  With
`existsUnique_edgeSum_extremes` this identifies the minimum of the edge count on a chain-profile fibre. -/
public theorem edgeSum_sp (n : ℕ) : edgeSum (sp n) = n := by
  induction n with
  | zero => rw [sp]; exact edgeSum_zero
  | succ n ih =>
      have hcode : sp (n + 1) = code (insert (sp n) ∅) := by
        rw [← code_kids (sp (n + 1)), kids_sp_succ]
        simp [code_singleton, sp]
      rw [hcode, edgeSum_code_insert (by simp), ih]
      simp

/-- **The minimiser of the edge count on a chain-profile fibre is the Zermelo numeral.** -/
public theorem eq_sp_of_edgeSum_eq {n t : ℕ} (ht : t ∈ chainLevel n) (h : edgeSum t = n) :
    t = sp n := by
  obtain ⟨u, ⟨hu, hue⟩, huniq⟩ := existsUnique_edgeSum_extremes n |>.1
  have ht' : t ∈ chainLevel n ∧ edgeSum t = n := ⟨ht, h⟩
  have hsp : sp n ∈ chainLevel n ∧ edgeSum (sp n) = n := ⟨sp_mem_chainLevel n, edgeSum_sp n⟩
  rw [huniq t ht', huniq (sp n) hsp]

end Von
