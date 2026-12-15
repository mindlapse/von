/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.Ackermann
public import Von.SetTheory.RankTower
public import Von.GraphTheory.NumeralFibre

set_option autoImplicit false

/-!
# The missing composition: `kids` of a code are the codes of its members

The code layer (`InternedTree`) reasons about `kids`, `closure`, `profile`, `edgeSum`; the set layer (`Ackermann`) reasons about
`codes`, `elems`, `enc`.  They count the same edges and nothing connected them.  This module supplies the bridge,

    kids_enc : kids (enc x hx) = codes hx,

and its first consequences.  `bitIndices_enc` already says that the bit positions of `enc x` are `codes hx`; the bridge is the
observation that `kids` *is* the bit-position set — invisible across a `module` boundary until `kids` is marked `@[expose]`.

With the bridge, the code-layer numerals of `VON-C-000373` become the set-layer numerals: `numCode n = enc (vNum n)`, so the extremal
biconditional is a statement about `ZFSet` numerals rather than about an opaque recursion.  The Zermelo side is one line shorter,
because `chain` and `sp` satisfy the same recursion (`enc (chain r) = sp r`).
-/

@[expose] public section

namespace Von

universe u

/-- **The bridge**: the children of the code of `x` are the codes of the members of `x`. -/
public theorem kids_enc {x : ZFSet.{u}} (hx : ZFSet.HF x) : kids (enc x hx) = codes hx := by
  rw [kids, bitIndices_enc]

/-- The bridge in membership form, which is the shape the proofs below use. -/
public theorem mem_kids_enc {x : ZFSet.{u}} (hx : ZFSet.HF x) {k : ℕ} :
    k ∈ kids (enc x hx) ↔ ∃ (y : ZFSet.{u}) (_ : y ∈ x) (hy : ZFSet.HF y), enc y hy = k := by
  rw [kids_enc]
  exact mem_codes

/-- The children of the code of a von Neumann numeral are the codes of the earlier numerals. -/
public theorem codes_vNum_succ (n : ℕ) :
    codes (vNum_hf.{u} (n + 1)) = insert (enc (vNum.{u} n) (vNum_hf.{u} n)) (codes (vNum_hf.{u} n)) := by
  ext k
  rw [Finset.mem_insert, mem_codes, mem_codes]
  constructor
  · rintro ⟨y, hy, hy', hk⟩
    rw [vNum_mem_iff (n + 1) y] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · refine Or.inr ⟨vNum.{u} j, (vNum_mem_iff n (vNum.{u} j)).mpr ⟨j, hlt, rfl⟩, vNum_hf.{u} j, ?_⟩
      rw [enc_proof_irrel hy' (vNum_hf.{u} j)] at hk
      exact hk
    · subst heq
      refine Or.inl ?_
      rw [enc_proof_irrel hy' (vNum_hf.{u} j)] at hk
      exact hk.symm
  · intro hcase
    rcases hcase with hk0 | ⟨y, hy, hy', hk⟩
    · refine ⟨vNum n, ?_, vNum_hf n, hk0.symm⟩
      exact (vNum_mem_iff (n + 1) (vNum n)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := (vNum_mem_iff n y).mp hy
      refine ⟨vNum j, ?_, vNum_hf j, hk⟩
      exact (vNum_mem_iff (n + 1) (vNum j)).mpr ⟨j, by omega, rfl⟩

/-- **The code-layer numeral is the von Neumann numeral.** -/
public theorem numCode_eq_enc_vNum (n : ℕ) : numCode n = enc (vNum.{u} n) (vNum_hf.{u} n) := by
  induction n with
  | zero => exact enc_empty.symm
  | succ n ih =>
      rw [numCode_succ]
      have hkids : kids (enc (vNum.{u} (n + 1)) (vNum_hf.{u} (n + 1)))
          = insert (numCode n) (kids (numCode n)) := by
        rw [kids_enc, codes_vNum_succ, ih, kids_enc]
      rw [← hkids, code_kids]

/-- `EncTower` and `sp` satisfy the same recursion. -/
public theorem EncTower_eq_sp : ∀ r : ℕ, EncTower r = sp r
  | 0 => by rw [EncTower_zero]; rfl
  | r + 1 => by rw [EncTower_succ, EncTower_eq_sp r]; rfl

/-- **The Zermelo side**: `chain` and `sp` satisfy the same recursion, so their codes agree. -/
public theorem enc_chain_eq_sp (r : ℕ) : enc (chain r) (chain_hf r) = sp r := by
  rw [chain_enc, EncTower_eq_sp]

/-- The von Neumann numeral's code is in the chain-profile fibre. -/
public theorem enc_vNum_mem_chainLevel (n : ℕ) : enc (vNum.{u} n) (vNum_hf.{u} n) ∈ chainLevel n := by
  rw [← numCode_eq_enc_vNum]
  exact numCode_mem_chainLevel n

/-- The Zermelo numeral's code is in the chain-profile fibre. -/
public theorem enc_chain_mem_chainLevel (r : ℕ) : enc (chain r) (chain_hf r) ∈ chainLevel r := by
  rw [enc_chain_eq_sp]
  exact sp_mem_chainLevel r

/-- The von Neumann numeral's code has the maximal edge count. -/
public theorem edgeSum_enc_vNum (n : ℕ) : edgeSum (enc (vNum.{u} n) (vNum_hf.{u} n)) = (n + 1).choose 2 := by
  rw [← numCode_eq_enc_vNum]
  exact edgeSum_numCode n

/-- The Zermelo numeral's code has the minimal edge count. -/
public theorem edgeSum_enc_chain (r : ℕ) : edgeSum (enc (chain r) (chain_hf r)) = r := by
  rw [enc_chain_eq_sp]
  exact edgeSum_sp r

/-- **The extremal biconditional in set terms**: on the chain-profile fibre the edge count equals its minimum exactly at the code of
the Zermelo numeral, and its maximum exactly at the code of the von Neumann numeral. -/
public theorem edgeSum_extremes_are_numerals_enc (n : ℕ) :
    (∀ t ∈ chainLevel n, edgeSum t = n ↔ t = enc (chain n) (chain_hf n)) ∧
      (∀ t ∈ chainLevel n, edgeSum t = n + n.choose 2 ↔ t = enc (vNum.{u} n) (vNum_hf.{u} n)) := by
  obtain ⟨h1, h2⟩ := edgeSum_extremes_are_numerals n
  constructor
  · intro t ht
    rw [h1 t ht, enc_chain_eq_sp]
  · intro t ht
    rw [h2 t ht, numCode_eq_enc_vNum]

end Von
