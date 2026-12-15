/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ChainFibreEdge

set_option autoImplicit false

/-!
# The von Neumann numeral maximises the edge count on a chain-profile fibre

`VON-C-000371` proved the edge-count distribution on a chain-profile fibre and identified its **minimum**: the Zermelo numeral
`sp n` is the unique member with `edgeSum = n`.  This module identifies the **maximum**, which `VON-E-201` had measured.

The numeral is built in the code layer, without touching the `ZFSet` layer: a von Neumann numeral is the set of all smaller ones,
so its code satisfies

    numCode 0 = 0,   numCode (n+1) = code (insert (numCode n) (kids (numCode n)))

— add the numeral just built to the member set of the previous one.  Then `kids (numCode n)` is exactly `{numCode 0, …, numCode (n-1)}`
(`kids_numCode`), those nodes are all in the closure (`numCode_mem_closure`), and the recursion of `VON-C-000371` gives

    edgeSum (numCode n) = Σ_{k≤n} k = (n+1).choose 2 = n + n.choose 2,

the top of the binomial.  With `existsUnique_edgeSum_extremes` that is a characterisation: **the von Neumann numeral is the unique
maximiser**.  So the two classical encodings of `ℕ` are the two ends of the edge-count distribution on the chain-profile fibre —
the minimum proved at `VON-C-000371`, the maximum here.

`VON-E-201` checks the same two objects numerically (`edgeSum (sp n) = n`, `edgeSum (numCode n) = n(n+1)/2`, `n ≤ 5`, and the codes
`0, 1, 3, 11, 2059` are the library's von Neumann codes); the identification `numCode n = enc (vNum n)` is a value identity, and the
`kids` ↔ `elems` bridge that would prove it is the stated successor rather than a hidden hypothesis of this module.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The von Neumann numeral as an interned code: the members of `numCode (n+1)` are the members of `numCode n` together with
`numCode n` itself, so they are exactly the earlier numerals. -/
public def numCode : ℕ → ℕ
  | 0 => 0
  | n + 1 => code (insert (numCode n) (kids (numCode n)))

public theorem numCode_zero : numCode 0 = 0 := rfl

public theorem numCode_succ (n : ℕ) :
    numCode (n + 1) = code (insert (numCode n) (kids (numCode n))) := rfl

/-- The members of the `n`-th numeral are the earlier numerals: `kids (numCode n) = {numCode 0, …, numCode (n-1)}`. -/
public theorem kids_numCode (n : ℕ) : kids (numCode n) = (Finset.range n).image numCode := by
  induction n with
  | zero =>
      rw [numCode_zero, kids_zero]
      simp
  | succ n ih =>
      rw [numCode_succ, kids_code, ih, Finset.range_add_one, Finset.image_insert]

/-- Each numeral is smaller than the next, because it is one of its members. -/
public theorem numCode_lt (n : ℕ) : numCode n < numCode (n + 1) := by
  have hmem : numCode n ∈ kids (numCode (n + 1)) := by
    rw [numCode_succ, kids_code]
    exact Finset.mem_insert_self _ _
  exact kid_lt hmem

public theorem numCode_strictMono : StrictMono numCode := strictMono_nat_of_lt_succ numCode_lt

public theorem numCode_injective : Function.Injective numCode := numCode_strictMono.injective

/-- A numeral is not one of its own members. -/
public theorem numCode_notMem_kids (n : ℕ) : numCode n ∉ kids (numCode n) := by
  intro h
  exact absurd (kid_lt h) (lt_irrefl _)

/-- The closure of a numeral is the previous closure plus the numeral itself. -/
public theorem closure_numCode_succ (n : ℕ) :
    closure (numCode (n + 1)) = insert (numCode (n + 1)) (closure (numCode n)) := by
  rw [numCode_succ]
  exact closure_code_insert (kids_subset_closure (mem_closure_iff.mpr (Subtree.self _)))

/-- Every earlier numeral is in the closure: `k ≤ n → numCode k ∈ closure (numCode n)`. -/
public theorem numCode_mem_closure {k n : ℕ} (h : k ≤ n) : numCode k ∈ closure (numCode n) := by
  induction n with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp h
      subst hk
      exact mem_closure_iff.mpr (Subtree.self _)
  | succ n ih =>
      rcases Nat.lt_or_ge k (n + 1) with hlt | hge
      · rw [closure_numCode_succ]
        exact Finset.mem_insert_of_mem (ih (by omega))
      · have hk : k = n + 1 := by omega
        subst hk
        rw [closure_numCode_succ]
        exact Finset.mem_insert_self _ _

/-- The numeral is a member of the chain level with the same index. -/
public theorem numCode_mem_chainLevel (n : ℕ) : numCode n ∈ chainLevel n := by
  induction n with
  | zero =>
      rw [chainLevel_zero]
      simp [numCode_zero]
  | succ n ih =>
      rw [chainLevel_succ, Finset.mem_biUnion]
      refine ⟨numCode n, ih, ?_⟩
      rw [chainStep, Finset.mem_image]
      refine ⟨kids (numCode n), ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨fun hxx => numCode_notMem_kids n (hxx ▸ hx),
            kids_subset_closure (mem_closure_iff.mpr (Subtree.self _)) hx⟩
      · rw [numCode_succ]

/-- **The von Neumann numeral has the maximal edge count**: `edgeSum (numCode n) = (n+1).choose 2 = n + n.choose 2`. -/
public theorem edgeSum_numCode (n : ℕ) : edgeSum (numCode n) = (n + 1).choose 2 := by
  induction n with
  | zero =>
      rw [numCode_zero, edgeSum_zero]
      simp
  | succ n ih =>
      have hcard : (kids (numCode n)).card = n := by
        rw [kids_numCode, Finset.card_image_of_injOn (fun a _ b _ h => numCode_injective h), Finset.card_range]
      have hS : kids (numCode n) ⊆ (closure (numCode n)).erase (numCode n) := by
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨fun hxx => numCode_notMem_kids n (hxx ▸ hx),
            kids_subset_closure (mem_closure_iff.mpr (Subtree.self _)) hx⟩
      rw [numCode_succ, edgeSum_code_insert hS, ih, hcard]
      have hch : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
        rw [show (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 from
            Nat.choose_succ_succ' (n + 1) 1,
          Nat.choose_one_right, Nat.add_comm]
      rw [hch]
      omega

/-- **The maximiser of the edge count on a chain-profile fibre is the von Neumann numeral.** -/
public theorem eq_numCode_of_edgeSum_eq {n t : ℕ} (ht : t ∈ chainLevel n)
    (h : edgeSum t = n + n.choose 2) : t = numCode n := by
  obtain ⟨u, ⟨hu, hue⟩, huniq⟩ := existsUnique_edgeSum_extremes n |>.2
  have h1 : t ∈ chainLevel n ∧ edgeSum t = n + n.choose 2 := ⟨ht, h⟩
  have htop : (n + 1).choose 2 = n + n.choose 2 := by
    rw [show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ' n 1,
      Nat.choose_one_right]
  have h2 : numCode n ∈ chainLevel n ∧ edgeSum (numCode n) = n + n.choose 2 := by
    refine ⟨numCode_mem_chainLevel n, ?_⟩
    rw [edgeSum_numCode, htop]
  rw [huniq t h1, huniq (numCode n) h2]

/-- **The two classical encodings of `ℕ` are the two ends of the edge-count distribution on a chain-profile fibre.**  On
`chainLevel n` the edge count equals its minimum `n` exactly at the Zermelo numeral, and its maximum `n + C(n,2)` exactly at the von
Neumann numeral. -/
public theorem edgeSum_extremes_are_numerals (n : ℕ) :
    (∀ t ∈ chainLevel n, edgeSum t = n ↔ t = sp n) ∧
      (∀ t ∈ chainLevel n, edgeSum t = n + n.choose 2 ↔ t = numCode n) := by
  constructor
  · intro t ht
    constructor
    · intro h
      exact eq_sp_of_edgeSum_eq ht h
    · intro h
      rw [h]
      exact edgeSum_sp n
  · intro t ht
    constructor
    · intro h
      exact eq_numCode_of_edgeSum_eq ht h
    · intro h
      rw [h, edgeSum_numCode]
      rw [show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ' n 1,
        Nat.choose_one_right]

end Von
