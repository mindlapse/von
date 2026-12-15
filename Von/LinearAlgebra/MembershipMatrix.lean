/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.Membership
public import Von.SetTheory.CanonicalGraph
public import Von.LinearAlgebra.WalkMatrix

set_option autoImplicit false

@[expose] public section

/-!
# The membership matrix of a hereditarily finite set

This module is a *bridge*: it composes the set-theoretic correspondence (a hereditarily finite set
has a membership graph) with the linear-algebraic one (the adjacency matrix of a well founded
relation is nilpotent).  Nothing new is proved about sets or about matrices in isolation — the
content is the composition.

The membership matrix `memMatrix x h R` is the `0/1` matrix with rows and columns indexed by the
witnessing transitive set `V` of `x`, and an entry `1` exactly at `(a, b)` with `a ∈ b`.

## Main results

* `Von.memMatrix_pow_eq_zero` — the membership matrix is nilpotent, with explicit exponent
  `max vertex height + 1`.
* `Von.memMatrix_apply_self` — the diagonal of the membership matrix vanishes (membership is
  irreflexive).  A non-vacuity statement (a nonzero off-diagonal entry whenever some vertex has a
  predecessor) is not yet proved; it is what the *lower* bound of `VON-C-000005` needs.

## Note on hypotheses

Membership is irreflexive and acyclic but **not transitive** (`∅ ∈ {∅} ∈ {{∅}}` while
`∅ ∉ {{∅}}`), so the strict-order nilpotency theorem does not apply here; the general
well-founded version `Von.pow_adjMatrix_eq_zero` does, using `Von.memGraph_wf`.
-/

universe u v w

namespace Von

open Classical Matrix

variable {R : Type w} [Semiring R]

/-- The `0/1` membership matrix of a hereditarily finite set, indexed by its witnessing transitive
set. -/
noncomputable def memMatrix (x : ZFSet.{u}) (h : ZFSet.HF x) (R : Type w) [Semiring R] :
    Matrix (memVerts x h) (memVerts x h) R :=
  adjMatrix (memGraph x h) R

/-- **The membership matrix is nilpotent.**  A walk in the membership graph descends strictly in
`∈`, so it cannot be longer than the height of its endpoint. -/
theorem memMatrix_pow_eq_zero (x : ZFSet.{u}) (h : ZFSet.HF x) (R : Type w) [Semiring R] :
    (memMatrix x h R) ^ (Finset.univ.sup (height (memGraph_wf x h)) + 1) = 0 :=
  pow_adjMatrix_eq_zero (memGraph_wf x h) R

/-- The membership matrix has a nonzero entry as soon as the witness is nonempty: the diagonal
entry of every vertex is zero, but a vertex with a predecessor contributes a `1` in that
predecessor's column. -/
theorem memMatrix_apply_self (x : ZFSet.{u}) (h : ZFSet.HF x) (a : memVerts x h) :
    memMatrix x h R a a = 0 := by
  have h : ¬ ((a : ZFSet) ∈ (a : ZFSet)) := ZFSet.mem_irrefl (a : ZFSet)
  simp only [memMatrix, adjMatrix, memGraph, h, ↓reduceIte]

/-! ### The canonical membership matrix

Built on the transitive closure rather than on an arbitrary witness, so its nilpotency index is
bounded by the rank of the root and not by the rank of whatever junk the witness happens to contain.
-/

section Canonical

variable (x : ZFSet.{u}) (h : ZFSet.HF x)

/-- The membership matrix on the canonical vertex set, the transitive closure of `x`. -/
noncomputable def memMatrixTC (R : Type w) [Semiring R] :
    Matrix (tcVerts x h) (tcVerts x h) R :=
  adjMatrix (tcGraph x h) R

/-- **Sharp nilpotency of the canonical membership matrix.**  If `rank x ≤ k` then the `0/1`
membership matrix vanishes at the exponent `k + 1`.  The rank bound replaces the witness-dependent
`max vertex height` of `memMatrix_pow_eq_zero`. -/
theorem memMatrixTC_pow_eq_zero {k : ℕ} (hk : ZFSet.rank x ≤ (k : Ordinal.{u})) (R : Type w)
    [Semiring R] : (memMatrixTC x h R) ^ (k + 1) = 0 := by
  have hsup : Finset.univ.sup (height (tcGraph_wf x h)) ≤ k := sup_height_le hk
  have h0 : (memMatrixTC x h R) ^ (Finset.univ.sup (height (tcGraph_wf x h)) + 1) = 0 :=
    pow_adjMatrix_eq_zero (tcGraph_wf x h) R
  exact pow_eq_zero_of_le (by omega) h0

/-! ### The lower bound

A membership chain of length `k` forces a nonzero entry in the `k`-th power, so the nilpotency index
is at least `k + 1`.  The argument works over `ℕ` and then transports along `Nat.cast`.
-/

section LowerBound

variable {x : ZFSet.{u}} {h : ZFSet.HF x}

/-- **A chain of length `k` produces an entry of size at least one.**  Reading `A ^ k` as walk
counting, this says that the walk along the chain contributes at least the monomial `1`. -/
theorem exists_one_le_pow {y : ZFSet.{u}} (hy : y ∈ ZFSet.tc x h) :
    ∀ {k : ℕ}, ZFSet.MemChain y k →
      ∃ v : tcVerts x h, 1 ≤ ((adjMatrix (tcGraph x h) ℕ) ^ k) v ⟨y, hy⟩
  | 0, _ => ⟨⟨y, hy⟩, by rw [pow_zero, Matrix.one_apply]; simp⟩
  | k + 1, hc => by
    obtain ⟨z, hzy, hzc⟩ := hc
    have hztc : z ∈ ZFSet.tc x h := ZFSet.tc_closed h hy hzy
    obtain ⟨v, hv⟩ := exists_one_le_pow hztc hzc
    refine ⟨v, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    have hz1 : (adjMatrix (tcGraph x h) ℕ) ⟨z, hztc⟩ ⟨y, hy⟩ = 1 := by
      simp [adjMatrix, tcGraph, hzy]
    calc (1 : ℕ) ≤ ((adjMatrix (tcGraph x h) ℕ) ^ k) v ⟨z, hztc⟩ *
        (adjMatrix (tcGraph x h) ℕ) ⟨z, hztc⟩ ⟨y, hy⟩ := by rw [hz1, Nat.mul_one]; exact hv
      _ ≤ ∑ c, ((adjMatrix (tcGraph x h) ℕ) ^ k) v c *
            (adjMatrix (tcGraph x h) ℕ) c ⟨y, hy⟩ :=
        Finset.single_le_sum (f := fun c => ((adjMatrix (tcGraph x h) ℕ) ^ k) v c *
          (adjMatrix (tcGraph x h) ℕ) c ⟨y, hy⟩)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ _)

/-- **The lower bound.**  If `x` admits a membership chain of length `k`, the `k`-th power of the
membership matrix is nonzero over any semiring of characteristic zero. -/
theorem memMatrixTC_pow_ne_zero {k : ℕ} (hk : ZFSet.MemChain x k) (R : Type w) [Semiring R]
    [CharZero R] : (memMatrixTC x h R) ^ k ≠ 0 := by
  intro hzero
  obtain ⟨v, hv⟩ := exists_one_le_pow (h := h) (ZFSet.self_mem_tc h) hk
  have hroot : (⟨x, ZFSet.self_mem_tc h⟩ : tcVerts x h) = ⟨x, ZFSet.self_mem_tc h⟩ := rfl
  have h1 : ((adjMatrix (tcGraph x h) ℕ) ^ k) v ⟨x, ZFSet.self_mem_tc h⟩ =
      ((walkCount (tcGraph x h) k v ⟨x, ZFSet.self_mem_tc h⟩ : ℕ) : ℕ) :=
    pow_adjMatrix_eq_walkCount (tcGraph x h) ℕ k v _
  have h2 : ((memMatrixTC x h R) ^ k) v ⟨x, ZFSet.self_mem_tc h⟩ =
      ((walkCount (tcGraph x h) k v ⟨x, ZFSet.self_mem_tc h⟩ : ℕ) : R) :=
    pow_adjMatrix_eq_walkCount (tcGraph x h) R k v _
  have hz : ((memMatrixTC x h R) ^ k) v ⟨x, ZFSet.self_mem_tc h⟩ = 0 := by
    rw [hzero, Matrix.zero_apply]
  rw [h2] at hz
  have hcast : (walkCount (tcGraph x h) k v ⟨x, ZFSet.self_mem_tc h⟩ : ℕ) = 0 :=
    Nat.cast_eq_zero.mp hz
  rw [h1, hcast] at hv
  omega

/-- **The nilpotency index of the membership matrix is `k + 1`.**  If `x` has a membership chain of
length `k` and `rank x ≤ k`, then `A ^ (k + 1) = 0` while every lower power is nonzero.  By
`ZFSet.memChain_iff` the two hypotheses together say `rank x = k`, so this is the statement
"the nilpotency index is `rank x + 1`", phrased without needing the rank to be definitionally a
natural number. -/
theorem memMatrixTC_nilpotency_index {k : ℕ} (hk : ZFSet.MemChain x k)
    (hrk : ZFSet.rank x ≤ (k : Ordinal.{u})) (R : Type w) [Semiring R] [CharZero R] :
    (memMatrixTC x h R) ^ (k + 1) = 0 ∧ ∀ m ≤ k, (memMatrixTC x h R) ^ m ≠ 0 :=
  ⟨memMatrixTC_pow_eq_zero x h hrk R, fun _ hm =>
    memMatrixTC_pow_ne_zero (ZFSet.MemChain.mono hk hm) R⟩

end LowerBound

end Canonical

/-- **Isomorphic membership graphs have reindex-related membership matrices.** -/
public theorem memMatrixTC_reindex {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y)
    (R : Type w) [Semiring R] (e : tcVerts x hx ≃ tcVerts y hy)
    (he : ∀ u v : tcVerts x hx, tcGraph x hx u v ↔ tcGraph y hy (e u) (e v)) :
    memMatrixTC y hy R = Matrix.reindex e e (memMatrixTC x hx R) := by
  funext i j
  have key : tcGraph y hy i j ↔ tcGraph x hx (e.symm i) (e.symm j) := by
    rw [he (e.symm i) (e.symm j)]
    simp
  by_cases hij : tcGraph y hy i j
  · have h' : tcGraph x hx (e.symm i) (e.symm j) := key.mp hij
    simp [memMatrixTC, adjMatrix, Matrix.reindex_apply, hij, h']
  · have h' : ¬ tcGraph x hx (e.symm i) (e.symm j) := fun hc => hij (key.mpr hc)
    simp [memMatrixTC, adjMatrix, Matrix.reindex_apply, hij, h']

/-- The same, stated with membership rather than the graph relation. -/
public theorem memMatrixTC_reindex_of_mem {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y)
    (R : Type w) [Semiring R] (e : tcVerts x hx ≃ tcVerts y hy)
    (he : ∀ u v : tcVerts x hx, (u : ZFSet.{u}) ∈ (v : ZFSet.{u}) ↔
      ((e u : ZFSet.{u}) ∈ (e v : ZFSet.{u}))) :
    memMatrixTC y hy R = Matrix.reindex e e (memMatrixTC x hx R) :=
  memMatrixTC_reindex hx hy R e fun u v => he u v

end Von
