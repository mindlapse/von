/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.CodeLevel
public import Von.LinearAlgebra.WalkMatrix

/-!
# The chain ladder is the column sum of the adjacency matrix's powers

`VON-P-020` built the ladder `chainCount r v` — chains of `r + 1` nodes topped at `v`, counted recursively over `kids` — as a graph-theoretic object.
`WalkMatrix` built the `0/1` adjacency matrix and proved that its powers count walks. This file composes the two, and it does so **for an arbitrary
`LevelFamily`**, because nothing in the argument looks at the code layer beyond `kids_lt`:

    levelFamily_chainCount_eq_sum_walkCount (F) : F.chainCount r v = Σ_c walkCount (edgeOf F n) r c v
    chainMatrix_colsum (F)                      : Σ_c (A_F ^ r) c v = F.chainCount r v

A chain of `r + 1` nodes topped at `v` has a unique bottom and a forced order (levels strictly decrease along it), so it *is* a walk of length `r` ending at
`v`; conversely every such walk is strictly decreasing, so no vertex repeats and its vertex set is a chain.

## Why the general statement is the one to want

The deficit programme of `VON-P-019`/`VON-P-020` compares two families on the same nodes: the code layer and the **level-full** family of its height. Both are
`LevelFamily`s, so both have a ladder, a relation, an adjacency matrix and a column-sum identity — and the deficit is their difference:

    deficit_eq_colsum_sub : Σ_c (A_levelFull ^ r) c v − Σ_c (A_code ^ r) c v
                              = levelFull.chainCount r v − code.chainCount r v

One theorem, two instantiations, and the quantitative programme becomes linear algebra. `codeChainCount_pos_iff` (`VON-C-000433`) correspondingly says that
column `v` of `A ^ r` is nonzero exactly for `r ≤ H v` — the nilpotency index at a vertex, which is the conclusion `VON-C-000009` reaches for the
set-theoretic membership matrix by a proof sharing no step with this one.

The code-specific forms are corollaries and keep their original names, because the records cite them.

## Implementation note

`sum_walkCount_succ` is stated for `Fin (n+1)` rather than generically in the index type. A version generic in `α` elaborates its `DecidableEq` argument as
`propDecidable` while a goal at `Fin (n+1)` gets `instDecidableEqFin`; the two `walkCount` terms then differ syntactically, `rw` fails, and the error is an
instance-shaped type mismatch in a place where the mathematics is correct (`VON-C-000434`).
-/

set_option autoImplicit false

@[expose] public section

namespace Von

open Classical Matrix

universe u

/-- The code layer's height. `CodeLevel` declares this as a *local* notation, which does not cross a module boundary — without it the identifier is
auto-bound as a free implicit variable and `levelFull H` silently means `levelFull` of an arbitrary height (`VON-C-000437`). -/
local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The edge relation of a level family on the vertex set `{0, …, n}`: `a` is a child of `b`. -/
public def edgeOf (F : LevelFamily) (n : ℕ) (a b : Fin (n + 1)) : Prop := (a : ℕ) ∈ F.kids (b : ℕ)

public instance edgeOfDecidable (F : LevelFamily) (n : ℕ) : DecidableRel (edgeOf F n) := fun a b => by
  unfold edgeOf; infer_instance

/-- The code layer's edge relation, named as before for the records that cite it. -/
public def codeEdge (n : ℕ) (a b : Fin (n + 1)) : Prop := edgeOf codeFamily n a b

public instance codeEdgeDecidable (n : ℕ) : DecidableRel (codeEdge n) := fun a b => by
  unfold codeEdge; infer_instance

/-- **One step of the walk count, summed over the source.** The walks of length `r+1` ending at `j` are the walks of length `r` ending at `k` times the edge
`k → j`, summed over `k`. -/
public theorem sum_walkCount_succ (F : LevelFamily) (n r : ℕ) (j : Fin (n + 1)) :
    (Finset.univ.sum fun c : Fin (n + 1) => walkCount (edgeOf F n) (r + 1) c j)
      = Finset.univ.sum fun k : Fin (n + 1) =>
          (if edgeOf F n k j then 1 else 0) * (Finset.univ.sum fun c => walkCount (edgeOf F n) r c k) := by
  simp only [walkCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, mul_comm]

/-- The indicator over `Fin (n+1)` collapses to a sum over the child set, since every child of `v ≤ n` is a vertex of the bound (`kids_lt`). -/
public theorem sum_ite_kids (F : LevelFamily) (n v : ℕ) (hv : v ≤ n) (f : ℕ → ℕ) :
    (Finset.univ.sum fun k : Fin (n + 1) => (if (k : ℕ) ∈ F.kids v then 1 else 0) * f (k : ℕ))
      = (F.kids v).sum f := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k ∈ F.kids v then 1 else 0) * f k) (n + 1)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem]
  rw [Finset.inter_eq_right.mpr]
  intro k hk
  rw [Finset.mem_range]
  have := F.kids_lt v k hk
  omega

/-- **The ladder of any level family counts walks.** -/
public theorem levelFamily_chainCount_eq_sum_walkCount (F : LevelFamily) (n r v : ℕ) (hv : v ≤ n) :
    F.chainCount r v
      = (Finset.univ : Finset (Fin (n + 1))).sum
          (fun c => walkCount (edgeOf F n) r c ⟨v, by omega⟩) := by
  induction r generalizing v with
  | zero =>
      simp only [LevelFamily.chainCount_zero, walkCount]
      symm
      rw [Finset.sum_ite_eq']
      simp
  | succ r ih =>
      rw [LevelFamily.chainCount_succ]
      symm
      refine (sum_walkCount_succ F n r (⟨v, by omega⟩ : Fin (n + 1))).trans ?_
      have hstep : ∀ k : Fin (n + 1),
          (if edgeOf F n k ⟨v, by omega⟩ then 1 else 0)
            * (Finset.univ.sum fun c => walkCount (edgeOf F n) r c k)
          = (if (k : ℕ) ∈ F.kids v then 1 else 0) * F.chainCount r (k : ℕ) := by
        intro k
        rw [ih (k : ℕ) (by omega)]
        rfl
      rw [Finset.sum_congr rfl fun k _ => hstep k]
      exact sum_ite_kids F n v hv (fun k => F.chainCount r k)

/-- **The ladder is the column sums of the adjacency matrix's powers**, for any level family. -/
public theorem chainMatrix_colsum (F : LevelFamily) (n r v : ℕ) (hv : v ≤ n) (R : Type u) [Semiring R] :
    (Finset.univ.sum fun c : Fin (n + 1) => (adjMatrix (edgeOf F n) R ^ r) c ⟨v, by omega⟩)
      = (F.chainCount r v : R) := by
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
    pow_adjMatrix_eq_walkCount (edgeOf F n) R r c (⟨v, by omega⟩ : Fin (n + 1)))]
  rw [← Nat.cast_sum, levelFamily_chainCount_eq_sum_walkCount F n r v hv]

/-- **The code ladder counts walks** — the code-specific form of `levelFamily_chainCount_eq_sum_walkCount`. -/
public theorem codeChainCount_eq_sum_walkCount (n r v : ℕ) (hv : v ≤ n) :
    codeChainCount r v
      = (Finset.univ : Finset (Fin (n + 1))).sum
          (fun c => walkCount (codeEdge n) r c ⟨v, by omega⟩) := by
  rw [← codeFamily_chainCount]
  exact levelFamily_chainCount_eq_sum_walkCount codeFamily n r v hv

/-- **The code ladder is the column sums of its adjacency matrix's powers.** -/
public theorem adjMatrix_pow_colsum (n r v : ℕ) (hv : v ≤ n) (R : Type u) [Semiring R] :
    (Finset.univ.sum fun c : Fin (n + 1) => (adjMatrix (codeEdge n) R ^ r) c ⟨v, by omega⟩)
      = (codeChainCount r v : R) := by
  rw [← codeFamily_chainCount]
  exact chainMatrix_colsum codeFamily n r v hv R

/-- **The deficit, as a difference of two column sums.** The level-full count and the code count are the column sums of two adjacency matrices on the same
vertices, so their difference — the deficit of `VON-C-000417` — is the difference of those column sums. -/
public theorem deficit_eq_colsum_sub (n r v : ℕ) (hv : v ≤ n) (R : Type u) [Ring R] :
    (Finset.univ.sum fun c : Fin (n + 1) => (adjMatrix (edgeOf (levelFull H) n) R ^ r) c ⟨v, by omega⟩)
        - (Finset.univ.sum fun c : Fin (n + 1) => (adjMatrix (edgeOf codeFamily n) R ^ r) c ⟨v, by omega⟩)
      = (((levelFull H).chainCount r v : ℕ) : R) - ((codeFamily.chainCount r v : ℕ) : R) := by
  rw [chainMatrix_colsum (levelFull H) n r v hv R, chainMatrix_colsum codeFamily n r v hv R]

/-! ### Nilpotency, transported

`pow_adjMatrix_eq_zero` says a well-founded relation's adjacency matrix is nilpotent with exponent the maximum height plus one. Since `edgeOf F n` is
well founded by `kids_lt`, that fact applies to **every** level family, and through `chainMatrix_colsum` it becomes a statement about the ladder: a rung above
every vertex height is empty. The code-layer version (`codeChainCount_eq_zero_of_lt`, `VON-C-000433`) proved this by a pigeonhole on heights; this proves it by
nilpotency and applies to any family (`VON-C-000436`).
-/

/-- The edge relation of a level family on a finite vertex set is well founded: it is a subrelation of the ambient order on `ℕ`, by `kids_lt`. -/
public theorem wellFounded_edgeOf (F : LevelFamily) (n : ℕ) : WellFounded (edgeOf F n) := by
  refine Subrelation.wf (fun {a b} h => ?_) (InvImage.wf (fun a : Fin (n + 1) => (a : ℕ)) Nat.lt_wfRel.wf)
  exact F.kids_lt (b : ℕ) (a : ℕ) h

/-- **The adjacency matrix of a level family is nilpotent**, with exponent the maximum height of its vertices plus one. Nothing about the code layer enters. -/
public theorem adjMatrix_edgeOf_pow_eq_zero (F : LevelFamily) (n : ℕ) (R : Type u) [Semiring R] :
    (adjMatrix (edgeOf F n) R) ^ (Finset.univ.sup (height (wellFounded_edgeOf F n)) + 1) = 0 :=
  pow_adjMatrix_eq_zero (wellFounded_edgeOf F n) R

/-- **A rung above every vertex height is empty, for every level family.** The matrix power vanishes, so its column sum does, so the ladder count does — by
`chainMatrix_colsum`. -/
public theorem chainCount_eq_zero_of_sup_lt (F : LevelFamily) (n r v : ℕ) (hv : v ≤ n)
    (hr : Finset.univ.sup (height (wellFounded_edgeOf F n)) < r) :
    F.chainCount r v = 0 := by
  have hnil := adjMatrix_edgeOf_pow_eq_zero F n ℕ
  have hpow : (adjMatrix (edgeOf F n) ℕ) ^ r = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, r = Finset.univ.sup (height (wellFounded_edgeOf F n)) + 1 + d :=
      ⟨r - (Finset.univ.sup (height (wellFounded_edgeOf F n)) + 1), by omega⟩
    rw [hd, pow_add, hnil, zero_mul]
  have hcol := chainMatrix_colsum F n r v hv ℕ
  rw [hpow] at hcol
  simp only [Matrix.zero_apply, Finset.sum_const_zero] at hcol
  exact Nat.cast_eq_zero.mp hcol.symm

/-- **The exact nilpotency index of the code layer's adjacency matrix.** `A ^ r` vanishes **exactly** when `r` exceeds every height in the bound:

    (A ^ r = 0) ↔ ∀ v ≤ n, H v < r

So the nilpotency index is `max H + 1`, and this is an equivalence rather than an upper bound — the spectral form of the triangle (`VON-C-000433`), obtained
without the pigeonhole of `chainCount_eq_zero_of_lt`: the forward direction reads a nonzero ladder count off a nonzero column, the reverse direction uses that
a sum of naturals vanishes only when every term does. -/
public theorem adjMatrix_codeEdge_pow_eq_zero_iff (n r : ℕ) :
    (adjMatrix (codeEdge n) ℕ) ^ r = 0 ↔ ∀ v ≤ n, H v < r := by
  constructor
  · intro hzero v hv
    by_contra hnot
    rw [not_lt] at hnot
    have hpos : 0 < codeChainCount r v := (codeChainCount_pos_iff).mpr hnot
    have hcol := adjMatrix_pow_colsum n r v hv ℕ
    have hz : (Finset.univ.sum fun c : Fin (n + 1) =>
        (adjMatrix (codeEdge n) ℕ ^ r) c ⟨v, by omega⟩) = 0 := by
      rw [hzero]
      simp
    rw [hz] at hcol
    have hzero' : codeChainCount r v = 0 := by simpa using hcol.symm
    omega
  · intro h
    ext c v
    have hv : (v : ℕ) ≤ n := by omega
    have hcol := adjMatrix_pow_colsum n r (v : ℕ) hv ℕ
    have hzero : codeChainCount r (v : ℕ) = 0 :=
      codeChainCount_eq_zero_of_lt (h (v : ℕ) hv)
    rw [hzero, Nat.cast_zero] at hcol
    have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ (adjMatrix (codeEdge n) ℕ ^ r) x v := fun x _ => Nat.zero_le _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hcol c (Finset.mem_univ c)
    simpa using this

end Von
