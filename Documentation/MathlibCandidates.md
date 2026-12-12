# Lemmas suitable for upstreaming to Mathlib

Two declarations in `Von/` are general mathematics with no hereditarily finite set in sight. Per §13 they should be offered upstream
rather than kept as private scaffolding. Recorded here with enough context to file an issue.

## 1. `Von.exists_natCast_of_le` — every ordinal at most a natural number is a natural number

```lean
public theorem exists_natCast_of_le {o : Ordinal.{u}} :
    ∀ (N : ℕ), o ≤ (N : Ordinal.{u}) → ∃ i ≤ N, o = (i : Ordinal.{u})
```

**Why general.**No set theory, no finiteness assumption beyond the natural bound. Proof: induction on `N`; below a successor an ordinal
is at most its predecessor, and the case `o = ↑(N+1)` is immediate.

**Why it should exist.** `Ordinal.toNat` is not available in this Mathlib (`Mathlib/SetTheory/Ordinal`), so the natural question "which
ordinals are `↑n`?" has no direct answer; this lemma supplies it for bounded ordinals in the form most proofs want.

**Where it is used.** `Von.exists_rank_eq_natCast` (hereditarily finite sets have natural rank), `Von.rank_eq_card_sub_one_of_distinct`
(the proved half of the sharpness criterion).

## 2. `Von.exists_coord_inj` and `Von.card_zero_one_le` — the projection lemma and the `2^r` bound

```lean
public theorem exists_coord_inj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℚ (ι → ℚ)) :
    ∀ r, Module.finrank ℚ W ≤ r → ∃ J : Finset ι, J.card ≤ r ∧ ∀ v ∈ W, (∀ j ∈ J, v j = 0) → v = 0

public theorem card_zero_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℚ (ι → ℚ)) (r : ℕ) (hW : Module.finrank ℚ W ≤ r)
    (S : Finset (ι → ℚ)) (hS : ∀ v ∈ S, v ∈ W) (h01 : ∀ v ∈ S, ∀ i, v i = 0 ∨ v i = 1) :
    S.card ≤ 2 ^ r
```

**Why general.**A statement about finite-dimensional rational vector spaces and zero-one vectors; no sets, no graphs. Proof: greedy
choice of coordinates (each step drops the finrank of the subspace of vectors vanishing there); then a zero-one vector is determined by
the set of chosen coordinates where it equals `1`, so `S` injects into the powerset of `J`.

**Sharp**, so it is the right constant: `span{e_{2i} + e_{2i+1} : i < k} ⊆ ℚ^{2k}` has finrank `k` and exactly `2^k` zero-one vectors.

**Possible generality.**The hypothesis `ℚ` can be weakened to any field (the argument uses only that a nonzero vector has a nonzero
coordinate); `DecidableEq ι` is needed only for the `Finset` machinery.

**Where it is used.** `Von.width_le_two_pow_rank`, i.e. `|tc x| ≤ 2 ^ rank(A)` for the membership matrix.

## Status

Not yet filed. tracks it. The declarations are audited (axioms `propext, Classical.choice, Quot.sound`) and live in
`Von/LinearAlgebra/MatrixEdgeCount.lean` and `Von/LinearAlgebra/ZeroOneLemma.lean` respectively. (`exists_natCast_of_le` ought to
live in a set-theory module; it currently sits where it was first needed — a tidy-up for .)
