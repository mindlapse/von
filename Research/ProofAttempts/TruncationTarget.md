# Formalisation target / — the truncation and the counting bound

Not yet compiled. This file is a *stated goal plus proof plan*, so the next iteration starts from an exact target rather than a memory of one.
Nothing here is asserted as verified.

## The lemma that carries both

Both paper theorems rest on one Lean-level fact:

```lean
-- if every rank level is a singleton, the kernel is one-dimensional
theorem finrank_ker_memMatrixTC_eq_one
    (h : ZFSet.MemChain x)  -- the existing hypothesis name in this development
    (hinj : ∀ v ∈ tc x, ∀ w ∈ tc x, ZFSet.rank v = ZFSet.rank w → v = w) :
    Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) = 1
```

## Plan

1. **Membership of `e_∅`.** `memMatrixTC_mulVec_single_empty` (already audited) gives `A *ᵥ (Pi.single ∅ 1) = 0`, so the kernel is nonempty
   and `1 ≤ finrank`.
2. **Support at rank 0.** Let `c` satisfy `A *ᵥ c = 0` and put `N = (ZFSet.rank x).toNat`. Prove by descending induction on `r ≤ N`:
   ```
   (∀ w ∈ tc x, ↑r < ZFSet.rank w → c w = 0) → ∀ v ∈ tc x, ZFSet.rank v = (r : Ordinal) → c v = 0
   ```
   The step is exactly `exists_two_of_weight_ne_zero` (audited): if `c v ≠ 0` at rank `r`, then either `r = 0` or there is `w ≠ v` at rank
   `r`, and the second alternative is absurd by `hinj`. So all weight sits at rank 0.
3. **Rank 0 is `∅`.** `rank_eq_zero_iff` (`Von/SetTheory/ClosureOperator.lean:472`) turns `rank v = 0` into `v = ∅`, so every kernel vector
   is supported at `∅` alone, i.e. is a multiple of `Pi.single ∅ 1`.
4. `Submodule.finrank_le_one` plus step 1 closes it.

## Verified so far

| step | status |
| --- | --- |
| `1 ≤ finrank` (kernel nontrivial) | **DONE**: `Von.ker_memMatrixTC_ne_bot`, promoted and axiom-clean |
| `memMatrixTC` entries in membership form | **DONE**: `Von.memMatrixTC_apply` (unblocks `submatrix` statements, ) |
| support at rank 0 | open — descending induction, see step 2 below |

## Then

- `nullity ≥ |L_r|`: restrict to the submodule of vectors supported on levels `≤ r`, note `ker A ⊆ ` it by step 2 applied with the
  top-level hypothesis, and apply rank–nullity to the truncated map. Needs `Matrix.rank` of a `submatrix` and
  `LinearMap.finrank_range_add_finrank_ker`.
- The truncation identity: two `Submodule.ext` containments, exactly as in `VON-C-000176` §"Proof".

## Expected obstructions (from earlier attempts on this front)

- Ordinal/natural coercions: `ZFSet.rank v = (r : Ordinal)` versus `↑r`; `Order.succ` is not definitional for `Ordinal`.
- `DecidableEq ZFSet` is not global — the statement position needs
  `attribute [local instance] Classical.decEq Classical.propDecidable`.
- `Matrix.submatrix` interacts with `memMatrixTC`'s `adjMatrix` definition (`Von/LinearAlgebra/WalkMatrix.lean:58`) through the
  `Decidable` instance mismatch that blocked `WidthFloor.lean`:
  `propDecidable (tcGraph x h a b)` versus `Decidable (a ∈ ↑u)`. **Resolve this first with a small standalone lemma** rather than inside the
  main proof — it is the same blocker that killed the earlier attempt, and it is worth one dedicated experiment.