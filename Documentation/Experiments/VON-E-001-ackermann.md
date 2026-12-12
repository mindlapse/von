# VON-E-001 — Ackermann decoding, exhaustive checks

**Experiment id:** VON-E-001
**Code:** `Research/Experiments/Ackermann.lean`, runner `Research/Experiments/EnumerateMain.lean`
**Reproduce:** `lake build von-enumerate && lake exe von-enumerate`
**Determinism:** fully deterministic; no seeds, no randomness.
**Trust base:** the `native_decide` checks are compiled-evaluator checks (`Lean.ofReduceBool`).
They are exhaustive over their stated finite domain, not samples.

## Questions

1. Does a `testBit`-based decoding agree with Mathlib's `binaryRec`-based `Nat.bitIndices`?
2. Are the decodings of `n < 2^8` exactly the subsets of `{0,…,7}`?
3. Does the von Neumann recurrence `vn (n+1) = vn n + 2 ^ vn n` produce codes whose decoded sets
   are chains of length `n`?

## Parameters

* Agreement domain: `0 ≤ n < 256`.
* Image check: `n < 256`, ambient set `{0,…,7}`.
* Von Neumann codes checked for `0 ≤ n ≤ 4` (`vn 4 = 2059`).

## Results

Verified theorems (all in `Research/Experiments/Ackermann.lean`):

| theorem | statement | method |
| --- | --- | --- |
| `dec_eq_equiv_bitIndices` | `∀ n < 256, dec n = Finset.equivBitIndices n` | exhaustive |
| `dec_image_range_eight` | `(range 256).image dec = (range 8).powerset` | exhaustive |
| `dec_injOn_range` | `dec` injective on `{0,…,255}` | consequence (via `equivBitIndices`) |
| `dec_vn_card` | `∀ n ≤ 4, #(dec (vn n)) = n` | exhaustive |
| `dec_vn_chain` | elements of `dec (vn n)` are `<`-comparable, `n ≤ 4` | exhaustive |
| `vn_values` | `[vn 0, …, vn 4] = [0, 1, 3, 11, 2059]` | exhaustive |

Runner output (transcribed from the run of `lake exe von-enumerate`):

```text
VON-E-001  Ackermann decoding of natural numbers
    n   dec n                     |dec n|   re-encoded
    0                       {}       0            0
    1                      {0}       1            1
    2                      {1}       1            2
    3                   {0, 1}       2            3
    4                      {2}       1            4
    5                   {0, 2}       2            5
    6                   {1, 2}       2            6
    7                {0, 1, 2}       3            7
    8                      {3}       1            8
    9                   {0, 3}       2            9
   10                   {1, 3}       2           10
   11                {0, 1, 3}       3           11
   12                   {2, 3}       2           12
   13                {0, 2, 3}       3           13
   14                {1, 2, 3}       3           14
   15             {0, 1, 2, 3}       4           15
   16                      {4}       1           16
   17                   {0, 4}       2           17
   18                   {1, 4}       2           18
   19                {0, 1, 4}       3           19
   20                   {2, 4}       2           20
   21                {0, 2, 4}       3           21
   22                {1, 2, 4}       3           22
   23             {0, 1, 2, 4}       4           23

VON-E-002  Ackermann codes of von Neumann numerals
    n   vn n     |dec (vn n)|   dec (vn n)
    0        0            0    {}
    1        1            1    {0}
    2        3            2    {0, 1}
    3       11            3    {0, 1, 3}
    4     2059            4    {0, 1, 3, 11}

VON-E-003  Distinct decodings of n < 2^8 (expected 256 = 2^8)
  256
```

## Interpretation

* The two implementations of the flat correspondence agree; this is a check on Mathlib, not a new
  result. Recorded because it licenses using `Nat.bitIndices` as the flat half of the recursive
  encoding without re-proving it.
* `dec (vn n)` is a chain of length `n`: the von Neumann numeral under the Ackermann encoding is a
  transitive tournament on `n` vertices (the vertex set is `{vn 0, …, vn (n-1)}`, totally ordered
  by `∈`). Table VON-E-002 shows this for `n ≤ 4`: `dec (vn 3) = {0, 1, 3}` where `0 = vn 0`,
  `1 = vn 1`, `3 = vn 2`.
* `vn 4 = 2059 = 2^11 + 2^3 + 2^1 + 2^0` confirms the recurrence `F (n+1) = F n + 2 ^ (F n)`:
  `F 3 = 11`, so `F 4 = 11 + 2^11 = 2059`. The growth is a tower, so only `n ≤ 4` is reachable by
  evaluation — a real limitation of the code-based representation.

## What would falsify the interpretation

A mismatch between `dec` and `equivBitIndices` would indicate a bug in the bitwise API or in the
definition of `dec`, and would have to be reported to Mathlib. No mismatch was found on the
checked domain.
