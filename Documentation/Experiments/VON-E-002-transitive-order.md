# VON-E-002 — does the code order reflect inclusion on transitive sets?

**Question** (`VON-C-000018`): is `A S ≤ A T ↔ S ⊆ T` when both `S`, `T` are transitive?
**Runner:** `lake exe von-enumerate` (section VON-E-002)
**Bound:** exhaustive over all codes `< 256`; no sampling.
**Date:** iteration 13. Deterministic; no seed.

## Why the enumeration is faithful

The experiment does not approximate the recursive Ackermann code — it *is* the recursive code in bit
form.  Since `dec` is injective:

* `dec j ∈ dec n  ↔  n.testBit j`
* `dec n ⊆ dec m  ↔  n &&& m = n`
* `dec n` transitive  ↔  `∀ i, n.testBit i → ∀ j, i.testBit j → n.testBit j`

so transitivity and subset are decidable bit arithmetic on codes, and enumerating `n < 256` enumerates all
hereditarily finite sets of code `< 256`.

## Results (exact)

```
transitive codes found            36
ordered pairs of transitive codes 1296
pairs where (n <= m) == subset    995
disagreements                     301
first disagreements (n, m)        [(7, 11), (11, 23), (11, 39), (11, 55), (11, 71)]
```

The 12 transitive codes below 64 (note `11`, `23`, `39`… are ordinals: `V(3) = 11`, and `nat 4 = 2059` is
beyond this range):

```
    0 {}{}           1 {0}           3 {0, 1}        7 {0, 1, 2}
   11 {0, 1, 3}     15 {0, 1, 2, 3} 23 {0, 1, 2, 4} 31 {0, 1, 2, 3, 4}
   39 {0, 1, 2, 5}  47 {0, 1, 2, 3, 5}   55 {0, 1, 2, 4, 5}   63 {0..5}
```

## Conclusion

**The conjecture is false**, and not marginally: 301/1296 = 23% of pairs disagree.  The smallest witness:

* `S = dec 7 = {∅, {∅}, {{∅}}}` — transitive (`∅`, `{∅}` and `{{∅}}` are all subsets of `S`), but **not**
  an ordinal, since its element `{{∅}}` is not transitive (`{∅} ∈ {{∅}}` but `∅ ∉ {{∅}}`);
* `T = dec 11 = {∅, {∅}, {∅, {∅}}}` = `V(3)` — the ordinal `3`, and `A (V 3) = 11` agrees with `VON-E-001`;
* `A S = 7 ≤ 11 = A T`, yet `{{∅}} ∈ S` while `{{∅}} ∉ T`, so `S ⊄ T`.

Both sets are transitive, so transitivity is *not* the hypothesis that repairs the reflection.  The
distinguishing feature is which of the two is an **ordinal**: `T = V(3)` is, `S` is not.  That points at
"ordinal" rather than "transitive" as the repaired hypothesis, recorded as `VON-C-000019`.

## Reproduction

    lake build VonResearch
    lake exe von-enumerate      # section VON-E-002

Exact, deterministic output; the counts above are transcribed from it.