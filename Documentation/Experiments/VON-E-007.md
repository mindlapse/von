# VON-E-007 — the height of `(V_r, ⊆)`

**Script:** `Research/Experiments/von-e-007.py` (deterministic, ~40 s)
**Output:** `Research/Experiments/von-e-007.json`
**Runs against:** the Ackermann code only, using `VON-C-000046` (on a chain, code order = inclusion order) and
the bitwise form of `⊆`.

## Method

By `VON-C-000046`, a family is a `⊆`-chain exactly when its codes are totally ordered and its subsets agree with
bitmasks — so `⊆` on codes is submask containment, and the longest chain ending at `n` is a DP over submasks:

    chain_end n = 1 + max { chain_end m : m a proper submask of n }.

Height of `V_r` = max over codes `n < T r`.  Exhaustive for `r ≤ 5` (`T 5 = 65536`).

## Result

| `r` | height | `T(r−1)+1` | agree | argmax code |
| --- | --- | --- | --- | --- |
| 1 | 1 | 1 | ✓ | 0 |
| 2 | 2 | 2 | ✓ | 1 |
| 3 | 3 | 3 | ✓ | 3 |
| 4 | 5 | 5 | ✓ | 15 |
| 5 | 17 | 17 | ✓ | 65535 |

So `height (V_r, ⊆) = T (r−1) + 1 = 1, 2, 3, 5, 17, 65537, …`, and the extremal chain ends at `V_{r−1}`
(codes `0, 1, 3, 15, 65535`), matching the constructive argument: `∅ ⊂ {x₁} ⊂ ⋯ ⊂ V_{r−1}`.

## The bug this experiment had, and what it taught

The first run returned `1, 1, 2, 4, 16` — one less at every level from `r = 2` on.  Cause: the submask loop
skipped the empty submask, so every chain whose bottom element is `∅` lost one member.

Two things worth keeping:

1. The check that catches it instantly: `∅ ⊂ {∅}` is a chain of length 2 inside `V_2`, so any code reporting
   `height (V_2) = 1` is wrong.  A single hand-verifiable instance at the smallest level would have caught it
   before the "interesting" levels were computed.
2. The discrepancy was **uniform across ranks**, which pointed at the enumeration rather than at the
   mathematics.  A sporadic discrepancy would have suggested the conjecture was wrong; a systematic one says the
   computation is.

## Boundary

`r ≤ 5`, exhaustive.  The upper bound is proved in the library
(`Von.card_le_tower_of_rank_le`, `Von.finset_chain_card_le`); attainment is proved mathematically and verified
here; the composed ZFSet-level statement is not formalized (see `VON-C-000047`).

## Reproduce

    python3 Research/Experiments/von-e-007.py
