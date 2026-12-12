# VON-E-006 — the maximum width at fixed rank

**Script:** `Research/Experiments/von-e-006.py` (deterministic, ~2 s)
**Output:** `Research/Experiments/von-e-006.json`
**Runs against:** the Ackermann code only.

## Conjecture tested

From `tc x = {x} ∪ ⋃_{y∈x} tc y` with every `tc y ⊆ V_r`, one expects

    M(r) := max{ |tc x| : rank x = r } = 1 + T r

which is vastly smaller than the `T (r+1) = 2^(T r)` bound of `VON-C-000040`.

## Result — confirmed at every rank below 5

| rank | max width | `1 + T(r)` | agree | `T(r+1)` (old bound) | argmax code | `V_r` code |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | ✓ | 1 | 0 | 0 |
| 1 | 2 | 2 | ✓ | 2 | 1 | 1 |
| 2 | 3 | 3 | ✓ | 4 | 2 | 3 |
| 3 | 5 | 5 | ✓ | 16 | 12 | 15 |
| 4 | 17 | 17 | ✓ | 65536 | 65520 | 65535 |

Two observations:

1. The conjecture holds exactly, so `VON-C-000040`'s bound was loose by an exponential-of-exponential factor.
2. **The argmax is not `V_r`.**  From rank 2 on, the first code attaining the maximum is a different set
   (`2`, `12`, `65520`), though `V_r` attains it too.  The maximum is common, not exceptional — consistent with
   the proof, which only needs `⋃_{y∈x} tc y = V_r` to be covered, and many sets cover it.

## Relation to the theorem

`Von.card_tc_le_succ_tower` proves the upper half (≤) in Lean.  This experiment supplies (i) evidence that the
bound is *attained*, so it is sharp rather than provisional, and (ii) the observation that attainment is not
tied to transitivity of the set, which a reader of the proof might assume.

## Boundary

`rank < 5`.  The equality `M(r) = 1 + T r` is proved in general (upper bound) but attainment is only known to
rank 4 here; stating attainment for all `r` would need an explicit family of witnesses, which is not formalized.

## Reproduce

    python3 Research/Experiments/von-e-006.py
