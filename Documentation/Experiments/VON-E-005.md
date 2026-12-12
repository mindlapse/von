# VON-E-005 — width vs rank, and the closure-overlap defect

**Script:** `Research/Experiments/von-e-005.py` (deterministic, ~1 s)
**Output:** `Research/Experiments/von-e-005.json`
**Runs against:** the Ackermann code only.

## Method

Same machinery as `VON-E-004`: elements of the set coded by `n` are its bit indices, so `rank`, `card`,
transitive closure and defect are all computable from bit patterns.  Exhaustive over `n < 65536` (all sets with
`rank < 5`).

## Question 1 — is `|tc x| ≤ T (rank x + 1)`? (confirms `VON-C-000040`)

**No violations.**  But the bound is far from attained:

| rank | bound `T(k+1)` | sets attaining it |
| --- | --- | --- |
| 0 | 1 | 1 (`∅`) |
| 1 | 2 | 1 (`{∅}`) |
| 2 | 4 | 0 |
| 3 | 16 | 0 |
| 4 | 65536 | 0 |

So the theorem is true and the tower-of-tower corollary `A x < T(T(rank+1))` is correspondingly loose.  This is
recorded as a gap, not as sharpness: nothing here says the bound fails to be attained at larger rank, only that
it is not attained below rank 5 beyond the two trivial cases.

## Question 2 — is the defect determined by `(rank, card, |tc|)`? (refutes `VON-C-000041`)

**No.**  61 collisions.  Smallest:

| rank | card | width | codes | defects |
| --- | --- | --- | --- | --- |
| 3 | 2 | 4 | 5, 6 | 1, 2 |

Three values (`1, 2, 3`) already occur at `(4, 2, 5)`.

## Interpretation

`defect x = ∑_{y∈x}|tc y| − |⋃_{y∈x} tc y|` was the natural repair for the width question of `VON-E-004`: width
is not a function of `(rank, card)`, and overlap was the identified missing information.  The experiment says
the repair fails — overlap is itself not a function of the small counting invariants together with width.

Conclusion drawn in `VON-C-000041`: the closure's structure is not summarised by any small tuple of scalar
invariants tried so far, which is consistent with `VON-C-000040` having needed a *tower bound in rank* rather
than an exact formula.

## Boundary

`rank < 5`, exhaustive.  The collisions are facts about specific codes; "61" is a fact about the run.

## Reproduce

    python3 Research/Experiments/von-e-005.py
