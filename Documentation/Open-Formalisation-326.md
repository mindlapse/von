# Formalising `a_3 ≤ 12`: the strategy, and why it is not trivial

*Note: was closed at iteration 88 in error — the strategy was written but the theorem was not proved. The
count is tracked again as a fresh task, and this document is the plan it should be done from. Recorded because closing an
unproved task is exactly the kind of drift the programme's own rules exist to prevent.*

`Von.rank_three_members` (`VON-C-000086`) gives the classification: every member of a rank-3 set is one of
`∅, {∅}, {{∅}}, {∅, {∅}}`. The count `a₃ ≤ 12` is arithmetic on top — but the arithmetic is a `Finset` argument, and the
naive route is not the cheapest one.

## The naive route, and what it costs

Show `{v ∈ tc x : rank v = 3}` injects into the powerset of the 4-element set `U`, then bound by `2⁴ = 16`. That proves a
**weaker** constant than the paper's 12, and requires `Finset.powerset` cardinality plus injectivity of
`v ↦ (elems v h)`, which is extensionality packaged for `Finset`.

## The better route: inject into a 12-element type

Each rank-3 set `v` is determined by four bits: which of `∅, {∅}, {{∅}}, {∅,{∅}}` it contains. The classification says
the last two bits cannot both be `false`. So

    v ↦ (contains {{∅}}, contains {∅,{∅}}, contains ∅, contains {∅}) : {b : Bool⁴ // b.0 ∨ b.1}

is injective (extensionality: a set is determined by its members), and the codomain has `3 · 2² = 12` elements. Then
`Fintype.card_le_of_injective` closes it. This proves the **sharp** constant and avoids `Finset.powerset` entirely.

## What has to be built

1. `Fintype.card {b : Bool × Bool × Bool × Bool // b.1 ∨ b.2.1} = 12` — a `decide`-able arithmetic fact, or
   `Fintype.card_subtype` plus a small computation.
2. Injectivity of the four-bit map on `{v // rank v = 3}`: extensionality, with `rank_three_members` supplying "every
   member is one of the four" and the third bit supplying "at least one rank-2 member exists" — and for that last part
   `memChain_iff` again, exactly as in `VON-C-000085`, because the classification alone does not promise that a rank-3
   set contains a rank-2 element.
3. The transport from `tc x` to the subtype and back (`Finset.card_le_card` on a filter, or `Fintype` bookkeeping).

**Update (iteration 89).**The factored lemma now exists: `Von.exists_member_rank` (`VON-C-000087`) — a set of rank
`n+1` has a member of rank `n`. So step 2's existence requirement is discharged, and the remaining work on `a_3 ≤ 12` is
the 12-element count plus the injection bookkeeping. Note what the lemma says in counting terms: **`12 = 16 − 4`, and
the `−4` is exactly this lemma** — the four excluded 4-subsets are those with no rank-2 member.