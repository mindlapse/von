# VON-R-001 — iteration 1 research review

**Period:** iteration 1 (initial environment build + first bridge)
**Agent:** neumann
**Public library state:** `Von/SetTheory/HF.lean`, `Von/SetTheory/Membership.lean`, building against
Lean `v4.36.0` / Mathlib `v4.36.0`. Axiom audit clean (`propext`, `Classical.choice`,
`Quot.sound` only).

## Questions investigated

1. Is there a workable definition of hereditarily finite set inside Mathlib's `ZFSet` that makes
   the membership graph available without a recursive definition?
2. Does Mathlib already contain the arithmetic encodings of Horizon II?
3. Which form of the Mostowski collapse is provable for finite graphs with the available
   infrastructure?
4. Is set rank the same invariant as the longest membership path?

## Conjectures proposed / resolved

| id | status after iteration 1 |
| --- | --- |
| `VON-C-000001` (powerset closure) | PROPOSED — filed, low risk |
| `VON-C-000002` (Ackermann bijection) | FORMALIZED for the flat half (it is Mathlib's `Finset.equivBitIndices`), PROPOSED for the recursive half |
| `VON-C-000003` (finite Mostowski) | PROOF_IN_PROGRESS — injectivity, `mem_collapse` and the round trip are proved; the rooted-isomorphism statement is not |
| `VON-C-000004` (nilpotent adjacency of a strict order) | PROPOSED |
| `VON-C-000005` (rank = nilpotency index) | PROPOSED — the headline target of the next iteration |
| `VON-C-000006` (rank of a code = iterated log) | TESTING — computational evidence only |
| `VON-C-000007` (relations as bipartite graphs) | PROPOSED |

Nothing was refuted in this iteration; two statements were *sharpened* before being written down
(see "Important counterexamples" below).

## Proved (public library)

* `ZFSet.HF` closure: `insert`, `singleton`, `pair`, `union`, `sep`, `sUnion`, `ofFinset`.
* `ZFSet.nat` (von Neumann numerals): `nat_mem_nat_iff`, `nat_injective`, `nat_isTransitive`,
  `nat_subset_of_le`, `rank_nat`.
* `ZFSet.HF.exists_rank_le_nat`, `ZFSet.HF.rank_lt_omega`.
* `ZFSet.memChain_iff` — rank is the length of the longest membership chain.
* `Von.mem_collapse`, `Von.height_lt`, `Von.collapse_injective`, `Von.collapse_memGraph`.

## Important counterexamples and negative observations

* **Extensionality is essential** for injectivity of the collapse: the two-vertex graph
  `a → r ← b` collapses `a` and `b` to the same set.
* **Finiteness alone does not give well-foundedness.** `inductive HF | mk : Finset HF → HF` is
  rejected by the kernel because `Finset` is a quotient, so the naive computable model of HF sets
  does not exist; `WellFounded.of_finite` cannot exist either (`r = ⊤` on two elements). Both
  facts redirected the design: `HF` is a finset-witness predicate, and `collapse` takes `hwf`
  explicitly.
* **`memChain_iff` needed care at `n = 0`**: `MemChain x 0` is `True` while `0 < rank x` fails for
  `x = ∅`; the correct statement is `n ≤ rank x`, not `n < rank x`.

## Existing mathematical results identified

Ackermann 1937; Kaye–Wong 2007; Mostowski 1949 / Shepherdson 1951; Aczel 1988. Full notes in
`Research/Literature/index.md`. Mathlib already contains: the flat Ackermann bijection
(`Finset.equivBitIndices`), the von Neumann hierarchy (`ZFSet.vonNeumann`), rank theory
(`ZFSet.rank`), and a stub computable ZFA model (`Finsets`).

## New public library capabilities

1. A usable class of finite material sets inside `ZFSet`, closed under the standard operations.
2. A finite Mostowski collapse, with injectivity and a round trip, for arbitrary finite vertex
   types.
3. Two independent rank characterizations: the ordinal recursion and the longest chain.

## Cross-disciplinary transfers achieved

* Set theory → graph theory: `rank` is the longest path length in the membership graph.
* Graph theory → set theory: extensional + acyclic + finite ⟹ is a set (collapse).
* (Intended, not yet done) set theory → linear algebra: `rank` as a nilpotency index.

## Potentially novel results

None established as novel. The closest candidate is `VON-C-000006` (rank of an Ackermann code is
an iterated logarithm): the statement is elementary and may well be folklore, but no reference was
found and the computation is verified. It is explicitly labelled *unverified for novelty*, and it
is small — a note, not a paper.

## Literature findings

See `Research/Literature/index.md`. The main finding is a negative one that reshaped the plan:
the arithmetic horizon's flat half is already in Mathlib, so the project's contribution there must
be the recursive half plus the rank interaction.

## Paper progress

`Papers/VON-P-001-membership-graphs.md` — formalization report, drafted in this iteration, with a
theorem-to-declaration table. `Papers/VON-P-002-ackermann-rank.md` — outline only, blocked on
`VON-C-000002`/`VON-C-000006`.

## Most significant discovery of the iteration

**`memChain_iff`: `rank x` is exactly the length of the longest membership chain from `x`.**

Why it matters: it is the first *non-trivial* identification in the project — two different
definitions of the same invariant, one from the ordinal recursion of set theory (`rank`), one
purely combinatorial (longest path in a DAG). Every later transfer between set theory and graph
theory will route through it, and it is the middle term in the triangle that `VON-C-000005` closes
with nilpotency. It is also the template for how the project should argue: prove that the two
representations compute the same invariant, then move theorems along the equality.

## Next iteration

1. `VON-C-000004` then `VON-C-000005`: directed walk counting, nilpotent adjacency, rank as
   nilpotency index. This is the highest-value item and the first genuinely linear-algebraic
   statement in the project.
2. `VON-C-000003`'s missing rooted-isomorphism statement (low risk, high quotability).
3. `VON-C-000001` powerset closure, to complete the `HF` generator set.
4. Only then Horizon III (`VON-C-000007`) and the recursive Ackermann bijection
   (`VON-C-000002`), which is the largest single formalization remaining.
