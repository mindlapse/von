# VON-R-002 — iteration 2 review

**Period:** iteration 2 ("rank as nilpotency index") and the aftermath of iteration 1's open items
**Agent:** neumann
**Public library state:** 8 modules under `Von/`, ~1250 lines, `lake build` clean with no warnings.
Gate: `python3 Scripts/gate.py` → GATE PASSED, 34 audited declarations, all on
`propext, Classical.choice, Quot.sound`.

## Questions investigated

1. Can nilpotency be made a statement about *sets*, and rank a statement about *matrices*?
2. Which vertex set must the membership matrix be indexed by for such a statement to be true?
3. Does the membership graph even have the hypotheses a nilpotency theorem needs?
4. Is the Mostowski collapse classifiable up to rooted isomorphism, or only injective on vertices?
5. Are the hypotheses of the nilpotency theorem both necessary?

## Conjectures proposed / resolved

| id | status after iteration 2 |
| --- | --- |
| `VON-C-000001` (powerset closure) | PROPOSED — still open |
| `VON-C-000002` (Ackermann bijection) | FORMALIZED for the flat half (Mathlib's), PROPOSED for the recursive half |
| `VON-C-000003` (finite Mostowski, iso form) | **PROVED** — `rootedIso_iff_collapse_eq` |
| `VON-C-000004` (nilpotent adjacency of a strict order) | **PROVED** — `pow_adjMatrix_eq_zero`, `pow_adjMatrix_eq_zero_of_isStrictOrder` |
| `VON-C-000005` (rank = nilpotency index, arbitrary witness) | **REFUTED** — see below |
| `VON-C-000006` (rank of a code = iterated log) | TESTING — no new evidence this iteration |
| `VON-C-000007` (relations as bipartite graphs) | PROPOSED — still open |
| `VON-C-000008` (`A ^ card = 0`) | PROPOSED — still open |
| `VON-C-000009` (rank = nilpotency index, canonical vertex set) | **PROVED** — `memMatrixTC_nilpotency_index` |

## The refutation, and why it is the iteration's most useful negative result

`VON-C-000005` quantified over "the witnessing finite transitive set" of `HF x`. Because `HF` is an
existential, that admits non-minimal witnesses, and the nilpotency index is a supremum over vertices,
so junk inflates it. Explicit counterexample: `x = ∅` witnessed by `{∅, {∅}, {{∅}}}` has index `3`,
not `rank ∅ + 1 = 1`.

The repair was not a patch but a construction: `ZFSet.Reach` and `ZFSet.tc`, the canonical transitive
closure, with `tc_congr` proving independence of the witness. Only then did the statement become
true — and provable. Recorded as `VON-C-000005` REFUTED and `VON-C-000009` PROVED, per the rule that
a conjecture is superseded rather than edited.

A second, smaller counterexample emerged from the same line of thought: **the membership graph is not
transitive** (`∅ ∈ {∅} ∈ {{∅}}` but `∅ ∉ {{∅}}`), so the strict-order nilpotency theorem does not
apply to it; the well-founded version does. An early draft of the task asserted the opposite and was
corrected before any proof work was done on it.

## Proved (public library)

* `Von/GraphTheory/Digraph.lean` — `preds`, `Extensional`, `height`, `height_lt`.
* `Von/LinearAlgebra/WalkMatrix.lean` — `pow_adjMatrix_eq_walkCount` (matrix powers count directed
  walks), `walkCount_eq_zero_of_height_lt`, `pow_adjMatrix_eq_zero`,
  `wellFounded_of_isStrictOrder`, `pow_adjMatrix_eq_zero_of_isStrictOrder`.
* `Von/SetTheory/TransitiveClosure.lean` — `Reach`, `tc`, `mem_tc`, `tc_congr`, `tc_closed`,
  `rank_le_of_mem_tc`, `elems_subset_tc`.
* `Von/SetTheory/CanonicalGraph.lean` — `tcVerts`, `tcGraph`, `tcGraph_wf`, `tcRoot`,
  `memChain_height`, `height_le_rank`, `sup_height_le`.
* `Von/LinearAlgebra/MembershipMatrix.lean` — `memMatrix` (the documented trap), `memMatrixTC`,
  `memMatrixTC_pow_eq_zero`, `exists_one_le_pow`, `memMatrixTC_pow_ne_zero`,
  `memMatrixTC_nilpotency_index`.
* `Von/SetTheory/Membership.lean` — `Accessible`, `RootedIso`, `hf_collapse`, `collapse_mem_tc`,
  `exists_collapse_eq`, `collapse_mem_iff`, `collapse_eq_of_rootedIso`,
  `rootedIso_iff_collapse_eq`.
* `Von/SetTheory/HF.lean` — adds `MemChain.mono`.
* `Research/Counterexamples/Examples.lean` — the two nilpotency counterexamples, verified.
* `Scripts/gate.py` — the verification gate.

## Cross-disciplinary theorem transfers achieved

1. **Set rank → matrix nilpotency index.** `rank x + 1` is the nilpotency index of the membership
   matrix of `x`, over any characteristic-zero semiring. Three definitions of one number now
   coincide: ordinal rank, longest membership chain, nilpotency index.
2. **Graph isomorphism → set equality.** Rooted-isomorphic accessible extensional graphs have equal
   collapses, and conversely — so the collapse is a complete invariant of the isomorphism class.
3. **Acyclicity → nilpotency.** The linear-algebraic shadow of acyclicity is now a theorem, with the
   two hypotheses (irreflexivity, transitivity) each shown necessary by verified counterexample.

## New public library capabilities

A consumer can now: define a hereditarily finite set, compute its canonical transitive closure,
build the membership matrix, and know its nilpotency index without touching any graph theory; or work
purely graph-theoretically and get set equality from rooted isomorphism. The bridge modules
(`CanonicalGraph`, `MembershipMatrix`) exist so that neither side has to import the other's jargon.

## Potentially novel results

None claimed. `VON-C-000006` remains the only candidate and is explicitly unverified for novelty.
The identification "nilpotency index = rank + 1" is classical; the formalization appears to be new
(there is no nilpotency machinery for directed graphs in Mathlib at all).

## Literature findings

No new search this iteration; the standing notes in `Research/Literature/index.md` were sufficient.
The relevant realisation is a negative one about Mathlib: it has `SimpleGraph.adjMatrix_pow_apply_eq_card_walk`
but nothing for directed relations, and no `Transitive`/`Irreflexive` (the names are `IsTrans` and
`Std.Irrefl`) — both recorded in task descriptions where they cost time.

## Paper progress

* `VON-P-001` (Mostowski) — extended with Definition 4.7, Theorem 4.8 (rooted isomorphism) and
  Corollary 4.9; the earlier "caveat: no iso statement" was replaced by the actual proof.
* `VON-P-003` (rank = nilpotency index) — new, complete for its stated results, including the
  sharpness proposition and the declaration table.

## Most significant discovery of the iteration

**Set rank is a matrix invariant.** Concretely: for a hereditarily finite `x` and any semiring of
characteristic zero, the nilpotency index of the `0/1` membership matrix on `tc x` is `rank x + 1`.

Why it matters: this is the first statement in the project that is *usable from the other side*. A
linear algebraist can be handed a set and compute its rank by taking a matrix power; a set theorist
gets a nilpotency criterion for membership matrices for free. And the route shows why the naive
statement could not work: the index is a supremum over vertices, hence a canonical quantity only on a
canonical vertex set — which is the deeper lesson, and one that recurs whenever an existential
representation is used as if it were a function.

## Next iteration

1. recursive Ackermann bijection — the largest remaining formalization, and the last piece of
   Horizon II's core. Needs binary-expansion uniqueness over finsets.
2. powerset closure — completes the `HF` generator set and identifies `{x // HF x}` with `V_ω`.
3. the `card` form of nilpotency, and Horizon III (relations as bipartite graphs).
4. Consider a fourth paper only when Horizon III produces a transfer, not before.
