# VON-R-005 — consolidation: the category paper (VON-P-004)

**Iteration 29. Deliverable: `Papers/VON-P-004-hereditarily-finite-category.md`.**

## What was consolidated

Five iterations of work (24–28, records `VON-C-000032`–`000036`) that existed only as library modules and
register entries.  The paper now contains: relational composition and why Mathlib lacked it; the category laws
with the *destruction-free / construction-typed* hypothesis analysis; isomorphism ↔ bijection with its
cardinality shadow; cancellation and unique inverses as derived facts; the groupoid and `|Aut S| = |S|!`;
the methodological rule about characterization before closure; and the retraction of `n! ∣ nⁿ`.

## Verification work done while writing

Writing the paper forced a check I had not run: **every declaration the paper names must be in the axiom
audit.**  Two were not — `relComp` and `idGraph`, both *definitions* rather than theorems, which I had skipped
when wiring the audit.  Added: the audit now covers 160 declarations, and a script check confirms none of the
22 declarations cited by `VON-P-004` is missing from it.

This is the value of the traceability rule beyond bookkeeping: the paper is a checklist that finds gaps in the
verification harness.

## The connection that the paper made visible

`VON-P-002` (arithmetic dictionary) and `VON-P-004` (category) were written independently and had not been put
side by side.  Doing so produced a statement neither contained: the two invariants sit at opposite ends of a
scale — `A` distinguishes strictly more than isomorphism (it is injective), `popcount` strictly less than any
structure (it is iso-invariant but blind).  The invariant is therefore *coarser than the code and finer than
cardinality*, and neither subsumes the other.  That table now appears in both papers.

## Re-scoping task 

 was registered as "transport the counting theorem (`|{rank < r}| = T r`) to graph enumeration: exactly
`T r` rooted extensional accessible acyclic graphs of height below `r`, up to rooted isomorphism".  Writing the
paper exposed that this statement is **not the provable form**: it quantifies over iso *classes* of graphs,
which in Lean means quotienting a graph type by `RootedIso` — machinery the library does not have and which is
a project in itself, not a corollary.

The provable and load-bearing missing link is smaller and sharper:

    height (collapse x) = rank x

i.e. the Mostowski collapse transports set rank to graph height *exactly* (currently only the inequalities
`height_le_rank` and `sup_height_le` exist).  With that equality, the counting theorem's graph-side reading
becomes a statement about graphs *with a specified collapse*, not about iso classes — no quotient needed.

Recorded because the original task framing overestimated what a corollary can do: "count the iso classes" is a
quotient-theory task wearing a counting theorem's clothes.
