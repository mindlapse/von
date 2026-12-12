# VON-R-009 — the transitivity paper (`VON-P-007`)

**Iteration 51. Deliverable: `Papers/VON-P-007-transitivity-separates.md`.**

## What was consolidated

Six results from iterations 44–50 that all turn on one hypothesis: the closure operator (`VON-C-000048`,
`VON-C-000049`), rank-preserving reflection and the transfer principle (`VON-C-000050`), the width characterisation
(`VON-C-000051`), the rank/cardinality sandwich (`VON-C-000053`), the spectral separation (`VON-C-000054`), and the
refuted topology correspondence (`VON-C-000052`) with its literature obligation.

## The organising idea

Not a new theorem but a table: for each pair of invariants, what holds in general and what holds under
transitivity. That framing had not appeared in any earlier paper — `VON-P-005` treated width graph-theoretically,
`VON-P-003` treated nilpotency, `VON-P-006` treated order — and it is what makes the six results one result.

## Corrections the paper carries

1. `VON-P-006` §4/§6's root/rest asymmetry as a *principle*: withdrawn, restricted to `relComp`-style operations.
2. `VON-P-003` §9's "residual factor" and "exponent is the height": both wrong, corrected in that paper and
   summarised here.
3. `VON-C-000053`'s fabricated obstruction: stated in §8 as the programme's most expensive failure mode.
4. §7 keeps the topology refutation rather than deleting it; a failed correspondence is data.

## Gate observation

The new citation check (added at `VON-P-005`) fired immediately on two namespaced declarations written as `Von.*`
where the library has `ZFSet.*`. That is a *prose* error the build cannot see and the audit cannot see either —
only the citation check can, and only when the paper is added. Worth noting: the check's coverage is papers, so a
wrong name in a `Research/` note is still invisible.

## What the paper does not claim

Novelty. §7 states plainly that HF-set enumeration is solved literature (Audrito–Tomescu–Wagner) and that
transitive sets are extensional acyclic digraphs under Mostowski; the contribution is the machine-checked form and
one decision procedure.
