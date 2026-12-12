# `VON-P-011` — publication record

**Status:** written; all citations gate-verified (11 papers cite only audited declarations, 404 audited declarations).

## What the paper does

Consolidates `VON-C-000114`, `000130`–`000134`, `000136`, `000137`, `000141`–`000143` into one report with a single thesis: three
apparently unrelated conditions on a hereditarily finite set are each necessary and sufficient for it to be a von Neumann numeral,
and they form a **hierarchy of hypothesis strength**:

| condition | shape | declaration |
|---|---|---|
| `2E = w(w−1)` | quantitative | `Von.two_mul_edgeCount_eq_iff` |
| closure is a `⊆`-chain (= `enc` reflects inclusion on it) | pairwise | `Von.exists_vNum_iff_subset_chain`, `Von.enc_reflects_iff_vNum` |
| every vertex is a transitive set | elementwise | `Von.transitive_vertices_iff_vNum` |

Plus §6's transfer to the membership matrix (entry sum = `E`; relation-transitivity ⟺ numeral) and §7's prior-art statement.

## Why writing it was the right move

Ten iterations produced the theorems and none produced the asset. §15 makes papers an explicit instrument of the programme, and
this material had reached the shape of a report rather than a sequence of register entries: three faces, one hierarchy, one
transfer, one honest novelty statement.

Two things surfaced *only* while writing:

1. **The hierarchy is the organising idea, not any single characterisation.** In the register the three results sit in separate
   records; only laid side by side does it become visible that each is weaker in *syntactic shape* than the last while being
   logically equivalent — quantitative, then pairwise, then elementwise. That is a statement about how to *present* the numerals,
   and it belongs in a paper, not a register.
2. **§8 exposed that one open question is nearly empty.** The interval question is the only genuine open item left in this
   programme; had already been closed as superseded. Recording the open list in a paper, rather than in the frontier,
   forces the question "is this a real gap or the residue of an old experiment?" — and it is easier to answer there.

## Gate interaction

The citation gate rejected the first draft twice: `memMatrixTC` is a *definition* and had no axiom audit line (fixed by adding
`#print axioms Von.memMatrixTC`, since a public definition's axiom base is worth auditing too), and one sentence put the word
"open" adjacent to the name of a proved lemma, which the stale-openness checker flagged. Both were correct rejections — the first
found an audit gap, the second a genuinely ambiguous sentence. That is the gate earning its keep on prose, not just on code.
