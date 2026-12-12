# Frontier review, iteration 84

*The first full review since iteration 63. State counted mechanically from the register, not from memory.*

## The numbers

| asset | measure |
| --- | --- |
| records | 82 — **56 proved, 18 refuted**, 2 corrected, and 6 classified otherwise (synthesis, infrastructure, measured, assessed, opening survey, open) |
| public library | 18 modules, 280 audited declarations |
| papers | 9 |
| experiments | 24, all artefact-checked |
| frontier file | **1 584 lines before this review** |

## What changed since iteration 63

Iterations 64–83 produced three published sub-frontiers (`VON-P-008` morphisms and distortion, `VON-P-009` level
profiles, and the invariant lattice inside P-008 §8.6) plus the closure of the invariant question. The proved:refuted
ratio across those twenty iterations is roughly 1:1, which is far more refutation-heavy than the programme's earlier
stretches — and the refutations were the higher-value items: the vacuity of the isomorphism arrow, the rank-bias of the
distortion evidence, the non-universality of its ratio, the failure of strict width monotonicity, and the degeneracy of
three enumeration universes.

## The three findings that mattered

1. **Isomorphism is vacuous at the set level**(`VON-C-000065`). Extensionality forces isomorphic membership graphs to
   be equal sets, so the "strong arrow" carries nothing. This reframed the whole morphism programme and produced the
   inclusion arrow as the one that actually carries information.
2. **The evidence base is part of the theorem**(`VON-C-000069`). Three distortion experiments and one profile survey
   measured populations that could not exhibit the phenomenon they were testing for. The causes were different each
   time — code enumeration, a single construction, trees-that-are-not-sets, a rank-capped universe — and the fix that
   worked was always the same: construct the object directly with the parameters as inputs.
3. **The two knobs are never independent**(`VON-C-000079`). One recursion on level sizes, `a_i ≤ (2^{a_{i−1}} − 1) ·
   2^{Σa_j}`, retro-explains all four of those failures and is the level-count face of the tower bound the programme
   had derived from the other side.

## Steering decisions

**(a) The frontier file is restructured.**At 1 584 lines it had become a history, which §18 explicitly forbids. The
full text is preserved verbatim in `Documentation/Frontier-Archive.md`; `RESEARCH_FRONTIER.md` is now 93 lines and
contains only where things stand and what to do next. Nothing was deleted.

**(b) The distortion proof is demoted, not dropped.**Three proof shapes are dead and recorded as dead. /
stay open but with an explicit instruction: **do not re-attempt local stability, chain survival, or a ratio law.**An
open task that has repeatedly failed the same way is worse than a closed one, because it invites a fourth attempt of the
same shape.

**(c) Two long-open items must be decided, not carried.**(orbit–stabiliser, open since the first dozen
iterations) and (attainment, pure bookkeeping) will each be attempted or retired at the next review. Carrying a
task for 60+ iterations without attempting it is an administrative way of not deciding.

## What the programme is good at, stated plainly

The strongest results are **negative and structural**: a vacuous arrow, a lattice of invariants with every pairwise
determination settled, an obstruction that explains four failures at once. The weakest are **quantitative bounds**, where
the statement is known to be true and the proof keeps not existing. A programme that noticed this about itself would
put its effort where the yield is, and it is what the next phase should do: prefer structure and impossibility to
another attempt at `δ`.

## The invariant the programme must keep

> Von possesses a reproducible mathematical state and an identified opportunity for subsequent mathematical
> investigation, or an explicitly recorded blocker preventing further investigation.

At iteration 84: yes — `lake build` and `VonResearch` are green, the gate passes at 280 audited declarations, and the
next opportunity is named above in §C and §A.
