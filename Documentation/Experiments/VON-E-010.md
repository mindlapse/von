# VON-E-010 — counting transitive hereditarily finite sets by size

**Script:** `Research/Experiments/von-e-010.py` (deterministic, exhaustive over rank < 6)
**Output:** `Research/Experiments/von-e-010.json`
**Purpose:** test whether transitive sets are counted by the topology numbers; refuted (`VON-C-000052`).

## Result

| size | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| transitive sets | 1 | 1 | 1 | 2 | 9 | 26 | 83 (lower bound) |
| topologies on n points | 1 | 1 | 4 | 29 | 355 | 6942 | 209527 |

Agreement fails at `n = 2` and the gap widens. Transitive sets are far rarer than topologies.

## Soundness caveat, stated up front

The enumeration sees only sets of rank `< 6`. A transitive set of size `n` can in principle have rank exceeding `n`,
and `V_6` (size 6, rank 6) is an actual example outside the window — so the size-6 row is a **lower bound**, not a
count. Sizes `0`–`5` are complete because `rank x ≤ |x|` was subsequently **proved** (`VON-C-000053`,
`Von.rank_le_card_of_transitive`), so a transitive set of size `n` has rank at most `n` and lies inside the
enumeration window. The size-6 row remains a lower bound only because this run stopped at rank 6; with the bound
proved, a rank-7 enumeration would make it a count .

## Why this is not new mathematics

Hereditarily finite set enumeration is studied: Audrito–Tomescu–Wagner (arXiv:1309.2512) solve Kirby's 2008 open
problem for the level sizes of the adjunctive hierarchy; the sibling literature counts extensional acyclic
digraphs, which is what transitive HF sets are under the Mostowski collapse. Recorded per `§14`: absence from
Mathlib is not novelty, and a sequence computed independently is not a new sequence.

## What is actually ours

`Von.card_tc_eq_succ_iff_transitive` turns "is `x` transitive?" into code-level arithmetic (`|tc x| = |x| + 1`), so
these counts are computable from codes without instantiating sets. That is a verification contribution, not a
mathematical discovery.