# VON-E-013 — transitive sets counted by construction, not by codes

**Script:** `Research/Experiments/von-e-013.py` (deterministic, exact, no rank window)
**Output:** `Research/Experiments/von-e-013.json`
**Resolves:** ; corrects `VON-E-010` (`VON-C-000056`); generates `VON-C-000057`

## The generator

`VON-E-010` scanned Ackermann codes and could not reach rank ≥ 6. This script abandons codes:

* in a transitive set `∈` is acyclic, so its elements admit a topological order;
* labelling them `0 … n−1`, the element at position `j` has all members among `0 … j−1`;
* conversely any subsets `M_j ⊆ {0 … j−1}` give `s_j = {s_i | i ∈ M_j}`, transitively by construction;
* requiring the `s_j` distinct gives `|x| = n`.

Space `2^(n(n−1)/2)` = 32768 at `n = 6`, so sizes `0…7` are all reachable.

## Results

| size | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| transitive sets | 1 | 1 | 1 | 2 | 9 | 88 | 1802 | 75598 |
| of which `rank = size` | 1 | 1 | 1 | 2 | 8 | 64 | 1024 | 32768 |

Sizes `0–4` match `VON-E-010` exactly, validating both; sizes `≥ 5` show the old rows were truncated.

## Two findings

1. **The counts are OEIS `A001192`** — "full sets" (every element also a subset) — Comtet 1974, Tomescu 2011,
   closed form by Hanna 2005. Not new.
2. **The extremal subfamily is `2^C(n−1,2)`** = labelled graphs on `n−1` vertices, verified to `n = 7`
   (`VON-C-000057`). Unproved; the ambient sequence being old makes a literature hit likely.

## Follow-up: the structural half is now proved

The computation showed every extremal set has one element of each rank; that is now a theorem
(`Von.exists_mem_rank_eq_of_extremal`, `VON-C-000057`), via an initial-segment lemma for transitive sets. The
experiment's role was to make the statement worth proving — and to refute the graph bijection proposed to explain
the count.

## Method note

The previous experiment's numbers were correct *given its window*, and wrong as counts. Two generators agreeing on
the first five values and disagreeing afterwards is the useful pattern: agreement validates the logic, disagreement
localises the window.