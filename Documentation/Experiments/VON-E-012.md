# VON-E-012 — the extremal transitive sets of the sandwich

**Script:** `Research/Experiments/von-e-012.py` (deterministic, exhaustive over codes below 200 000)
**Output:** `Research/Experiments/von-e-012.json`
**Refutes:** `VON-C-000055` (posed as `VON-P-007` §9 question 1)

## Question

`VON-C-000053` gives `rank x ≤ |x| ≤ T (rank x)` for transitive sets. Which sets attain the lower bound?

## Answer

Not `V_n`, and not the towers. Complete counts for ranks 0–4 (ranks ≥ 5 truncated, see below):

| rank | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| extremal sets | 1 | 1 | 1 | 2 | 8 |

Rank 3: codes `7 = {∅, {∅}, {{∅}}}` and `11 = {∅, {∅}, {∅,{∅}}}`. Code 7 is the decisive witness — transitive,
rank 3, size 3, with mutually incomparable elements.

## Why `V_n` could never have been the answer

`|V_r| = T r = 1, 1, 2, 4, 16, 65536, …`. The full levels maximise *cardinality at a given rank*; they are the
upper end of the sandwich, not the lower. A one-line arithmetic check (`|V_3| = 4 ≠ 3`) settles it without a proof.

## Truncation, stated precisely

Codes below `2^12` cover every set of rank ≤ 4 (rank-4 members have rank ≤ 3, and rank-3 codes are at most 11), so
the ranks 0–4 rows are counts. Rank 5 requires a member of rank 4, whose code can reach 2059, so most rank-5 sets
have codes near `2^2059` — far outside any window. The two rank-5 hits in the JSON are therefore a lower bound, and
the same representation limit recorded in `VON-C-000052` and applies.

## Method note

Cheapest refutation of the programme so far: one script, no proof attempt. The pattern is now explicit — of the
last four hypotheses, three died by computation before a line of Lean was written.
