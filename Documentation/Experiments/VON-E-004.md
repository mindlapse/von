# VON-E-004 — level sizes and closure overlap

**Script:** `Research/Experiments/von-e-004.py` (deterministic, no randomness, ~1 s)
**Output:** `Research/Experiments/von-e-004.json`
**Runs against:** the Ackermann code only — no `ZFSet` evaluation, no Lean.

## Method

The code determines the set, so every question about hereditarily finite sets below a bound is a question
about `Nat`.  Two facts make the script short:

* `dec n = {dec i | i ∈ bitIndices n}`, so the **element codes of `n` are its bit indices** — no decoding
  recursion is needed to traverse, only to compute rank and closure;
* `rank n = 1 + max {rank i | i ∈ bitIndices n}` and the transitive closure is a plain DFS over bit indices.

Exhaustive over `n < 65536`, i.e. all `65536` sets with `rank < 5` (`T 5 = 65536`).

## Question 1 — level sizes (confirms `VON-C-000038`)

| rank `k` | counted | `T (k+1) − T k` | agree |
| --- | --- | --- | --- |
| 0 | 1 | 1 | ✓ |
| 1 | 1 | 1 | ✓ |
| 2 | 2 | 2 | ✓ |
| 3 | 12 | 12 | ✓ |
| 4 | 65520 | 65520 | ✓ |

The experiment and the theorem share only the encoding, so this is an independent cross-check, not the same
computation twice.

## Question 2 — is width determined by `(rank, card)`? (refutes `VON-C-000039`)

**No.**  `17` distinct `(rank, card)` pairs carry more than one width.  Smallest witnesses:

| code | elements by code | set | rank | card | width |
| --- | --- | --- | --- | --- | --- |
| 5 | `{0, 2}` | `{∅, {{∅}}}` | 3 | 2 | 4 |
| 12 | `{2, 3}` | `{{{∅}}, {∅,{∅}}}` | 3 | 2 | 5 |

Interpretation: in code `12` the element `{∅,{∅}}` already contains `{∅}`, which also lies in the closure of the
other element `{{∅}}`; so the two element closures overlap and the union is smaller than the sum would suggest
in one case and larger in the other.  **Width measures closure overlap**, which depth (`rank`) and root breadth
(`card`) cannot see.

## Boundary

`rank < 5` only.  The collisions found are real (each is a statement about a specific code, verified by
decoding), but the claim "17 is the total number below rank 5" is a claim about the run, and nothing here says
anything about rank ≥ 5.

## Reproduce

    python3 Research/Experiments/von-e-004.py

Deterministic; the output JSON is checked in.  The corresponding theorem `Von.card_hfRankEq` is verified
separately in the public library and audited by `Scripts/gate.py`.
