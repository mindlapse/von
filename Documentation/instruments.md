# Instruments

Every script in `Scripts/` answers one question, and this file is the place to look before writing another one. It exists because in one
stretch the same theorem was re-derived from scratch and a duplicate of `statement-duplicates.py` was written — twice the same failure, both
times because the existing instrument was not findable. **Before adding a script, read this list.**

| instrument | the question it answers | run by the gate? |
|---|---|---|
| `Scripts/gate.py` | do all the checks hold? | it *is* the gate |
| `Scripts/AxiomAudit.lean` | does every cited declaration depend only on `propext`, `Classical.choice`, `Quot.sound`? | yes |
| `Scripts/TheoremIndex.py` | where is a declaration, and what exactly does it state (multi-line safe)? `find`/`dupes`/`build` | yes (build + exact-duplicate check) |
| `Scripts/statement-duplicates.py` | are two declarations *near*-duplicates by token similarity? | yes (as of ; `0 strong` required) |
| `Scripts/open-claims-audit.py` | does prose call something open that the library already proves, or cite a name that does not resolve? | yes |
| `Scripts/experiments-audit.py` | does an experiment script run, deterministically, and emit valid JSON? (`Research/Experiments/manual/` is outside the glob and never audited) | **yes, in bounded batches**: only scripts whose source hash is uncached, `--max 2` per gate run, cache in `Documentation/experiments-audit-cache.json`, and it prints how many remain |

## Which instrument answers which question

- **"Does this theorem already exist?"** → `TheoremIndex.py find NAME`, then `statement-duplicates.py` if the name is unknown. Never a bare `grep`:
  a signature may span lines, and a content-plus-keyword filter can discard both halves of one (`RankTower.card_le_tower_of_rank_le` was lost that way).
- **"Is this claim stale?"** → `open-claims-audit.py`.
- **"Is this proof's axiom base clean?"** → `AxiomAudit.lean` (and the gate's axiom check).
- **"Can this experiment be reproduced?"** → `experiments-audit.py` (the gate drains the backlog 2 scripts per run; `--full` audits everything, `--only NAME` one script). **Convention it enforces: every experiment writes a sibling `.json` artefact** — three of mine did not and were caught by it.

## Validation rule

## The instruments check, and its control

`check_instruments_documented` fails when a file in `Scripts/` is absent from this list. Tested by planting `Scripts/_probe_tool.py` and
confirming the gate printed `FAIL Scripts/ files not described in ...` while every other check stayed green; removing it restored the pass.

## Validation rule

An instrument must be shown to *fire* before its silence is believed. `check_theorem_index` was tested with a planted duplicate
(`Von/_GateProbe.lean`) that made the gate fail on cue; `TheoremIndex find` is validated against `card_le_tower_of_rank_le`, a theorem known to
exist. A search that has never returned a match, or a check that has never failed, proves nothing.