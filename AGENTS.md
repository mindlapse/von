# AGENTS.md

Operational guide for anyone — human or automated — working in this repository. It records the
rules the codebase enforces, the conventions it expects, and the specific traps that have already
cost time here. Read it before your first edit; it is shorter than recovering from the traps.

---

## 1. What this repository is

A Lean 4 + Mathlib research programme (`Von/` = public library, `Research/` = workspace, `Papers/`
= manuscripts) about transferring theorems between representations. Everything asserted as proved
is checked by `lake build`; everything asserted as measured is reproducible by a script in
`Scripts/` or `Research/Experiments/`.

**Read order:** `README.md` → `RESEARCH_FRONTIER.md` (current state and next question) →
`Documentation/Architecture.md` (layering) → `Documentation/instruments.md` (what each script is
for) → the last few files in `Research/Conjectures/`.

## 2. Commands

```bash
lake exe cache get              # required on a fresh clone: Mathlib oleans, else the first build is hours
lake build                      # public library only (defaultTargets = ["Von"])
lake build VonResearch          # the research workspace
python3 Scripts/gate.py         # the contract: 11 checks, must pass before any commit

python3 Scripts/TheoremIndex.py build          # refresh Documentation/theorem-index.tsv
python3 Scripts/TheoremIndex.py find NAME      # does this theorem exist, and where?
python3 Scripts/statement-duplicates.py        # near-duplicate statements (0 strong required)
python3 Scripts/open-claims-audit.py           # prose claiming something is open that is proved
python3 Scripts/experiments-audit.py --max 2   # audit the N oldest unaudited experiments
python3 Scripts/experiments-audit.py --full    # audit everything (slow: ~10 min)
```

`lake` lives on `~/.elan/bin`; if `lake` is not on your PATH, add that directory explicitly.

## 3. The gate, and the rule about the gate

`Scripts/gate.py` runs, in order: library build · no research imports in `Von/` · no
`sorry`/`admit` · axiom audit clean · every paper cites only audited declarations · no stale
openness claims in prose · frontier cross-references resolve · declaration
index rebuilt with no duplicate statements · every script documented in
`Documentation/instruments.md` · experiments audited · the explainer site is up to date,
link-clean, and cites only indexed declarations.

**Never weaken a check to make it pass.** A failing check has so far always been a real defect:
a duplicate theorem, a paper citing an unaudited name, an undocumentated script, a 735 MB artefact,
or a script that wrote its output into the working directory. Fix the cause. If a check is
genuinely infeasible, it may be excluded **only** with a printed reason and a recorded note of the
debt (see `EXEMPT` in `Scripts/experiments-audit.py`).

## 4. Non-negotiable invariants

1. **`Von/` never imports `Research/`.** One-way dependency; `lakefile.toml` enforces it.
2. **No `sorry`, `admit`, or extra axioms in `Von/`.** Every audited declaration depends only on
   `propext`, `Classical.choice`, `Quot.sound`.
3. **A paper may cite only declarations present in `Scripts/AxiomAudit.lean`.** Add the
   `#print axioms Von.name` line *before* or with the paper edit, or the gate fails.
4. **Records are append-only in spirit.** Never silently edit a claim to be true. Retract it in
   every place it appears, in the same iteration, and say what replaced it (`VON-C-000334` is the
   governing example: the retraction was applied to the record, the index *and* the paper).
5. **Module files export only `public` declarations.** In a file starting with `module`, a
   `theorem` without `public` is invisible to importers — the build passes and the name silently
   does not resolve. This has caused three separate failures here.
6. **Measure before stating, and test by increasing the parameter** — not by adding samples at the
   values already tried. Five laws in this programme died exactly that way.
7. **Search before proving.** `TheoremIndex.py find` first, `statement-duplicates.py` second. A
   theorem already in the library is not a discovery, and re-deriving one wastes an iteration.

## 5. Adding a theorem

1. Check it is not already there: `TheoremIndex.py find`, then `statement-duplicates.py`.
2. Write it in the right module; general hypotheses (arbitrary types, semirings), Mathlib
   abstractions where they exist.
3. `lake build` clean; add `#print axioms Von.name` to `Scripts/AxiomAudit.lean`.
4. Record it: a `Research/Conjectures/VON-C-NNNNNN.md` file, a row in `Research/Conjectures/index.md`,
   and a `§F<n>` section in `RESEARCH_FRONTIER.md` if it moves the frontier.
5. If a paper states it, cite the declaration by name in the paper.

## 6. Adding an experiment

- One script per question, `Research/Experiments/von-e-NNN.py`, with a docstring that states the
  question and the claim being tested.
- **Deterministic**: identical stdout on two runs (the audit runs it twice).
- **Fast enough**: under ~120 s. If it cannot be, say so in the docstring and register the debt.
- **Emits a sibling artefact**: `pathlib.Path(__file__).with_suffix(".json")` — never a bare
  filename, which scatters files into whatever directory the script was run from.
- **The artefact is a summary, not a dump.** Counts, verdicts, parameters, extremal witnesses.
  The audit rejects anything over 1 MB; one dump was 735 MB.
- Record the result in the register, and never cite an experiment number that does not exist.
- **Scripts too slow or too memory-hungry to audit go in `Research/Experiments/manual/`.**  The audit
  globs `Research/Experiments/*.py` non-recursively, so a subdirectory is outside the suite by
  construction — there is no exemption list and no special-case code.  `manual/README.md` must say
  why each script is there.  Run such a script deliberately by path.

## 7. Traps that have actually cost time here

| trap | what happens | what to do |
| --- | --- | --- |
| `grep 'a\|b\|c'` | `\|` is a literal pipe in basic regex; matches nothing or the wrong thing | use `-E`, or one `grep` per symbol |
| `grep X \| grep 'theorem'` | a signature spanning lines has the name and the type fragments on different lines, so each filter discards the other's half — this hid `RankTower.card_le_tower_of_rank_le` and it was re-derived from scratch | `TheoremIndex.py find` |
| `str.replace(old, new)` | silently matches nothing (often a missing trailing newline), the build then "passes" on unchanged code, and a non-existent result gets reported | verify the symbol exists **after** the edit |
| `write_file` on a file not fully read | refuses, or the tool reports a partial-read refusal — nothing is written | `read_file` first, then `patch` with an anchor |
| `set_option ... in` at file top | not a module command | restructure the proof instead |
| `--only NAME` in the experiments audit | substring match: `--only von-e-19` selects nine scripts | pass the full name |
| `sed -i`, heredocs, `cat >` for edits | untracked, unreviewable, and easy to corrupt | `read_file` / `patch` / `write_file` |
| heredoc JSON in shell | quoting mangles it | write files with the file tools |

## 8. House style

- Prose is plain and declarative; no marketing adjectives. Numbers carry their source (an
  experiment id, a record id, or a declaration name).
- Novelty is never claimed from absence. Existing results are credited explicitly, and the papers
  distinguish "classical object" from "new transfer".
- Failures are documented with the same care as successes: the refutation, the witness, the
  obstruction, and the next approach.
- Frontier sections are replaced when settled, not appended to forever — the file describes where
  mathematics can go next, not everything that has been done.
- When a check, instrument or claim turns out to be wrong, say so in the record. Several of the
  best entries in `Research/Conjectures/` are self-corrections.

## 9. Where things go

    a new theorem            Von/<Area>/<Module>.lean      + AxiomAudit line
    a new conjecture         Research/Conjectures/VON-C-NNNNNN.md   + index.md row
    a new experiment         Research/Experiments/von-e-NNN.py      + its .json artefact
    a new instrument         Scripts/<name>.py              + Documentation/instruments.md row
    a paper                  Papers/VON-P-NNN-<slug>.md     + Papers/Index.md row
    frontier movement        RESEARCH_FRONTIER.md §F<n>

If you find this file incomplete, add the trap you just hit. That is the point of it.