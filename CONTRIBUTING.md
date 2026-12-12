# Contributing

## Before writing code

1. Check `Documentation/Investigation/` for whether Mathlib already provides the construction. If
   it does, use it. If it nearly does, extend it or state the gap in the survey.
2. Check `Research/Conjectures/index.md` for an existing identifier covering the statement. Do not
   open a duplicate.
3. File a task with the the backlog tool (project `von`, user `neumann`) carrying the mathematical
   question, the dependencies and the acceptance criterion — not just the symptom.

## Public library rules (`Von/`)

* No `sorry`, no `admit`, no new axioms. Run `python3 Scripts/gate.py`: it builds the public
  library, rejects research imports in `Von/`, rejects `sorry`/`admit` tokens outside comments, and
  checks that every declaration in `Scripts/AxiomAudit.lean` depends only on `propext`,
  `Classical.choice`, `Quot.sound`. Adding a public theorem means adding it to the audit.
* Complete proofs, general hypotheses (arbitrary finite types, arbitrary semirings, arbitrary
  index types where possible), names that describe the mathematics.
* Imports follow mathematical dependency. `Von/` never imports `Research/`; if `lake build` alone
  fails after your change, that is the rule biting.
* Do not name public declarations after experiments, conjectures or iterations.
* One module per mathematical topic, with a module docstring listing the main definitions and the
  main results.

## Research workspace rules (`Research/`)

* Free to be incomplete, but never silently: a `sorry` in research code must be accompanied by a
  status line in the relevant conjecture record.
* Bounded checks are recorded with their bound and their trust base.
* A conjecture that changes gets a successor id; the original is marked `SUPERSEDED` with a pointer.

## Definition of done

A theorem is done when: it compiles in the pinned toolchain, the axiom audit is clean, the paper or
result note names the declaration, and the task is closed with the evidence in its description
(paths, command, counts).
## Licensing of contributions

Contributions are accepted under the licences above: Lean code (including scripts) under
Apache-2.0, prose and papers under CC BY 4.0.  By opening a pull request you agree that your
contribution may be distributed under those terms.  No copyright assignment is asked for — the
attribution stays with you, which is why the papers keep per-claim provenance in the register.
