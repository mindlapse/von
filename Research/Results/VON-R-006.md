# VON-R-006 — publication repair, and the gate gains a fifth check

**Iteration 35. Deliverables: corrected `VON-P-002`/`VON-P-003`, and a mechanical citation check in
`Scripts/gate.py`.**

## What was repaired

`VON-C-000043` established that the width-based "sandwich" upper bound carries no independent information about
the Ackermann code: `A x < T (|tc x|)` follows from `A x < T (rank x + 1)` plus `rank_succ_le_card_tc`.  Both
papers had presented it as a bound *on the code*.

*`VON-P-002`* — item 4 of §9 replaced: the sandwich is now stated as the three-link chain
`T (rank x) ≤ A x < T (rank x + 1) ≤ T (|tc x|)`, with an explicit note that links 1–2 are the rank
characterisation and link 3 is a consequence, so the width never constrains the code beyond what the rank does.
The section also now carries the level-size theorem (`|{rank = k}| = T (k+1) − T k`) and the sharp width bound.

*`VON-P-003`* — the set ↔ graph paragraph upgraded from bounded to **exact**: `height v = rank v`
(`Von.height_eq_rank`) and `height root = rank x` (`Von.height_tcRoot`), superseding the one-sided
`sup_height_le` used in Theorem 4.5's proof.  A new open question records the width correction.

## The gate check, and why it is not decoration

The traceability rule ("every theorem in a paper names the declaration that establishes it") was only
*aspirational*: nothing verified that the named declarations were in the axiom audit.  A scan found **26** cited
declarations the audit did not cover — all real (no phantom citations), but unverified.  All 26 added: the audit
is now 200 declarations.

A fifth gate check now enforces this: every `Von.<name>` in `Papers/` must appear in `Scripts/AxiomAudit.lean`.

**The check was verified by breaking it.** Appending `Von.thisDeclarationDoesNotExist` to `VON-P-004` produced

    FAIL  papers cite declarations the axiom audit does not cover
          VON-P-004-hereditarily-finite-category.md: thisDeclarationDoesNotExist

and exit 1; removing it restored `ok all 4 papers cite only audited declarations`.  Without that injection the
check would have been untested code guarding the only rule the papers are accountable to.

## Two process failures worth naming

1. The first probe attempt reported `exit 1` with empty stdout, which I nearly read as "the check fired".  It
   had not run at all: `lake` is not on the PATH of a code-execution subprocess, so `check_build()` crashed.
   **A failing exit code is not evidence about which check failed.**  Rerunning through the shell, where the
   `elan` shims live, gave the real output.
2. The check's own regex was written with doubled backslashes through a heredoc; I verified the file's actual
   bytes rather than trusting what I thought I had written.  It was correct — but "the check passes" is
   ambiguous between *the property holds* and *the check matches nothing*, and only reading the bytes
   distinguishes them.

## State of the assets

* library: 16 modules, 200 audited declarations, `propext, Classical.choice, Quot.sound` only
* experiments: 9 scripts (`VON-E-001` … `006`), all deterministic with checked-in JSON
* papers: 4, all with citation coverage now mechanically enforced
* register: 43 records; 2 open tasks
