# Experiments audit — `Scripts/experiments-audit.py`

The experimental asset is only worth what its reproducibility is worth. This is the instrument that keeps it
honest: it discovers `Research/Experiments/*.py`, runs each **twice**, and checks three properties per script.

## Checks

1. **Runs**: exits zero within the timeout.
2. **Deterministic**: byte-identical stdout on two runs. Every experiment in this programme must be reproducible;
   a randomised search is allowed only if its seed is fixed.
3. **Artefact**: a sibling `.json` exists and parses.

Exit status is non-zero if anything fails, so the audit can gate a publication sweep.

## Why not inside `Scripts/gate.py`

The gate runs on every change and must stay fast; this takes minutes. Two instruments, two cadences:

* `Scripts/gate.py` — 5 checks, seconds, every change, guards the **library** (build, no research imports, no
  `sorry`, axiom audit, paper citations).
* `Scripts/experiments-audit.py` — reproducibility and artefacts, minutes, periodic, guards the **experiment
  workspace**.

Putting the slow check in the gate would tempt a future agent to weaken it for speed, which `§13` forbids.

## Result of the first audit (11 scripts)

    11/11 scripts pass

All eleven experiments run, are deterministic, and emit valid JSON. No failures to fix — the asset was already
sound, and now that is a recorded fact rather than an assumption.

## The audit was shown to fail before being trusted

Two deliberately broken scripts were injected:

* one printing `random.random()` → reported **nondeterministic** (two distinct hashes);
* one emitting no `.json` → reported **missing artefact**;

and the exit status was confirmed to be **1** with the broken scripts present and **0** when clean. A check that
has never failed is not evidence; it is decoration. This one is documented as having failed on demand.
