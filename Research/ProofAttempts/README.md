# Proof attempts

Preserved proof attempts, including the failed ones, with the reason they failed. A failed attempt
is data: it usually identifies the hypothesis that is doing the work.

Current records are inline in the conjecture files (`## Proof attempts`). Extract them here once
there is more than one attempt per conjecture.

---

## This directory is outside the build

`lake build VonResearch` does **not** build these files. The globs in `lakefile.toml` name the built subtrees explicitly and this one is absent — a
subdirectory outside a glob is outside the suite by construction, with no exemption list and no special-case code (the same mechanism as
`Research/Experiments/manual/`, `AGENTS.md` §6). Run a file deliberately, by path:

    lake env lean Research/ProofAttempts/<File>.lean

Measured on 202 files (`Scripts/attempt-manifest.py`, `VON-C-000439`):

| class | count | why it is kept |
| --- | --- | --- |
| comment-only records of a failed attempt | 151 | Failures are documented with the same care as successes here: the obstruction, the error list, the next approach. These files *are* that documentation, and several are cited by conjecture records as the evidence for a refutation. |
| attempts whose declarations were all promoted into `Von/` | 44 | Superseded, but 11 are named in records as the file where the proof was first written. Deleting them breaks those citations. |
| attempts with declarations the library does not have | 10 | Unfinished or dead-ended. **The only files needing a decision**, and `Scripts/attempt-manifest.py` lists their unpromoted declaration names so the decision needs no reading of all 202. |

## Why they are not maintained

They cannot be. An attempt is written against the API of the day, and 60 of them stopped compiling as Mathlib moved (`Matrix.IsNilpotent`,
`nilpotencyIndex` and friends were removed or renamed). Maintaining them means pinning them to an old toolchain; deleting the cited ones means editing records
to hide their provenance. Excluding them from the build is the only option that keeps both the evidence and a green `lake build VonResearch`.

## The rule this directory exists to enforce

A proof attempt is **temporary**: write it here, compile it, promote the declarations into `Von/`, then delete the file — or leave one comment-only stub
naming where it went. What happened instead is that 202 files accumulated across many iterations with nothing deleting them, and the cost became visible only
when `lake build VonResearch` — a command `AGENTS.md` documents — failed with 146 errors in 60 modules.

`Scripts/attempt-manifest.py` reports the split on every run, so the next attempt at this question starts from a count rather than a guess.
