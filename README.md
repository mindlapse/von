# Von

**A research programme about representation, built in Lean 4.**

Most mathematical objects can be written down in several faithful ways — a finite set as a
membership graph, as a binary number, as a matrix. Each representation exposes some structure and
hides the rest. Von asks a single question in many forms: *what survives when you change the
representation, and what can you learn by making the change?*

Every claim here is checked by Lean against Mathlib. Nothing in the public library uses `sorry`,
and every declaration cited by a paper is audited to depend only on the three standard axioms.

---

## The idea in one example

A hereditarily finite set `x` gets an **Ackermann code** `A(x) = Σ_{y∈x} 2^{A(y)}` — a single
natural number that remembers everything. Under that coding:

| set operation | becomes |
| --- | --- |
| `S ⊆ T` | bitwise containment: `A S &&& A T = A S` |
| `S ∩ T` | `A S &&& A T` |
| symmetric difference | `A S ^^^ A T` |
| `rank x` | iterated logarithm of `A x`, exactly |
| the membership matrix's nilpotency index | `1 + log*  (A x)` |

So a set-theoretic object, a binary number, and a matrix share one invariant, and each operation is
cheap in one representation and expensive in another. That is the pattern the programme hunts for:
theorems that transfer because the representations agree, and theorems that fail to transfer
because they do not.

Recent work follows the same idea into **cost**: given a `0/1` matrix, how small a membership
structure can realise it, and what does that cost see about the matrix? (Answer: the bracket is
`k ≤ m(A) ≤ 2k + 1`, and the patterns at the floor are exactly the singular ones.)

---

## Start here

| If you want to… | read |
| --- | --- |
| understand what the programme is doing *now* | [`RESEARCH_FRONTIER.md`](RESEARCH_FRONTIER.md) — the live frontier and the next actionable question |
| **be taught the mathematics from zero** | [`Website/index.html`](Website/index.html) — an interactive site: every headline theorem with a plain-English reading, a diagram, and a step-by-step walkthrough of the proof |
| see the mathematics in prose | [`Papers/`](Papers/) — 17 formalisation reports, indexed in [`Papers/Index.md`](Papers/Index.md) |
| see what is proved and how | [`Documentation/Modules.md`](Documentation/Modules.md) — the library, module by module |
| see the record of what failed | [`Research/Conjectures/`](Research/Conjectures/) — 366 entries, refutations kept verbatim |
| work on the repo | [`AGENTS.md`](AGENTS.md) — commands, invariants, and the traps |

The site is generated from `Website/content/` by `Scripts/build-website.py`; open
`Website/index.html` directly (no server, no build step), or start at
[`Website/start.html`](Website/start.html) for a twenty-stop guided tour. Every statement it shows is
copied from `Documentation/theorem-index.tsv` at build time, so a page cannot claim a theorem the
library does not declare.

## Quick start

```bash
lake exe cache get    # fetch Mathlib's prebuilt oleans (otherwise a first build takes hours)
lake build            # the public library only (42 modules)
python3 Scripts/gate.py   # 12 checks: build, axioms, duplicates, docs, experiments, statements-vs-prose, site
```

Requires `elan` (Lean `v4.36.0`, pinned in `lean-toolchain`) and Python 3.  Mathlib is pinned in
`lake-manifest.json`, so the cache matches the toolchain.

The gate is the contract. It will not pass if the library contains `sorry`, if a paper cites a
declaration that is not axiom-audited, if two declarations state the same thing, if a script is
undocumented, or if an experiment fails to run deterministically and emit its artefact.

## What is in here

    Von/                 the public Lean library — complete proofs, no research imports
    Von.lean             single entry point; imports every public module
    Papers/              manuscripts, one per coherent contribution, each citing Lean declarations
    Website/             the interactive explainer site (generated from Website/content/)
    Research/            the research workspace
      Conjectures/       the register: every conjecture, refutation and correction, with reasons
      Experiments/       one Python script per question, plus the JSON artefact it emits
      ProofAttempts/     attempts that name their obstruction, kept as evidence
      Literature/        what was read and what it changed
    Documentation/       architecture, module reference, frontier reviews, instrument list
    Scripts/             the instruments: gate, axiom audit, declaration index, experiments audit
    RESEARCH_FRONTIER.md where the mathematics currently stands

## How the research is done

Work proceeds in iterations, and each one ends by naming its successor: identify a relationship →
conjecture → measure it → prove or refute → integrate → ask what just became possible. The
discipline that holds it together is that **failures are data**: a refuted conjecture is recorded
with its witness, a proof attempt that does not compile is kept with the obstruction named, and a
claim that turns out to be wrong is retracted in every place it appears rather than quietly edited.

Three habits are enforced rather than encouraged:

1. **Measure before stating.** A law seen at small values of a parameter is tested by increasing
   that parameter, not by adding samples at the values already tried.
2. **Search before proving.** Absence from Mathlib is not novelty, and a theorem that already
   exists in this library is not a discovery. `Scripts/TheoremIndex.py find NAME` is the tool.
3. **Distrust the instrument first.** Every silent-failure story in this repo — a regex that hid a
   lemma, a build that proved nothing, an artefact that was a 735 MB data dump — is written down.

## Status

    42 Lean modules · 786 declarations indexed · 608 axiom-audited
    17 papers · 366 conjecture records · 201 experiments (all audited, deterministic)
    gate: 12 checks · no sorry · axioms: propext, Classical.choice, Quot.sound
    Website/            interactive explainer: 26 theorem pages, 34 concept pages, generated and gate-checked

## Credit where it is due

The mathematics this builds on is classical: the Ackermann bijection, Mostowski collapse, von
Neumann and Zermelo numerals, the 0/1 maximal-determinant problem, the `log*` of a tower. Where a
result is an existing theorem in a new dress, the paper says so. What is offered as new is the
*transfer* — which invariants survive a change of representation, and what the change costs.

## Licence and reuse

Split by content type:

| what | licence |
| --- | --- |
| Lean code (`Von/`, `Scripts/`, experiment scripts) | **Apache-2.0** — see [`LICENSE`](LICENSE) |
| papers and prose (`Papers/`, `Documentation/`, this README) | **CC BY 4.0** — see [`Papers/LICENSE`](Papers/LICENSE) |

Apache-2.0 is the licence Mathlib uses, so the library composes with it without friction; the prose
is CC BY so it can be quoted and translated with attribution.  The library is meant to be usable on
its own: take `Von/`, ignore `Research/`.  [`CONTRIBUTING.md`](CONTRIBUTING.md) has the bar a module
has to clear before it enters `Von/`.
