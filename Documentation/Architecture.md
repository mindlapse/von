# Architecture

## Layering

```text
Von/ public library. Never imports anything under Research/.
  Von.lean the single public entry point; imports every public module
Research/ research workspace. May import Von and Mathlib freely.
Papers/ manuscripts; not Lean code
Documentation/ survey, architecture, experiment logs
Scripts/ audits and developer tooling
```

`lakefile.toml` enforces the build split rather than leaving it to discipline:
`defaultTargets = ["Von"]`, so `lake build` compiles the public library alone, and the research
modules live in a separate `VonResearch` library that only gets built on request.

The dependency rule is one-way: `Research` may use `Von`, `Von` may not use `Research`. The
practical test is `lake build` after deleting `.lake/build` — a research import in a public module
makes the public build fail, which is the intended failure mode.

## What belongs where

| Public (`Von/`) | Research (`Research/`) |
| --- | --- |
| definitions and theorems intended for reuse outside the project | conjectures, exploratory code, partial proofs |
| complete proofs only, no `sorry`, no extra axioms | `native_decide` checks, `#eval` experiments |
| general hypotheses (arbitrary finite types, arbitrary semirings) | concrete instances, bounded verifications |
| names describing the mathematics, not the process | names may cite conjecture identifiers |

A result is promoted by *moving* it: the theorem is reproved in general form in the public module,
and the research record keeps the evidence (the bounded check, the counterexample search) and a
pointer to the promoted declaration.

## Module layout

The public library is organised by mathematical dependency, not by chronology:

* `Von/SetTheory/HF.lean` — hereditarily finite sets, von Neumann numerals, rank.
  Depends only on Mathlib's `ZFC` files.
* `Von/SetTheory/Membership.lean` — finite digraphs, Mostowski collapse, membership graphs.
  Depends on `HF.lean`.

Later modules (`Von/Relations`, `Von/LinearAlgebra`) will depend on these and on Mathlib's
`Matrix`/`SimpleGraph` APIs; nothing depends on the research workspace.

## Lean module-system pitfall

Every `.lean` file in this repository starts with `module` and therefore uses Lean's module system,
under which **declarations are private to the module unless they sit in a `public section`**. The
symptom is silent: the file compiles on its own, `lake build` succeeds, and *importers* see
`unknown identifier` for every declaration in it. Every public module therefore begins with

```lean
@[expose] public section
```

Research files under `Research/` deliberately use plain `import` (no `module`) instead, because
`native_decide` needs the imported declarations to be re-exported at meta level.

## Conventions

* Universes: `ZFSet.{u}` with vertex types at `Type v`; the collapse is polymorphic in the vertex
  universe, since the vertex type of a membership graph lives one universe up.
* `noncomputable` is confined to definitions that genuinely need `Classical.choice` for the
  *witness* of finiteness (`ZFSet.elems`, `Von.collapse`). Computable data lives in `Research/`.
* Finsets of `ZFSet` require classical decidable equality; the library therefore opens `Classical`
  in the noncomputable sections. This is unavoidable: equality of material sets is not decidable.
* `Insert.insert` is written explicitly inside proofs in `namespace ZFSet`, because `HF.insert`
  shadows the bare name there.

## The bridge inventory

`Documentation/Bridges.md` inventories the seven bridges (code, canonical graph, membership matrix, function space,
inclusion order, level profile, distortion) with their preserved/reflected properties, lost information and inverses. It
is the document to read before proposing a new bridge or a new transfer.
