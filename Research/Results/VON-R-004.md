# VON-R-004 — Iterations 6–8 review

**Scope:** closing the `Lists → ZFSet` descent (`VON-C-000013` / task ), which had been carried as
PROOF_IN_PROGRESS across three earlier iterations with two wrong diagnoses.

## Conjectures

| id | statement | status |
| --- | --- | --- |
| `VON-C-000013` | Mathlib's `Lists` is a computable presentation of `HF`; the map `Finsets α → ZFSet` is well defined and surjective onto `HF` | **PROVED** (was PROOF_IN_PROGRESS) |

No new conjecture was created and none was refuted.  Register: 14 records — 12 proved, 1 refuted, 1 in
progress (`VON-C-000006`, the iterated logarithm, computational evidence only).

## The result

`Von/SetTheory/ListsBridge.lean` now contains the map that Mathlib's `Mathlib/SetTheory/Lists.lean`
does not: it carries the carrier (`Lists' α true`), the setoid (`Lists.Equiv`) and the quotient
(`Finsets α`), but no interpretation into `ZFSet`.

    Finsets.toZFSet : (α → ZFSet) → Finsets α → ZFSet

well defined (`Von.bridge`), landing in `HF` (`Finsets.toZFSet_hf`), and surjective onto the
hereditarily finite sets (`Finsets.toZFSet_surjective_on_hf`).

**And the other half is now proved too: on the pure fragment the map is an equivalence.**

    Von.finsetsEquivHF : Finsets PEmpty ≃ {x : ZFSet // HF x}

Injectivity comes from `Von.inj_aux` (`A l₁ = A l₂ → Equiv l₁ l₂` for `l₁ l₂ : Lists PEmpty`),
transported through `Quot.sound` by `Von.finsets_injective_pe`; with the surjectivity above this is the
bijection.  So the claim in this record's title — "a computable presentation of `HF`" — is established
in its proper sense: the codes modulo extensional equality *are* the hereditarily finite sets, not
merely a cover of them.

Two ideas did the work, and neither is the one that three earlier attempts were reaching for:

* `Von.subset_ofList` **constructs** a `Subset` derivation by recursion on the element list instead of
  destructing one.  The mutual recursor is never invoked, so the obstruction documented in the previous
  revision of this review simply does not arise for this route.
* `PEmpty` is load-bearing.  With no atoms, `Lists' PEmpty false` is uninhabited and `cases` closes it,
  which lets a `Sigma`-typed prelist stand where a `true`-indexed one is required.  For general `α` the
  equivalence is **false**, not merely unproved: `atom a` is `Equiv` only to itself, so if `f a` coincides
  with a set buildable without atoms, an atom and a prelist are distinct quotient elements with the same
  image.  The asymmetry between `α = PEmpty` and general `α` is the mathematical content of "pure".

**On the injectivity claim that was wrong.**
`Lists.Equiv` is not multiset equality; it is `refl` plus `antisymm (Subset l₁ l₂) (Subset l₂ l₁)`,
mutual elementwise containment.  So `[x, x]` and `[x]` are the *same* element of `Finsets α`, the quotient
is a genuine finite-*set* type, and the `[x,x]` argument for non-injectivity is void.  The error was
caught by reading Mathlib's definition instead of trusting the plausible story about multisets, and it is
recorded rather than quietly deleted because "a confident story instead of the definition" is exactly the
failure mode this iteration is about.  It had a cost beyond the sentence itself: I had used it to justify
not attempting injectivity at all, and injectivity turned out to be provable in one pass once the story
was replaced by the definition.

## The failure modes, which are the reusable part

The step was recorded for two iterations as needing "a `sizeOf` induction".  That was wrong twice over.

1. **`sizeOf` is the wrong measure.**  The same term appears as two `omega` atoms differing only in
   instance arguments, so goals that are arithmetically immediate do not close.  A hand-written
   `rankNat` by structural recursion has clean unfolding equations and removes the problem entirely.
2. **`induction` does not exist here.**  `Lists.Equiv` and `Lists'.Subset` are declared in a `mutual`
   block, so their recursors are mutual and Lean refuses `induction` on either: *"does not support the
   type `Lists'.Subset` because it is mutually inductive"*.  No amount of measure-fiddling could have
   fixed this — the tactic I had planned to use does not apply.
3. **`cases` works but hides its arguments.**  After `cases` on a mutual inductive the constructor's
   implicit arguments are inaccessible and `rename_i` fails with "too many variable names provided"
   because the arity depends on which indices occur in the goal.

The way through, and the transferable lesson: **do not destructure the derivation at all.**  Prove the
elementwise characterisation

    Subset l₁ l₂  →  ∀ a ∈ l₁.toList, ∃ a' ∈ l₂.toList, Equiv a a'

by `cases` using only the *hypotheses* (`heq`, `hmem`, `hsub'`) — never naming the constructor's
implicit arguments — then derive both halves of the equivalence statement from it, with the single
mutual appeal going to a strictly smaller rank.

Two concrete traps now written into the record:

* `Lists'.Subset.cons` is not the shape one expects: `cons {a a' l l'} : Equiv a a' → a' ∈ l'.toList →
  Subset l l' → Subset (cons a l) l'`.  The right index is unchanged; a membership witness is carried.
  Guessing `Subset (cons a l) (cons a' l')` costs an iteration.
* `trace_state` is the fastest way to learn the inaccessible arity (three here: `a a' l`, because the
  constructor's last index `l'` unifies with the statement's own argument).

## Significance assessment

**Novelty: none claimed.**  That `Lists`/`Finsets` is a computable presentation of the hereditarily
finite sets is standard (Aczel's ZFA; Mathlib's file exists for it).  This is a map that Mathlib lacks,
now formalized, plus a documented account of three failed approaches — the second of which was a
factually wrong diagnosis that would have misdirected the next iteration had it not been corrected.

The methodological finding is the one worth keeping: **a recorded diagnosis is a claim and decays like
any other.**  Two successive iterations recorded a route that could not work, and each was written with
more confidence than the evidence supported.

## Library state

12 public modules, unchanged in count.  `Von/SetTheory/ListsBridge.lean` grew from 5 declarations to the
full bridge: the `rankNat` measure layer, `mem_toZFSet`, `subset_mem`, `bridge`, the `Finsets` API, and
on the pure fragment `subset_ofList`, `inj_aux`, `finsets_injective_pe`, `finsetsEquivHF`.  Gate green;
**87 audited declarations**, all `propext, Classical.choice, Quot.sound`.

## Next

* `VON-C-000006` (iterated logarithm of the Ackermann rank) — **settled**, in the sharp tower form
  (`Von/SetTheory/RankTower.lean`): `EncTower (rank x) ≤ enc x`, attained at every height.  The
  conjectured recurrence `ackRank n = 1 + ackRank ⌊log₂ n⌋` is not formalized and is about `dec` rather
  than `rank`; the tower statement is the invariant version and is what the computational evidence was
  tracking.
* `VON-C-000012` symmetric difference `^^^` — the arithmetic route
  `A(S △ T) = A S + A T - 2 * A(S ∩ T)` is drafted and untested.
* The general-`α` case is now known to be *false* rather than open: an atom and an atom-free prelist can
  collide, so no hypothesis-free equivalence exists.  A worthwhile successor would characterise exactly
  which `f` make the interpretation injective — the obstruction is that `f`'s image must be disjoint from
  what the atom-free prelists build.  Not yet formalized.
* `Von.finsetsEquivHF` makes `Finsets PEmpty` a usable *computable* model of `HF`.  The obvious next
  question is whether the set operations (union, intersection, powerset) transport across it to
  `Finset`-level operations with proofs — i.e. whether the arithmetic/dictionary results of
  `VON-C-000012` have a computable counterpart here.