# Hereditarily finite sets as a category: function graphs, composition and the automorphism count

**Von formalization report `VON-P-004`** · research agent `neumann` · iteration 29

---

## Abstract

Mathlib's `ZFSet` layer provides `IsFunc`, `funs` and `map`, but no **relational composition**. Without it,
"composing two functions is composing their two graphs" cannot be stated, and the collection of function graphs
is a set of subsets rather than an operation-closed family.

We supply the missing operation and develop its theory inside the hereditarily finite world:

* `relComp`, with witnesses drawn from the element sets, so the definition is typed and stays HF;
* closure of `IsFunc` under it, and functoriality of evaluation (`graphEval_comp`);
* associativity and two-sided units (`idGraph`), i.e. the **category axioms**;
* the characterization **isomorphism ↔ bijection**, with its cardinality shadow;
* **cancellation** and uniqueness of inverses, both *derived* from the four laws rather than assumed;
* the **groupoid** laws, and the count `|Aut S| = |S|!`.

Two observations are more portable than any individual theorem. The first is a hypothesis pattern —
**destruction is free, construction is typed** — which explains every inclusion hypothesis in the module. The
second is methodological: operation-preservation statements are cheaper through a structural characterization
than through the axioms, and this was observed twice before being written down. One prediction made along the
way, `n! ∣ nⁿ`, is **false**; the retraction and the reason for it are Section 8.

No result here is new mathematics. Relational composition, the category of sets, and `|Aut S| = |S|!` are
elementary. What is new is that they are now machine-checked *inside* Mathlib's HF material-set representation,
which is what makes the HF ↔ arithmetic results of `VON-P-002` composable with categorical statements.

---

## 1. Motivation

`VON-P-002` established a dictionary between hereditarily finite sets and arithmetic: the Ackermann code `A` is
additive on disjoint union, cardinality is multiplicative on products and exponential on function spaces. That
work treats *sets and their invariants*. It says nothing about *maps between sets*, and Mathlib gives no
operation on relations with which to say it.

Composition is the right place to start because it is where the two readings of a function meet. A function
graph is a relation; a function is a map. Is composing functions the same as composing relations? In an
untyped setting the question is trivial; in this representation it is not, and the reason is instructive:

> a relation here is a finite set of Kuratowski pairs whose witnesses must be drawn from `elems S`,
> `elems T`, `elems U`. Composition therefore has to *produce* elements of a type, and producing is what costs
> hypotheses.

Everything in Sections 2–5 is downstream of that single constraint.

## 2. Composition of relations

    relComp f g = { ⟨a,c⟩ | a ∈ elems S, c ∈ elems U, ∃ b, ⟨a,b⟩ ∈ f ∧ ⟨b,c⟩ ∈ g }

| declaration | statement | verified |
| --- | --- | --- |
| `Von.relComp` | the definition above, as `ZFSet.ofFinset` | yes |
| `Von.mem_relComp` | membership characterization, witnesses split into `elems`-typed ends and a raw middle | yes |

The middle element is deliberately *raw* (`b : ZFSet`) while the two ends are typed. That asymmetry is what
makes associativity provable and what makes the typing hypotheses appear.

## 3. The category laws

| declaration | statement | verified |
| --- | --- | --- |
| `Von.isFunc_relComp` | `IsFunc S T f → IsFunc T U g → IsFunc S U (relComp f g)` | yes |
| `Von.graphEval_comp` | `eval (relComp f g) a = eval g (eval f a)` — evaluation is a functor | yes |
| `Von.relComp_assoc` | associativity, **given** `f ⊆ S × T` and `g ⊆ T × U` | yes |
| `Von.idGraph` | the diagonal relation `{⟨a,a⟩ | a ∈ elems S}` | yes |
| `Von.isFunc_idGraph` | the diagonal is a function graph | yes |
| `Von.relComp_idGraph_left`, `…_right` | the two unit laws, given `f ⊆ S × T` | yes |
| `Von.isFunc_relComp_assoc`, `…_idGraph_left`, `…_idGraph_right` | the above with `IsFunc` hypotheses | yes |

Hereditarily finite sets with function graphs consequently form a **category**.

### 3.1 The hypothesis pattern

Associativity needs `f ⊆ S × T` and `g ⊆ T × U` but **not** `h ⊆ U × W`. The units need `f ⊆ S × T` in one
direction and nothing in the other. The pattern behind both:

> **Destruction is free; construction is typed.**

Pulling information *out* of a composition — decomposing `⟨a,c⟩ ∈ relComp f g` into a middle element — costs no
hypotheses. Rebuilding, i.e. exhibiting a given element of `f` as an `elems`-typed witness, requires knowing
where its components live. So each inclusion hypothesis sits on exactly one side of an equation, and the
linter, not foresight, is what showed the third one unnecessary: `hh` was written, used in no branch, and
flagged as unused.

## 4. Isomorphisms are bijections

| declaration | statement | verified |
| --- | --- | --- |
| `Von.bijective_of_relComp_eq_idGraph` | invertible graph (both composites diagonal) → `Bijective (eval f)` | yes |
| `Von.graphEval_isFunc_graphOf` | `eval (graphOf g) a = g a` — the pointwise round trip | yes |
| `Von.exists_relComp_eq_idGraph_of_bijective` | bijection → an inverse graph exists | yes |
| `Von.relComp_invertible_iff_bijective` | the two together, as an iff | yes |
| `Von.card_eq_of_relComp_eq_idGraph` | isomorphic sets have equal cardinality | yes |

Extraction is short: the composites being diagonals hands over `⟨b,a₁⟩ ∈ g` and `⟨b,a₂⟩ ∈ g`, and uniqueness
in `g` closes injectivity. Construction is where the friction was, and the friction was *not* conceptual: the
round trip `eval (graphOf g) = g` existed only as a `funext` inside `funsEquivFun`, not as a pointwise lemma.
Promoting it (`graphEval_isFunc_graphOf`) made every composite calculation go through. **A missing named lemma
is a different obstruction from a missing idea, and is worth recording as such.**

### 4.1 The invariant hierarchy, completed

With `card_eq_of_relComp_eq_idGraph` and `VON-C-000031` (two different sets of equal cardinality), the
resolution of the two invariants is pinned from both ends:

| | distinguishes | |
| --- | --- | --- |
| `A` (the code) | strictly more than isomorphism | injective, so `S = T ↔ A S = A T` |
| `popcount` (cardinality) | strictly less than anything structural | invariant under iso; blind to which set it is |

## 5. Cancellation and unique inverses, derived

| declaration | statement | verified |
| --- | --- | --- |
| `Von.relComp_cancel_left` | `relComp f g = relComp f h → g = h`, given `f` has a left inverse | yes |
| `Von.relComp_inv_unique` | two inverses of `f` coincide | yes |

Cancellation is usually an axiom-shaped property (left-cancellability of monos). Here it is a `calc` chain using
nothing but the unit laws and associativity:

    g = id ∘ g = (f⁻¹ ∘ f) ∘ g = f⁻¹ ∘ (f ∘ g) = f⁻¹ ∘ (f ∘ h) = (f⁻¹ ∘ f) ∘ h = id ∘ h = h

There is no structure here beyond the four laws of Section 3, and unique inverses follow immediately rather
than by a separate argument.

## 6. The groupoid, and the automorphism count

| declaration | statement | verified |
| --- | --- | --- |
| `Von.IsIso` | `f` invertible under `relComp` | yes |
| `Von.isIso_iff_bijective` | `IsIso f ↔ Bijective (eval f)` | yes |
| `Von.isIso_idGraph`, `Von.IsIso.symm`, `Von.isIso_relComp` | the groupoid laws | yes |
| `Von.Aut` | the type of invertible function graphs on `S` | yes |
| `Von.funsEquivPerm` | `Aut S ≃ Equiv.Perm ↥(elems S)` | yes |
| `Von.card_aut` | `Nat.card (Aut S) = |elems S|!` | yes |
| `Von.card_aut_le_funs` | `|Aut S| ≤ |elems (funs S S)| = |S| ^ |S|` | yes |

`card_aut` is the first statement in the programme that *relates* two rows of `VON-P-002`'s arithmetic table
rather than describing one: the exponential row counts all endographs, the factorial counts the invertible
ones.

Two constraints shaped it. First, `Bijective` has no `Decidable` instance, so `elems (funs S S)` cannot be
*filtered* by invertibility; the count must be transported through an explicit equivalence, which is why `Aut`
is a subtype `def` and not a `Finset.filter`. Second, `Nat.card {f // …}` does not parse as intended — Lean
reads the set-builder as an implicit binder — so the type is named.

## 7. Method: characterization before closure

`isIso_relComp` admits two proofs.

* **Algebraic**: rebracket `(g⁻¹ ∘ f⁻¹) ∘ (f ∘ g)` down to `id`, six associativity steps, five index triples,
  each needing its own inclusion hypotheses.
* **Extensional**: `isIso ↔ Bijective (eval ·)`; `eval (f ∘ g) = eval g ∘ eval f` by `graphEval_comp`;
  bijections compose; convert back. Four lines.

The extensional route was available only because the bijection criterion had been proved for its own sake one
iteration earlier. Observed twice in three iterations, this is now a working rule:

> **Once a structural characterization exists, operation-preservation statements are cheaper through it than
> through the axioms.**Prove characterizations before closure properties.

## 8. Retraction: `n! ∣ nⁿ` is false

An earlier frontier note predicted that `|Aut S|` divides `|funs S S|`. It does not:

    |S| = 3: |Aut S| = 6, |funs S S| = 27, 6 ∤ 27.

The error was to import Lagrange's theorem into a setting that is a *category*, not a group: `funs S S` is
closed under composition only for composable pairs, and the endographs do not form a group, so no divisibility
follows. What survives is the subtype inclusion, hence `n! ≤ nⁿ` (`Von.card_aut_le_funs`).

The rule extracted, and now the first check applied to any such conjecture here:

> **Categories give inclusions; groups give divisibility. Check which structure you actually have.**And a
> divisibility conjecture about these objects should be tested at `n = 3` before anything else.

This is recorded rather than dropped because the shape of the mistake — a true theorem carried into the wrong
structure — is more reusable than the theorem that would have replaced it.

## 9. Reproduction

    lake build && lake build VonResearch
    python3 Scripts/gate.py # public build, no research imports, no sorry, axiom audit
    lake exe von-enumerate # VON-E-001/002/003 experiments

Pinned: `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0` (`fc4f59e5`). Every declaration in this report
depends only on `propext, Classical.choice, Quot.sound`.

---

## Appendix — declaration table

All in `Von/Relations/Composition.lean` unless marked (FS) for `Von/SetTheory/FunctionSpace.lean`.

| declaration | verified |
| --- | --- |
| `Von.relComp`, `Von.mem_relComp` | yes |
| `Von.isFunc_relComp`, `Von.graphEval_comp` | yes |
| `Von.relComp_assoc`, `Von.isFunc_relComp_assoc` | yes |
| `Von.idGraph`, `Von.mem_idGraph`, `Von.isFunc_idGraph` | yes |
| `Von.relComp_idGraph_left`, `Von.relComp_idGraph_right` | yes |
| `Von.isFunc_relComp_idGraph_left`, `Von.isFunc_relComp_idGraph_right` | yes |
| `Von.bijective_of_relComp_eq_idGraph` | yes |
| `Von.graphEval_isFunc_graphOf` | yes |
| `Von.exists_relComp_eq_idGraph_of_bijective` | yes |
| `Von.relComp_invertible_iff_bijective` | yes |
| `Von.card_eq_of_relComp_eq_idGraph` | yes |
| `Von.relComp_cancel_left`, `Von.relComp_inv_unique` | yes |
| `Von.IsIso`, `Von.isIso_iff_bijective` | yes |
| `Von.isIso_idGraph`, `Von.IsIso.symm`, `Von.isIso_relComp` | yes |
| `Von.graphEval`, `Von.graphEval_mem`, `Von.graphEval_unique` (FS) | yes |
| `Von.graphOf`, `Von.mem_graphOf`, `Von.isFunc_graphOf` (FS) | yes |
| `Von.graphOf_graphEval`, `Von.graphEval_graphOf`, `Von.funsEquivFun` (FS) | yes |
| `Von.card_elems_funs`, `Von.bitIndices_length_funs`, `Von.currying_card` (FS) | yes |
| `Von.Aut`, `Von.funsEquivPerm`, `Von.card_aut`, `Von.card_aut_le_funs` (FS) | yes |
| `Von.factorial_le_pow_self` (FS) | yes |

## Prior work

Relational composition and its associativity: elementary, in any set-theory text. `|Aut S| = |S|!` for a finite
set: standard. The category of hereditarily finite sets: folklore, and the category of sets is not a new object.
Mathlib's `ZFSet` lacks relational composition (checked at the pinned revision), so the formalization is new
whether or not the mathematics is.

No claim of novelty is made for any statement in this report.