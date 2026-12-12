# Hereditarily finite sets, membership graphs, and the finite Mostowski collapse

**Von preprint VON-P-001** — formalization report, revised iteration 5
**Status:** draft, complete for the results it states; not submitted
**Lean sources:** `Von/SetTheory/HF.lean`, `Von/GraphTheory/Digraph.lean`,
`Von/SetTheory/Membership.lean`, `Von/SetTheory/Ackermann.lean`
**Verification:**Lean `v4.36.0`, Mathlib `v4.36.0`; axiom audit in `Scripts/AxiomAudit.lean`

---

## Abstract

We formalize the class of hereditarily finite sets inside Mathlib's model of ZFC, and prove that
this class is exactly the image of the Mostowski collapse of finite extensional well founded
directed graphs. The formalization is organized around a single design decision: a set is
hereditarily finite when it *belongs to a finite set closed under taking elements*, so that the
witnessing finite set doubles as the vertex set of the membership graph. This makes every closure
property a statement about finsets, avoids well-founded recursion in the definitions, and lets the
collapse be defined once, for an arbitrary finite vertex type. We also prove that the ordinal rank
of a set is the length of the longest membership chain starting at it, which identifies a
set-theoretic invariant with a graph-theoretic one.

The second half of the report (Section 5, added in the revision) makes the class *arithmetic*: the
Ackermann encoding `A S = ∑_{x ∈ S} 2 ^ A x` is proved to be a bijection onto `ℕ`, and to be a monoid
homomorphism from hereditarily finite sets under disjoint union to `ℕ` under addition. The proof of
injectivity is where the mathematics is: the obvious induction on rank does not work, and Section 5
explains why, and what replaces it.

All results are classical. The contribution is their formalization against an existing ZFC
implementation, together with the identification of the exact hypotheses (extensionality, acyclicity,
finiteness) under which they hold, and — in two places — an explicit account of why the natural
formalization strategy fails.

## 1. Motivation

Set theory and graph theory both study objects built from a membership-like relation, but they
organize the study differently. A set theorist has rank, transitive closure and the cumulative
hierarchy; a graph theorist has paths, reachability, degrees and isomorphism. For *finite* objects
the two descriptions carry the same information, and the translation between them is the classical
Mostowski collapse. Making that translation available inside a proof assistant is useful for a
concrete reason: it turns every graph-theoretic theorem about finite directed graphs into a
theorem about finite sets, and conversely.

The design constraint that shapes this paper is that the ambient set theory already exists. We work
inside Mathlib's `ZFSet`, a quotient of Peter Aczel's `PSet` construction, and we do not introduce a
second universe of sets. Everything below is a statement about that universe, with the intended
consequence that a mathematician who does not care about membership graphs can still use the
results about heriditarily finite sets, and one who does not care about sets can read the collapse
as a statement about finite graphs.

## 2. Prior work

The collapse is due to Mostowski [3], with the sharper formulation for arbitrary well founded
extensional relations by Shepherdson [4]; see Jech [2, Theorem 6.15] for the standard treatment.
The arithmetic counterpart, Ackermann's encoding of hereditarily finite sets by natural numbers
[1], and its interpretation-theoretic analysis by Kaye and Wong [5], are the other half of the
picture and are treated in a companion note.

None of this is new mathematics. What is new here is a formalization: we are not aware of any
machine-checked proof of the Mostowski collapse, in any assistant, that targets a working ZFC
implementation. (Mathlib contains no declaration mentioning Mostowski; see
`Documentation/Investigation/VON-I-001-mathlib-survey.md` for the search.)

## 3. Definitions

Throughout, `ZFSet` is Mathlib's type of well founded sets, with membership `∈`, extensionality
`ZFSet.ext`, irreflexivity `ZFSet.mem_irrefl`, and the ordinal-valued rank `ZFSet.rank` satisfying
`rank y < rank x` whenever `y ∈ x`.

**Definition 3.1 (hereditarily finite).**A set `x` is *hereditarily finite*, written `HF x`, if
there is a finite set `V` of sets with `x ∈ V` and `∀ a ∈ V, ∀ b ∈ a, b ∈ V`.

Equivalently, the transitive closure of `x` is finite. The definition is not recursive, which is
the point: the witness `V` is a finset, so no recursion principle over a quotient type is needed.
We write `elems x h` for the finset `{y ∈ V | y ∈ x}`; it is independent of the choice of `V` up to
proof irrelevance (`elems_proof_irrel`).

**Definition 3.2 (membership graph).**For `x` with `HF x` and witness `V`, the *membership graph*
of `x` is the finite directed graph with vertex type `{v // v ∈ V}` and an edge `a → b` iff
`(a : ZFSet) ∈ (b : ZFSet)`. Its root is `x`. The graph is finite, acyclic (membership is
well founded), and extensional: distinct vertices have distinct predecessor sets, because sets with
the same elements are equal.

**Definition 3.3 (extensional, collapse).**A relation `E` on a type `α` is *extensional* if
`(∀ c, E c a ↔ E c b) → a = b`. Given `hwf : WellFounded E`, the *collapse* is defined by well
founded recursion,

`collapse a = { collapse c | c ∈ α, E c a }`,

where the right-hand side is the material set whose elements are the collapses of the
predecessors of `a` (in the formalization, `ZFSet.ofFinset` applied to the finset of those
values).

**Definition 3.4 (height).**The *height* of a vertex is defined by the same recursion,
`height a = sup { height c + 1 | E c a }`, with value `0` at a vertex with no predecessors.

## 4. Results

**Theorem 4.1 (closure).** `HF` is closed under `insert`, binary union, separation, and
`⋃₀`; `HF ∅`; and if all elements of a finset `s` are hereditarily finite then so is the material
set with elements `s`.

*Proof.* Each case is a finset computation. For insertion, if `Vx` and `Vy` witness `HF x` and
`HF y`, then `insert (insert x y) (Vx ∪ Vy)` witnesses `HF (insert x y)`: an element of the new
set is either `x` or an element of `y`, and both lie in `Vx ∪ Vy`, while the elements of a member
of `Vx ∪ Vy` lie in the same union by closure. Union, separation and `sUnion` are the same
argument with a different first component of the witness. The finset version is `HF.ofFinset`,
where the witness is `insert (ofFinset s) (s ∪ ⋃_{y ∈ s} V_y)`. `∎`

**Theorem 4.2 (von Neumann numerals).**There is a map `nat : ℕ → ZFSet` with `nat 0 = ∅` and
`nat (n+1) = nat n ∪ {nat n}`, and it satisfies `nat m ∈ nat n ↔ m < n`, is injective,
`rank (nat n) = n`, and every `nat n` is transitive and hereditarily finite.

*Proof.* `nat m ∈ nat n ↔ m < n` by induction on `n`. Injectivity follows from rank: if
`nat m = nat n` then `m = rank (nat m) = rank (nat n) = n`, using that `rank` of an insertion is
the maximum of the successor of the inserted rank and the old rank. Transitivity and hereditary
finiteness are immediate from the membership characterization. `∎`

**Theorem 4.3 (rank is the length of the longest membership chain).**Define `MemChain x 0` to
hold always, and `MemChain x (n+1)` to hold when `∃ y ∈ x, MemChain y n`. Then for every set `x`
and natural `n`,

`MemChain x n ↔ (n : Ordinal) ≤ rank x`.

*Proof.* Induction on `n`, generalizing `x`. For `n = 0` both sides hold. For the step, `MemChain x
(n+1)` unfolds to `∃ y ∈ x, MemChain y n`, which by the induction hypothesis is
`∃ y ∈ x, n ≤ rank y`; this is equivalent to `n < rank x` by `lt_rank_iff`, and hence to
`n + 1 ≤ rank x` since successor ordinals satisfy `succ α ≤ β ↔ α < β`. `∎`

Note the bound must be `≤` and not `<`: `MemChain x 0` holds at `x = ∅` while `0 < rank ∅ = 0`
fails. This was the one place where the statement had to be corrected during formalization, and it
is recorded because the naive form looks plausible and is false.

**Theorem 4.4 (membership in the collapse).**For `hwf : WellFounded E` and any `a`,
`y ∈ collapse a ↔ ∃ c, E c a ∧ collapse c = y`.

*Proof.* Unfold the definition once, using the fixpoint equation for well founded recursion, and
translate `y ∈ ofFinset s` to `y ∈ s`. `∎`

**Theorem 4.5 (injectivity of the collapse).**If `E` is extensional and well founded on a finite
type, then `collapse` is injective.

*Proof.* We prove, by strong induction on `height a + height b`, that `collapse a = collapse b`
implies `a = b`. Assume the equality and let `c` be arbitrary. By Theorem 4.4,
`collapse c ∈ collapse a` iff there is `c'` with `E c' a` and `collapse c' = collapse c`; by the
induction hypothesis applied to `c'` and `c` — legitimate because `height c' < height a` and
`height c < height a` — the two are equal, so the condition is `E c a`. The same computation on
the `b` side uses that `height c' < height b` and `height c < height b`. Hence
`∀ c, (E c a ↔ E c b)`, and extensionality gives `a = b`. `∎`

The sum `height a + height b` is essential. Induction on `height a` alone does not suffice: to
compare the children of `b` one needs the induction hypothesis at pairs whose first coordinate is a
child of `b`, which need not be below `a`.

**Theorem 4.6 (round trip).**Let `x` be hereditarily finite. Then the collapse of the membership
graph of `x`, evaluated at its root, is `x`.

*Proof.* One proves by well founded induction over the graph that every vertex collapses to itself:
for a vertex `v`, the collapse is the set of collapses of its predecessors, which by the induction
hypothesis is the set of the predecessors themselves, i.e. the set of elements of `v`; two sets
with the same elements are equal. The root is `x`. `∎`

**Definition 4.7 (accessibility).**A vertex is *reachable* from the root when it is obtained by a
path that descends the edge relation, i.e. by repeatedly replacing a vertex with a predecessor. The
graph is *accessible* when every vertex is reachable. This rules out unreachable junk, which changes
the vertex type without changing the collapse.

**Theorem 4.8 (rooted isomorphism).**Let `E₁, E₂` be extensional and well founded on finite vertex
types, with roots `r₁, r₂`, and assume both graphs are accessible. Then

`collapse r₁ = collapse r₂ ⟺ the graphs are isomorphic as rooted graphs`,

where a rooted isomorphism is a bijection of vertex types carrying `r₁` to `r₂` and preserving the
edge relation.

*Proof.* (⇐) Transport along the isomorphism by well founded induction: the elements of `collapse a`
are the collapses of the predecessors of `a`, which the isomorphism matches with those of the image
vertex.

(⇒) Two auxiliary facts about a single graph. First, if `a` is reachable from the root then
`collapse a` lies in the transitive closure of `collapse r` (induction along the descending path,
using closure of the transitive closure under elements); note that collapses are hereditarily
finite, so this transitive closure is a legitimate finite set. Second, *without any accessibility*,
every member of the transitive closure of `collapse r` is itself the collapse of a vertex (induction
along the membership path, using Theorem 4.4: a member of a collapse is the collapse of a
predecessor). Hence equality of the two root collapses makes the two sets of collapse values
coincide, so "match the vertex with the same collapse" defines a bijection of vertex types (it is
well defined by Theorem 4.5, and its two candidate inverses are equal by injectivity). Edge
preservation follows from `collapse a ∈ collapse b ↔ E a b`, which holds for extensional graphs by
Theorem 4.4 plus injectivity. ∎

**Corollary 4.9.**Rooted isomorphism classes of accessible extensional well founded finite rooted
graphs correspond bijectively to hereditarily finite sets, the correspondence being the collapse of
the root.

## 5. The arithmetic model: the Ackermann encoding

The class of hereditarily finite sets has a second description, discovered by Ackermann, which is
arithmetic rather than graph-theoretic.

**Definition 5.1 (Ackermann encoding).**For a hereditarily finite set `S`, the *code* `A S` is defined
by the well founded recursion

  `A S = ∑_{x ∈ S} 2 ^ A x`.

Thus `A ∅ = 0`, `A {∅} = 1`, `A {{∅}} = 2`, `A {∅, {∅}} = 3`, and `A` is injective by construction —
reading a number in binary recovers the set of codes of the elements.

The recursion is legitimate because `∈` is well founded. Formally, `enc` is defined by
`WellFounded.fix` on `ZFSet.mem_wf`, carrying the finiteness witness as an argument, since `HF` is a
predicate and there is no inductive carrier to recurse on.

**Theorem 5.2 (injectivity).**If `A x = A y` then `x = y`.

*Proof.* Write `codes x = {A z | z ∈ x}`. The key identity is that the code of `x` is the binary number
whose exponent set is `codes x`:

  `A x = ∑_{i ∈ codes x} 2 ^ i`,

which requires the codes of the elements of `x` to be pairwise distinct — supplied by the induction
hypothesis. Mathlib's `Nat.equivBitIndices : ℕ ≃ Finset ℕ` then gives `codes x = codes y` from
`A x = A y`, and extensionality finishes: a member of `x` has a code occurring in `codes y`, hence (by
the induction hypothesis again) equals a member of `y`.

The induction is on the *code*, not on the rank. This is essential and is discussed in Section 6. ∎

**Theorem 5.3 (surjectivity and the bijection).**Every natural number is a code, and
`A : {x // HF x} ≃ ℕ` is an equivalence.

*Proof.* The inverse is `D n = {D i | i ∈ bitIndices n}`, defined by strong recursion on `n` (each bit
index of `n` is smaller than `n`, since `2 ^ i ≤ n` and `i < 2 ^ i`). The identity `A (D n) = n` is a
finset computation: the exponent set of `A (D n)` is `{A (D i) | i ∈ bitIndices n} = {i | i ∈ bitIndices n}`
by the induction hypothesis, and `∑_{i ∈ bitIndices n} 2 ^ i = n` is Mathlib's
`Finset.sum_toFinset_bitIndices_two_pow`. ∎

**Theorem 5.4 (the encoding is additive).**

  (i) `A (S ∪ {x}) = A S + 2 ^ A x` for `x ∉ S`;
  (ii) `A (S ∪ T) = A S + A T` for disjoint `S`, `T`.

*Proof.* (i) The elements of `S ∪ {x}` are those of `S` together with `x`, and this enumeration is
duplicate-free, so `Finset.sum_insert` applies to the defining sum. (ii) The element finsets of disjoint
sets are disjoint, so `Finset.sum_union` applies. ∎

Statement (ii) is the form in which the encoding is *useful*: `A` is a monoid homomorphism from
hereditarily finite sets under disjoint union to `ℕ` under addition. It is the reason a computation with
sets can be performed with numbers and transported back.

**Corollary 5.5 (von Neumann numerals).**Let `V 0 = ∅` and `V (n+1) = V n ∪ {V n}`. Then
`A (V 0) = 0` and `A (V (n+1)) = A (V n) + 2 ^ A (V n)`.

The sequence begins `0, 1, 3, 11, 2059, 2059 + 2 ^ 2059, …`, and is strictly increasing, hence injective:
the two standard embeddings of `ℕ` into sets — von Neumann and Ackermann — agree on `ℕ` up to a
strictly increasing map. This is the correspondence the project set out to establish.

## 6. Significance

Three things are bought by the pair (Theorem 4.3, Theorem 4.6).

*Invariances align.* `rank`, defined by the ordinal recursion of set theory, is the longest path
length of a finite graph. Consequently any graph invariant that dominates path length gives an
upper bound for rank, and any set-theoretic computation of rank gives a path bound. The
*linear-algebraic* statement is now proved, and it is subtler than the obvious guess: the `0/1`
adjacency matrix of the membership graph is nilpotent with index `rank x + 1` **only when the vertex
set is the transitive closure of `x`**. On an arbitrary finite witness of finiteness the index is
larger — for `x = ∅` witnessed by `{∅, {∅}, {{∅}}}` it is `3`, not `rank ∅ + 1 = 1`. A witness is an
existential, not a canonical representation; see `VON-C-000005` (refuted) and `VON-C-000009` (proved),
and `VON-P-003` for the linear-algebraic account.

*Why the natural induction fails.* Theorem 5.2 admits a tempting but incorrect proof: "no collisions
among sets of rank `< n`", by induction on `n`. It cannot work. To compare `x` and `y` one must know
that the codes of the elements of `x` are distinct *and* that those of the elements of `y` are, and an
element of `x` has rank below `x` while an element of `y` has rank below `y`. No single bound below `n`
covers a cross pair `(a ∈ x, b ∈ y)` — the successor case cannot absorb both sides. Inducting on the
*code* does work, because membership strictly decreases the code (`A z < A x` for `z ∈ x`), so a code
bound constrains the elements of both sides at once. The same obstruction recurs whenever a
well founded recursion has to be shown injective in two arguments at once, and the remedy — find a
measure that decreases along the relation on *both* sides — is worth remembering independently of this
encoding.

*The representation is reversible.* Because the collapse is injective, a finite extensional acyclic
rooted graph determines its set, and conversely. So "graph-theoretic hypothesis about the
membership graph" and "set-theoretic hypothesis about the set" can be interchanged, which is the
precondition for transferring theorems in either direction.

*The definition of `HF` is usable.* Because it is a finset-witness predicate rather than a
recursive one, every closure property is a finite computation, and the membership graph is
available without any additional construction. This is what makes the formalization short enough
to be maintained.

## 7. Examples and counterexamples

**Example 6.1.**The von Neumann numeral `nat 3 = {∅, {∅}, {∅, {∅}}}` has membership graph a chain
of three edges, its rank is `3`, and the longest membership chain from it has length `3`.

**Example 6.2 (extensionality is necessary).**Let `α = {r, a, b}` with edges `a → r`, `b → r`,
and no other edges. The relation is well founded and acyclic but not extensional: `a` and `b` have
the same predecessor set `∅`, and the collapse sends both to `∅`. Injectivity fails. In the
language of non-well-founded set theory, `a` and `b` are bisimilar but not equal; extensionality is
exactly the hypothesis that rules out this collapse of distinctions.

**Example 6.3 (finiteness does not give well-foundedness).**On a two-element type, the universal
relation is transitive, irreflexive-failing, and not well founded. So there is no
`WellFounded.of_finite` for arbitrary relations, and the collapse must take well-foundedness as an
explicit hypothesis. This is not a defect of the formalization; it is a mathematical fact that
shaped the interface.

**Example 6.4 (rank is not `< n`).** `MemChain ∅ 0` holds; `0 < rank ∅` does not. See the remark
after Theorem 4.3.

**Example 7.1 (codes of small sets).** `A ∅ = 0`, `A {∅} = 1`, `A {{∅}} = 2`, `A {∅, {∅}} = 3`,
`A {{{∅}}} = 4`, `A {∅, {∅}, {{∅}}} = 7`. The last is `1 + 2 + 4`: sets of codes `0, 1, 2`. Under the
von Neumann numerals the codes are `0, 1, 3, 11, 2059` — much sparser, because each numeral contains the
previous one and so doubles its own exponent: `A (V (n+1)) = A (V n) + 2 ^ A (V n)`. The two sequences
are the two faces of the same bijection: `A` of a *flat* set is a binary number with many small digits,
`A` of a *transitive* set is a number with few enormous ones.

The von Neumann values are machine-checked (`Von.enc_nat_one` … `Von.enc_nat_four`). The flat values
are computed by hand from Definition 5.1 and are *not* individually formalized; only the bijection that
guarantees they are unique is.

## 8. Experimental methodology

No experiment is needed for the theorems of this paper, which are proved outright. Two computational
facts are nevertheless recorded because they constrain later work:

1. The Ackermann decoding is not usable for *large* sets: the code of `nat 4` is `2059` and the code
   of `nat 5` exceeds `2^2059`. Any experiment that enumerates hereditarily finite sets by code
   must therefore use codes, not numerals, as its objects of study. `Documentation/Experiments/
   VON-E-001-ackermann.md` records the tables.
2. Exhaustive verification on `{0,…,255}` confirms that the two independent implementations of the
   flat binary/set correspondence in Mathlib agree; this is used as a licence to trust
   `Nat.bitIndices` when building the recursive encoding.

## 9. Limitations

* Only finite vertex types are treated. The general Mostowski collapse needs a well founded
  extensional *class* relation and a smallness condition on the fibres; the finite case avoids both.
* The collapse produces a `ZFSet` only when the vertex type is small enough; the formalization fixes
  `ZFSet.{u}` and requires the vertex type to be a `Fintype`, which is stronger than necessary.
* `HF` is defined with a finite witness rather than as `x ∈ V_ω`. The equivalence **is** now proved
  (`ZFSet.hf_iff_rank_lt_omega`, `ZFSet.hf_iff_exists_mem_vonNeumann`, `VON-C-000011`), but not by a rank
  induction alone: it required a finiteness layer for `ZFSet` that Mathlib lacks
  (`Von/SetTheory/ZFFinite.lean`), including finiteness of the powerset. Two earlier revisions of this
  report got the estimate wrong in opposite directions — first calling the identification deferred, then
  calling it a rank induction away; both are superseded by the proof.
* The isomorphism statement (Theorem 4.8) is phrased as "the two root collapses are equal", not as
  an explicit bijection between rooted-isomorphism classes and `{x // HF x}`; the two are equivalent
  given Theorems 4.4 and 4.5, and the phrasing avoids quotienting by isomorphism.

## 10. Open questions

1. ~~Is the nilpotency index of the membership matrix exactly `rank x + 1`?~~**Refuted for an
   arbitrary witness and proved for the transitive closure**(`VON-C-000005` refuted, successor
   `VON-C-000009` proved); see `VON-P-003`. The interesting residue is not the index but the moral: an
   existential witness is not a canonical representation, and invariants computed on one are not
   invariants of the set.
2. Can the collapse be made computable, i.e. can hereditarily finite sets be represented by an
   inductive type rather than a finset witness? Mathlib's `Lists`/`Finsets` construction is the
   natural carrier, but it currently has almost no theory.
3. What is the correct statement of the collapse for types that are not finite but whose membership
   relation is well founded and whose predecessor sets are finite?

## Bibliography

[1] W. Ackermann. Die Widerspruchsfreiheit der allgemeinen Mengenlehre. *Mathematische Annalen*
114 (1937), 305–315.

[2] T. Jech. *Set Theory*, 3rd millennium edition. Springer, 2003.

[3] A. Mostowski. An undecidable arithmetical statement. *Fundamenta Mathematicae* 36 (1949),
143–164.

[4] J. C. Shepherdson. Inner models for set theory I. *Journal of Symbolic Logic* 16 (1951),
161–190.

[5] R. Kaye and T. L. Wong. On interpretations of arithmetic and set theory. *Notre Dame Journal of
Formal Logic* 48(4) (2007), 497–510.

## Appendix: theorem-to-declaration table

| Statement | Declaration | Module |
| --- | --- | --- |
| Definition 3.1 | `ZFSet.HF` | `Von/SetTheory/HF.lean` |
| `elems` independent of witness | `ZFSet.elems_proof_irrel` | same |
| Theorem 4.1 (insert) | `ZFSet.HF.insert` | same |
| Theorem 4.1 (union) | `ZFSet.HF.union` | same |
| Theorem 4.1 (separation) | `ZFSet.HF.sep` | same |
| Theorem 4.1 (sUnion) | `ZFSet.HF.sUnion` | same |
| Theorem 4.1 (finset) | `ZFSet.HF.ofFinset` | same |
| Theorem 4.2 (membership) | `ZFSet.nat_mem_nat_iff` | same |
| Theorem 4.2 (injectivity) | `ZFSet.nat_injective` | same |
| Theorem 4.2 (rank) | `ZFSet.rank_nat` | same |
| Theorem 4.2 (transitive) | `ZFSet.nat_isTransitive` | same |
| `HF` has natural rank | `ZFSet.HF.rank_lt_omega` | same |
| Theorem 4.3 | `ZFSet.memChain_iff` | same |
| Definition 3.3 | `Von.Extensional` | `Von/GraphTheory/Digraph.lean` |
| Definition 3.3 | `Von.collapse` | `Von/SetTheory/Membership.lean` |
| Definition 3.4 | `Von.height`, `Von.height_lt` | `Von/GraphTheory/Digraph.lean` |
| Theorem 4.4 | `Von.mem_collapse` | same |
| Theorem 4.5 | `Von.collapse_injective` | same |
| Theorem 4.6 | `Von.collapse_memGraph` | same |
| Definition 4.7 | `Von.Accessible` | `Von/SetTheory/Membership.lean` |
| Definition 5.1 | `Von.enc` | `Von/SetTheory/Ackermann.lean` |
| Definition 5.1 (recursion) | `Von.enc_eq` | same |
| Theorem 5.2 | `Von.enc_injective` | same |
| Theorem 5.2 (code decreases) | `Von.enc_lt_enc_of_mem` | same |
| Theorem 5.3 (inverse) | `Von.decAux`, `Von.enc_decAux` | same |
| Theorem 5.3 (bijection) | `Von.ackermannEquiv` | same |
| Theorem 5.4 (i) | `Von.enc_union_singleton` | same |
| Theorem 5.4 (ii) | `Von.enc_union` | same |
| Corollary 5.5 | `Von.enc_nat_succ`, `Von.enc_nat_strictMono` | same |
| Corollary 5.5 (values) | `Von.enc_nat_one` … `Von.enc_nat_four` | same |
| `HF` is finite | `ZFSet.HF.isFinite`, `ZFSet.IsFinite` | `Von/SetTheory/ZFFinite.lean` |
| powerset is finite | `ZFSet.IsFinite.powerset` | same |
| `V_ ↑n` is finite | `ZFSet.finite_vonNeumann_nat` | same |
| Definition 5.1' (`HF ↔ rank < ω`) | `ZFSet.hf_iff_rank_lt_omega`, `ZFSet.hf_iff_exists_mem_vonNeumann` | same |

| `collapse a ∈ tc (collapse r)` | `Von.hf_collapse`, `Von.collapse_mem_tc` | same |
| surjectivity onto `tc` | `Von.exists_collapse_eq` | same |
| `collapse a ∈ collapse b ↔ E a b` | `Von.collapse_mem_iff` | same |
| Theorem 4.8 (⇐) | `Von.collapse_eq_of_rootedIso` | same |
| Theorem 4.8 (⇔) | `Von.rootedIso_iff_collapse_eq` | same |
| Definition 3.2 | `Von.memGraph`, `Von.memGraph_wf` | same |

## Reproduction

```bash
lake build # public library, Lean v4.36.0 / Mathlib v4.36.0
lake env lean Scripts/AxiomAudit.lean # axioms: propext, Classical.choice, Quot.sound only
lake exe von-enumerate # experiment tables for VON-E-001
```

Every declaration in the table is free of `sorry` and of additional axioms; the audit script prints
the axiom sets and is the check, not this sentence.