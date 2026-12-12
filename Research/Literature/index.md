# Literature notes

## VON-L-001 — Ackermann's encoding of hereditarily finite sets

W. Ackermann, "Die Widerspruchsfreiheit der allgemeinen Mengenlehre", *Mathematische Annalen* 114
(1937), 305–315. Introduces the encoding `f(a) = ∑_{b ∈ a} 2 ^ f(b)` of hereditarily finite sets
by natural numbers, and observes that `ℕ` with the membership relation

`n ∈ m  ⟺  the n-th binary digit of m is 1`

satisfies set theory with the axiom of infinity negated.

R. Kaye and T. L. Wong, "On interpretations of arithmetic and set theory", *Notre Dame Journal of
Formal Logic* 48(4) (2007), 497–510. Formalizes the interpretation both ways and proves that `PA`
and `ZF^{fin}` are bi-interpretable; emphasizes that the correct set theory needs transitive
containment (equivalently `∈`-induction). This is the reference for *why* the encoding is a
bijection and for which axioms survive.

D. Cantone and A. Policriti, "Encoding sets as real numbers", arXiv:1806.09329 (2018). Studies
`R_A(x) = ∑_{y ∈ x} 2 ^ (-R_A(y))`, extending the encoding to hereditarily finite hypersets. The
relevant lesson: injectivity survives but the codomain becomes the reals, and the base-2
exponential becomes analytic rather than arithmetic.

A. Policriti and A. D'Antoni, "Encodings of sets and hypersets" (CEUR-WS Vol-1068). Surveys the
encoding, its ordering of `HF` (`h ≺ h'  ⟺  NA(h) < NA(h')`), and the "basis issue" for
generalizations to other bases.

### Consequences for Von

* The flat correspondence (finite subsets of `ℕ` ↔ `ℕ`) is a classical theorem *and* is already in
  Mathlib (`Nat.bitIndices`, `Finset.equivBitIndices`). Re-formalizing it would be duplication.
* What the literature does not do — and what Von can contribute as *formalized* mathematics — is
  the recursive version as a theorem about Mathlib's `ZFSet`, connecting `V_ω` to `ℕ` inside the
  same universe, plus the interaction with `rank`.
* The "Ackermann ordering" gives `HF` a well-order; the rank of a code under that order is the
  subject of `VON-C-000006`.

## VON-L-002 — the Mostowski collapse

A. Mostowski, "An undecidable arithmetical statement", *Fundamenta Mathematicae* 36 (1949),
143–164. J. C. Shepherdson, "Inner models for set theory I", *J. Symbolic Logic* 16 (1951),
161–190. The collapse theorem: a well founded extensional relation is isomorphic, via
`x ↦ {f(y) | y R x}`, to a transitive set; the map is unique.

Standard references: T. Jech, *Set Theory*, 3rd millennium ed., Theorem 6.15; K. Kunen, *Set
Theory*, Ch. I §9.

P. Aczel, *Non-Well-Founded Sets*, CSLI Lecture Notes 14 (1988). Replaces well-foundedness by
anti-foundation: every *bisimulation-extensional* graph has a unique decoration in the universe of
hypersets. Von's `collapse_injective` is the statement that in the well founded extensional case
decoration is injective, which is the degenerate (and much easier) half of Aczel's theory.

### Consequences for Von

* The theorem is classical; the contribution here is formalization against Mathlib's `ZFSet` plus
  the *finite* formulation in terms of finsets, which is what makes it usable for enumeration.
* There is no Mostowski collapse anywhere in Mathlib (checked by search), so this is "established
  mathematics newly formalized", not new mathematics.

## VON-L-003 — cycle covers and determinant (for the matrix horizon)

The Leibniz expansion `det A = ∑_{σ} sgn(σ) ∏_i A_{i,σ(i)}` groups permutations by cycle type,
turning `det` into a signed sum over cycle covers of the bipartite support graph; `per A` is the
unsigned version. Standard references: R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix
Theory*; R. P. Stanley, *Enumerative Combinatorics* Vol. 1, Ch. 2. This is the intended content of
a later paper on "matrices as weighted bipartite graphs"; not started.

## Sets and graphs (added 2026-12-10, closing )

E. G. Omodeo, A. Policriti, A. I. Tomescu, *On Sets and Graphs: Perspectives on Logic and Combinatorics*, Springer,
2017. **The monograph for the membership-graph bridge** (`Documentation/Bridges.md` §2): membership graphs, the undirected
structure underlying a set, claw-free graphs mirrored into transitive hereditarily finite sets. Von's set↔graph theorems
should be read against it.

E. Omodeo, C. Piazza, A. Policriti, A. I. Tomescu, *Hyper-extensionality and one-node elimination on membership graphs*,
CEUR-WS Vol-1195.

D. Cantone, E. G. Omodeo, A. Policriti, *Continued Hereditarily Finite Set-Approximations*, CEUR-WS Vol-3428. Uses the
notation `{∅}^n` (`{∅}^0 = ∅`, `{∅}^{n+1} = {{∅}^n}`) — i.e. the Zermelo numerals, which are Von's `tower`.

L. Kirby, *Ordinal operations on graph representations of sets*, Math. Log. Quart. (2012); *Digraph parameters and finite
set arithmetic*, Math. Log. Quart. (2015).

**Zermelo numerals**: `0 = ∅`, `n + 1 = {n}`, as opposed to the von Neumann numerals `n + 1 = n ∪ {n}`; named in e.g.
*Intuitionistic Sets and Ordinals*. See `VON-L-003` for the attribution of `VON-C-000098`.
## VON-L-004 — Novelty audit of the edge-count programme

`Research/Literature/VON-L-004-novelty-audit-edge-count.md` records the literature check that // had
registered but never executed. Verdict: `E(x)` is the **arc count of the extensional acyclic digraph**, counted as a parameter
in Tomescu's thesis (§2.1.2, 2011); membership digraphs are a five-paper series (*Set graphs* I–V); the undirected extremal
structure is characterised in Omodeo–Policriti–Tomescu ch. 4. **No novelty is claimed for any `E`-result**; the contribution
is formalisation with an audited axiom base. Paywalled bodies were not accessible, so whether the extremal characterisation
itself is stated there remains unknown — recorded as unknown rather than assumed absent.

