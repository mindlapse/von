# VON-P-011 — Three faces of the finite von Neumann numerals

*Formalization report. Every statement below is a theorem of `Von` proved against an audited axiom base
(`propext`, `Classical.choice`, `Quot.sound`); the declaration is named in each case. No novelty is claimed for the mathematics
— §7 records the prior art explicitly. What the report documents is that three apparently unrelated conditions on a hereditarily
finite set are each necessary and sufficient for it to be a numeral, that the three form a strict hierarchy of hypothesis
strength, and that the last of them transfers to matrix language.*

## 1. The object

Fix a hereditarily finite set `x` and its membership graph: vertices `tc x` (`ZFSet.tc`), an edge `v → u` whenever `u ∈ v`. Write

    w(x) = |tc x| the width,
    E(x) = Σ_{v ∈ tc x} |v| the edge count (`ZFSet.edgeCount`),
    rank x the set rank (`ZFSet.rank`).

The **von Neumann numerals** are `vNum 0 = ∅`, `vNum (n+1) = {vNum 0, …, vNum n}` (`Von.vNum`), i.e. `vNum n = {0, …, n−1}` as
sets. Their closure is the interval of numerals (`Von.mem_tc_vNum`: `v ∈ tc (vNum n) ↔ ∃ i ≤ n, v = vNum i`), they are nested
(`Von.vNum_mono`), have rank their index (`Von.vNum_rank`), and are pairwise distinct (`Von.vNum_injective`).

Three conditions on `x` will be shown equivalent.

## 2. First face: the edge count is maximal

    two_mul_edgeCount_eq_iff : 2·E(x) = w(x)·(w(x)−1) ↔ ∃ n, x = vNum n
    (`Von.two_mul_edgeCount_eq_iff` — verified.)

The general bound is `E ≤ C(w,2)` (`Von.edgeCount_le_choose`, `Von.two_mul_edgeCount_le`): the membership graph is acyclic and
hence has at most `C(w,2)` edges. Equality means every pair of vertices is connected — the closure is a clique — and the only sets
whose closure is a clique are the numerals.

Two refinements sharpen this. The **rank-profile bound**(`Von.two_mul_edgeCount_le_sub_sameRank`) is
`2E ≤ w(w−1) − #sameRank`, sharper than the unconditional one whenever two vertices share a rank; equality means every vertex
contains every lower-rank vertex (`Von.two_mul_edgeCount_eq_iff_contains_lower`,
`Von.crossNonEdges_card_eq_zero_iff`), and *that* turns out to characterise the numerals as well
(`Von.two_mul_edgeCount_eq_iff_numeral`): the refinement redistributes the member budget by level without adding a single extremal
set. The **defect split**(`Von.card_incomparable_split`) partitions the incomparable pairs into same-rank pairs and cross-rank
non-edges, and both halves are even in number (`Von.even_card_sameRankPairs`, `Von.even_card_crossNonEdges`), the one-line
consequence of a general lemma about fixed-point-free involutions (`Finset.even_card_of_involution`).

## 3. Second face: the encoding reflects inclusion

The Ackermann code `enc` (`ZFSet.enc`) is a bijection from hereditarily finite sets to `ℕ`, additive over disjoint union and
multiplicative over Cartesian product (see `VON-P-002`). Its behaviour on inclusion is subtle: `⊆` is *not* the numeric order
(`VON-P-002` §4), but the numeric order does reflect inclusion on a family if and only if the family is totally ordered by
inclusion:

    enc_reflects_iff_chain : (∀ u v ∈ tc x, enc u ≤ enc v → u ⊆ v) ↔ (∀ u v ∈ tc x, u ⊆ v ∨ v ⊆ u)
    (`Von.enc_reflects_iff_chain` — verified.)

The remaining question is which `x` have a closure totally ordered by `⊆`. Exactly the numerals:

    exists_vNum_iff_subset_chain : (∃ n, x = vNum n) ↔ (tc x is a ⊆-chain)
    (`Von.exists_vNum_iff_subset_chain` — verified.)

and therefore

    enc_reflects_iff_vNum : enc reflects ⊆ on tc x ↔ ∃ n, x = vNum n
    (`Von.enc_reflects_iff_vNum` — verified.)

Equivalently, with Mathlib's own predicate in place of the numeral (`Von.enc_reflects_iff_isOrdinal`): the encoding reflects
inclusion on the closure exactly on the hereditarily finite **ordinals**
(`Von.exists_vNum_iff_isOrdinal`).

The direction with content is "chain ⟹ numeral", and it runs through rank: on a chain closure every vertex is
`(rank v).toZFSet` (`Von.eq_rank_toZFSet_of_chain`, `Von.isOrdinal_of_chain`), hence an ordinal, hence comparable as *members*
(`Von.comparable_of_chain_ordinals`), which is the numeral condition (`Von.exists_vNum_of_chain`). The step that is easy to get
wrong is "no holes": if `v` is a vertex and `b < rank v`, one wants `b.toZFSet ∈ v`, and the tempting argument — that
`b.toZFSet ⊆ v` without membership is absurd — does not close. What closes it is that `rank` is a supremum:
`ZFSet.lt_rank_iff` supplies a member whose rank bounds `b`.

## 4. Third face: transitivity, elementwise

The chain condition is **pairwise**: it compares two vertices at a time. A condition with no comparison in it at all suffices:

    transitive_vertices_iff_vNum : (∀ v ∈ tc x, v.IsTransitive) ↔ ∃ n, x = vNum n
    (`Von.transitive_vertices_iff_vNum` — verified.)

Here `IsTransitive v` means `∀ y ∈ v, y ⊆ v` — every vertex is a transitive *set*. No two vertices are ever compared.

*Proof.* Induction on rank. A member `y` of `v` has smaller rank, so by induction it is a numeral; that makes the index set
`M = {k : vNum k ∈ v}` well defined (`Von.vNum_injective` guarantees it is a genuine image). Transitivity of `v` gives
`vNum k ⊆ v` for each `vNum k ∈ v`, so `M` is **downward closed**, and a downward-closed finite subset of `ℕ` is an initial
segment, `M = range (card M)`; extensionality finishes. ∎

One consequence is uniqueness: two sets of equal rank with transitive closures are equal
(`Von.eq_of_transitive_vertices`), and `vNum r` attains rank `r`, so **there is exactly one such set of each rank** — the
numerals, one per level.

## 5. The three conditions form a hierarchy

| condition | shape | declaration |
|---|---|---|
| `2E = w(w−1)` | quantitative | `Von.two_mul_edgeCount_eq_iff` |
| `tc x` is a `⊆`-chain | pairwise | `Von.exists_vNum_iff_subset_chain` |
| every vertex is transitive | elementwise | `Von.transitive_vertices_iff_vNum` |

Each is necessary and sufficient, so they are equivalent; they are listed in order of decreasing syntactic strength. The last is
the only one that can be checked vertex by vertex with no pairwise comparison, and the only one containing no order-theoretic
vocabulary, so it is the version to transport to another implementation of hereditarily finite sets.

## 6. Transfer to the matrix side

Writing `A` for the `0/1` membership matrix on the closure (`Von.memMatrixTC`), the edge count is the total weight,

    entrySum_memMatrixTC : Σᵢⱼ Aᵢⱼ = E(x) (`Von.entrySum_memMatrixTC` — verified.)

so §2's results are statements about entry sums (`Von.two_mul_entrySum_le`, `Von.two_mul_entrySum_eq_iff`). And the elementwise
condition of §4 is exactly *relation-transitivity of the matrix*:

    memMatrix_transitive_iff_numeral : (∀ a b c, A a b ≠ 0 → A b c ≠ 0 → A a c ≠ 0) ↔ ∃ n, x = vNum n
    (`Von.memMatrix_transitive_iff_numeral` — verified.)

This composes two bridges built for unrelated purposes (the set ↔ matrix identification and the elementwise characterisation), and
it is the clearest example in the project of a theorem whose *statement* only became expressible after another theorem was proved:
a pairwise chain condition has no natural translation into relation-transitivity of entries.

Two general-purpose lemmas came out of the transfer and are part of the library: `Von.sum_tcVerts` (sums over the vertex subtype
are sums over the closure) and `Von.mem_vertexMembers`.

## 7. Prior art

None of the mathematics is new.

* The identification of hereditarily finite ordinals with the numerals is standard.
* Mathlib has `ZFSet.IsOrdinal.toZFSet_rank_eq` (an ordinal is the `toZFSet` of its own rank), `ZFSet.isOrdinal_iff_range`, and
  the order isomorphism `Ordinal.toZFSetIso`; three of §3's four lemmas are corollaries of these.
* The set ↔ graph programme and the "full sets" enumeration are published: Omodeo, Policriti & Tomescu, *On Sets and Graphs*
  (Springer 2017); the counting sequence is OEIS A001192 (see `VON-P-007` §7.1).

What is specific to this project is the *combination*: the encoding `enc` is Von's own object, so "the encoding reflects inclusion
exactly on the numerals" is not a Mathlib statement, and the hypothesis hierarchy of §5 appears to be a genuinely useful way to
organise the three characterisations.

## 8. Open

* For a fixed rank profile, is every admissible value of the cross-non-edge count realised? Section 2 settles the parity
  question; the interval question is and remains unanswered.
* Does the elementwise condition of §4 transfer to other implementations of hereditarily finite sets without assuming `ZFSet`?
  It is stated with no order-theoretic vocabulary, so it should, but this has not been checked.
* The `ℕ`-valued nature of the entry sum matters: the matrix is nilpotent with charpoly `Xⁿ`, so nothing about `E` is visible in
  its spectrum. A weighted variant of the bridge might be.