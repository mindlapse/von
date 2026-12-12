# Frontier archive — iterations 1–83

This is the **verbatim** accumulation of the programme's frontier notes through iteration 83, preserved because it
contains the recorded corrections, refutations and dead ends that make the current frontier intelligible. It is not a
working document: the working document is `RESEARCH_FRONTIER.md`.

Read this file when you need to know *why* a question is framed the way it is, or what was already tried and refuted.

---

# RESEARCH FRONTIER

*Updated at the end of iteration 2 (see `Research/Results/VON-R-001.md` and `VON-R-002.md` for the reviews).*

This file is the entry point for a new research session. Read it before doing anything else; it
records what is settled, what is open, and why the open items matter.

## The programme in one paragraph

Represent a mathematical object in several faithful ways, prove the correspondences, and use them
to move theorems across disciplines. The object of study is not any single representation but the
*translation*, and the criterion for value is whether a theorem becomes cheaper or more visible
on the other side.

## Settled (verified, in `Von/`)

1. **Hereditarily finite sets have a workable, non-recursive definition.**
   `ZFSet.HF x := ∃ V : Finset ZFSet, x ∈ V ∧ ∀ a ∈ V, ∀ b ∈ a, b ∈ V`. All closure properties
   (`insert`, `union`, `sep`, `sUnion`, `ofFinset`, `pair`, `singleton`) are finset bookkeeping.
   Choosing the finite transitive set as the definition means the *membership graph of `x`* is
   available for free as `Von.memGraph x h`, with vertex type `Von.memVerts x h`.

2. **The von Neumann numerals live inside `ZFSet` with the right theory.**
   `ZFSet.nat : ℕ → ZFSet`, `nat m ∈ nat n ↔ m < n`, `nat` injective, `rank (nat n) = n`,
   each numeral transitive. Hereditarily finite sets have natural-number rank
   (`ZFSet.HF.rank_lt_omega`).

3. **Rank is the length of the longest membership chain.**
   `ZFSet.memChain_iff : MemChain x n ↔ (n : Ordinal) ≤ rank x`. This is the first half of the
   set/graph invariant bridge: `rank` (a set-theoretic invariant, defined by the ordinal
   recursion) equals a purely graph-theoretic invariant, the longest path length from the root of
   the membership graph.

4. **Finite Mostowski collapse.**
   For a finite vertex type `α`, an edge relation `E`, and `hwf : WellFounded E`:
   `Von.collapse hwf a = {collapse c | c → a}` (`mem_collapse`); for `Extensional E` the collapse
   is injective (`collapse_injective`); and for a hereditarily finite `x`, the collapse of its
   membership graph is `x` itself (`collapse_memGraph`). Consequently the map
   "hereditarily finite set ↦ its membership graph" is injective up to equality of collapses —
   the finite core of the Mostowski–Shepherdson theorem, formalized against Mathlib's `ZFSet`.

5. **The flat Ackermann correspondence is already in Mathlib**(`Nat.bitIndices`,
   `Finset.equivBitIndices`, `Mathlib/Combinatorics/Colex.lean`). Von therefore does *not*
   re-formalize "subsets of `ℕ` ↔ `ℕ`"; the recursive hereditarily-finite version is the part
   that is missing, and the experiment `Research/Experiments/Ackermann.lean` cross-validates the
   two independent implementations of the flat bijection on `{0,…,255}`.

6. **Matrix powers count directed walks, and strict orders have nilpotent adjacency matrices.**
   `Von.pow_adjMatrix_eq_walkCount : (adjMatrix E R ^ n) i j = (walkCount E n i j : R)`, with
   `walkCount` defined by splitting off the last step; `Von.walkCount_eq_zero_of_height_lt` (a walk
   cannot end above its own height); `Von.pow_adjMatrix_eq_zero` (nilpotent with exponent
   `max height + 1`, over any semiring); and `Von.pow_adjMatrix_eq_zero_of_isStrictOrder`, which
   needs no well-foundedness hypothesis because a strict order on a finite type is well founded
   (`Von.wellFounded_of_isStrictOrder`, via Mathlib's `Set.Finite.wellFoundedOn`).

   This is the linear-algebraic shadow of acyclicity, and it is the first result in the project that
   a linear algebraist can state without mentioning sets.

   Composed with the set-theory bridge, it gives `Von.memMatrix_pow_eq_zero`: **the `0/1` membership
   matrix of a hereditarily finite set is nilpotent**, with exponent the maximum vertex height plus
   one (`Von/LinearAlgebra/MembershipMatrix.lean`). The diagonal vanishes
   (`Von.memMatrix_apply_self`). Note that membership is acyclic but *not* transitive
   (`∅ ∈ {∅} ∈ {{∅}}` but `∅ ∉ {{∅}}`), so the strict-order theorem does not apply to it; the
   well-founded version does.

7. **The transitive closure is canonical.** `ZFSet.Reach x y` (an inductive predicate for
   descending membership chains) and `ZFSet.tc x h` (the finset of reachable sets) give the least
   witness of `HF x`: `mem_tc`, `tc_closed`, `rank_le_of_mem_tc`, and — the point —
   `tc_congr`, which says the finset does not depend on *which* witness of the existential `HF x`
   was chosen. Defined without well-founded recursion (the predicate is inductive, `tc` filters a
   known finite witness by it), so the proof-irrelevance problem is `ext` plus `mem_tc`.

   This is the canonical vertex set the membership graph should have been built on all along; the
   old witness-indexed `Von.memVerts` remains for the collapse theorem, which does not care.

8. **Set rank is the nilpotency index of the membership matrix.**On the canonical vertex set
   `tc x`, and over any semiring of characteristic zero,
   `rank x ≤ k → MemChain x k → A ^ (k+1) = 0 ∧ ∀ m ≤ k, A ^ m ≠ 0`
   (`Von.memMatrixTC_nilpotency_index`). Since `MemChain x k ↔ ↑k ≤ rank x`, the hypotheses together
   force `rank x = k`, so the nilpotency index is exactly `rank x + 1`.

   This closes the triangle `set rank ↕ longest membership chain ↕ adjacency-matrix nilpotency
   index`: three disciplines, one number. The lower bound is `exists_one_le_pow` (a chain forces an
   entry of `A ^ k` to be at least one, by bounding the matrix product's sum below by the chain's
   own monomial term) plus `Nat.cast` transport; no walk type is needed.

   The route also explains *why* the naive statement failed: the index is a supremum over vertices,
   so it is only canonical when the vertex set is.

9. **Rooted isomorphism.**For extensional well founded graphs whose vertices are all reachable
   from the root, equal collapses at the root hold **iff** the graphs are rooted-isomorphic
   (`Von.rootedIso_iff_collapse_eq`). The auxiliary results are reusable in their own right:
   `hf_collapse` (collapses are hereditarily finite), `collapse_mem_tc` (accessibility bounds the
   collapse inside the root's transitive closure), `exists_collapse_eq` (*unconditional*
   surjectivity onto that closure) and `collapse_mem_iff` (`collapse a ∈ collapse b ↔ E a b` for
   extensional graphs).

   Accessibility is not decoration: without it a graph may carry unreachable junk, which changes the
   vertex type without changing the collapse, so no isomorphism exists.

10. **Relations are bipartite graphs, and the transfer works.** `Von/Relations/Bipartite.lean`
    turns a relation between finite types into a bipartite graph (`edgeFinset`, `leftDeg`,
    `rightDeg`), proves double counting once (`sum_leftDeg_eq_sum_rightDeg`), reads the elementary
    properties off degrees (`functional_iff_leftDeg`, `injective_iff_rightDeg_le_one`,
    `surjective_iff_rightDeg_pos`), and then *uses* the identity: `card_eq_of_bijective` gets
    `#α = #β` for a bijective relation by transport, not by a second bijection argument. This is
    the first result in the project where a counting identity is proved once and a cardinality
    theorem follows from it.

11. **`HF` is closed under powerset.** `ZFSet.HF.powerset`, with the cardinality
    `card_elems_powerset : #(elems x.powerset) = 2 ^ #(elems x)`. Together with pairing, union and
    separation this is the full generator set of the hereditarily finite universe, so `{x // HF x}`
    is now closed under everything that builds `V_ω`. The key lemma is `eq_ofFinset_filter`: a
    subset of `x` *is* the material set of the elements of `x` that it contains, which is what makes
    the subset enumeration `subsets x h` exhaustive (`mem_subsets`).

12. **Chains in a strict order are injective.** `Von.edge_of_lt` (transitivity along a chain),
    `Von.injOn_of_chain` (the vertices of a chain are pairwise distinct) and
    `Von.chain_length_le_card` (`n + 1 ≤ Fintype.card α` for a chain of length `n`). With the
    attainment lemma `Von.exists_chain_height` this yields `Von.height_lt_card` and finally
    `Von.pow_adjMatrix_eq_zero_of_card : (adjMatrix E R) ^ Fintype.card α = 0` for a strict order,
    **provided `1 ≤ Fintype.card α`** — on the empty type `A ^ 0 = 1`, so that hypothesis is
    load-bearing and the conjecture record states it.

13. **The Ackermann encoding is injective**(`Von.enc_injective`), with `Von.enc_lt_enc_of_mem`
    (`y ∈ x → enc y < enc x`) as the lever. The negative result inside this is worth more than the
    positive one: *rank-based induction cannot prove this*, because comparing two sets requires the
    distinctness of element codes on both sides, and no single rank bound below `n` covers a cross
    pair `(y ∈ x, z ∈ y')`. Inducting on the code works, because membership decreases the code and
    therefore bounds the elements of both sides at once. This is a general lesson for
    well-founded-recursion injectivity proofs, not a peculiarity of this encoding.

14. **The Ackermann bijection**(`VON-C-000002`, proved). `Von.ackermannEquiv : ℕ ≃ {x // HF x}`,
    with `enc x = ∑_{y ∈ x} 2 ^ enc y` and `dec n = {dec i | i ∈ n.bitIndices}`. Three decisions carried
    it, and each generalizes: (i) use Mathlib's `Nat.equivBitIndices` instead of reproving binary
    uniqueness; (ii) induct on the *code*, not on the rank, because comparing two sets needs distinctness
    of element codes on both sides and no rank bound below `n` covers a cross pair — membership strictly
    decreases the code (`enc_lt_enc_of_mem`), which does; (iii) factor the membership proof out of the
    summand into a companion `encOf hx y = if y ∈ x then enc y else 0`, which unblocks `Finset.sum_attach`
    and `Finset.sum_image`. The bijection is noncomputable (`classical` choice over the finiteness
    witness), so it does not compute; the computable implementation is the separate experiment.

15. **`A(V(n+1)) = A(V(n)) + 2 ^ A(V(n))`**(`VON-C-000010`). The two embeddings of `ℕ` into sets now
    interact as Horizon II asks: `F = A ∘ V` gives `0, 1, 3, 11, 2059, …`, is strictly increasing
    (`enc_nat_strictMono`) and injective. The mechanism is that `V n ∉ V n`, so `V (n+1) = V n ∪ {V n}`
    adds exactly one element, which contributes the single bit `2 ^ A (V n)`. The verified values agree
    with the computable experiment `vn_values` on `n ≤ 4` — two independent implementations, one
    noncomputable and verified, one computable and unverified, agreeing where both can be evaluated.
    The general laws behind it are also proved: `Von.enc_union_singleton`
    (`A (S ∪ {x}) = A S + 2 ^ A x`) and `Von.enc_union` (`A (S ∪ T) = A S + A T` for disjoint `S`, `T`).
    The second says `A` is a monoid homomorphism `(HF, ⊔) → (ℕ, +)`, which is the property that makes the
    encoding compositional and therefore reusable — the arithmetic side of the bridge is now a functor,
    not a bijection of carriers.

16. **The hereditarily finite sets are exactly `V_ω`**(`VON-C-000011`, proved). `HF x ↔ rank x < ω ↔ ∃ n, x ∈ V_ n`.
    The route needed something Mathlib does not have: **no finiteness API for `ZFSet` exists**(`ZFSet.card`
    is a cardinal with no bridge to `Set.Finite`). `Von/SetTheory/ZFFinite.lean` now supplies the minimum —
    `ZFSet.IsFinite`, closure under `insert`/`ofFinset`, and crucially *finiteness of the powerset*, which
    follows from `IsFinite.eq_ofFinset_filter`: a subset of `x` is `ofFinset` of the elements of `x` it
    contains, so subsets of a finite set are coded by a `Finset.powerset`. The moral, recorded because it
    cost a wrong estimate: "it is just a rank induction" was false, and the actual obstruction was a missing
    library layer rather than missing mathematics.

17. **Set operations are bit operations**(`VON-C-000012`). `A (S ∩ T) = A S &&& A T` and
    `A (S \ T) = A S - A (S ∩ T)`, alongside additivity over disjoint union. The arithmetic image of the
    Boolean algebra of finite sets is `(ℕ, +, &&&, -)`, and intersection of sets is a word operation on
    codes. The proof needed `enc_eq_sum_codes` (the code's binary digits are the codes of the elements),
    which was *not* available before injectivity: without it the exponents might not be distinct. Note
    where transparency fails — union is additive only for disjoint sets, and the Boolean identity
    `S ∪ T = S ⊎ (T \ S)` is exactly what repairs it, which is why `enc_diff` comes before any union law.

18. **The Boolean algebra is complete**(`VON-C-000012`). Under `A`: disjoint union `+`, intersection `&&&`,
    difference `-`, symmetric difference `^^^`. So the map is a homomorphism from the Boolean algebra of
    finite sets to `(ℕ, +, &&&, -)`, and every binary set operation is a word operation on codes.

    The symmetric-difference proof failed once and the reason is worth keeping: `cases` on a `testBit` term
    **substitutes the term everywhere**, destroying the hypothesis shape that `testBit_enc` needs, so the
    obvious bitwise case split is unprovable as written. Splitting on the *existential propositions* instead,
    with `testBit_enc_eq_true` / `testBit_enc_eq_false` as rewriting bridges, works — and the mathematics of
    the "both" case is exactly injectivity forcing two witnesses to be the same element. The arithmetic
    route (`A(S △ T) = A S + A T - 2 * A(S ∩ T)`) was abandoned as *longer*, because Mathlib has no
    `a + b = (a ^^^ b) + 2 * (a &&& b)`.

19. **The class of hereditarily finite sets is computably presentable**(`VON-C-000013`). Mathlib's
    `Lists` carries a computable ZFA universe with decidable extensional equality but no map into
    `ZFSet`; `Von/SetTheory/ListsBridge.lean` now supplies a *structural* interpretation
    (`cons' a l ↦ insert (A a) (A l)`), proves it lands in `HF`, and proves it is surjective onto `HF`
    from `Lists PEmpty`. Every declaration is a plain `def` — **no `noncomputable`** — which corrects an
    assumption recorded earlier in this frontier: noncomputability is a property of the `elems`-based
    implementation of the Ackermann encoding, not of the bridge.

    **Settled.** `toZFSet` now respects `Lists.Equiv`: `Von.bridge` proves both halves
    (`Subset → A l₁ ⊆ A l₂`, `Equiv → A l₁ = A l₂`) by strong induction on `max (rankNat l₁) (rankNat l₂)`,
    and `Finsets.toZFSet` is the resulting map into `ZFSet` — the thing Mathlib's `Lists.lean` does not
    have. On the **pure** fragment it is an equivalence: `Von.finsetsEquivHF`,
    `Finsets PEmpty ≃ {x : ZFSet // HF x}` — injectivity (`Von.inj_aux`, via `Von.finsets_injective_pe`)
    together with surjectivity. That is the precise content of "computable presentation of `HF`": the
    codes modulo extensional equality *are* the HF sets, not merely a cover of them.

    `PEmpty` is load-bearing, and this was checked rather than assumed. `Lists.Equiv` is `refl` plus
    `antisymm (Subset l₁ l₂) (Subset l₂ l₁)` — mutual elementwise containment — so `Finsets` really is a
    finite-*set* type in which duplicates collapse (`[x, x] = [x]`; an earlier note here claiming
    otherwise was wrong and is corrected). With atoms the equivalence is **false**: `atom a` is `Equiv`
    only to itself, so if `f a` coincides with a set buildable without atoms, an atom and a prelist
    collide. The proof technique is worth keeping: `Von.subset_ofList` *constructs* a `Subset`
    derivation by recursion on the element list instead of destructing one, which is why the mutual
    recursor is never needed.
    `induction` is refused on `Lists.Equiv`/`Lists'.Subset` (mutual inductives) and after `cases` their
    constructor arguments are inaccessible; `Von.subset_mem` is the elementwise characterisation that
    avoids ever naming them. Full write-up: `VON-C-000013`.

## Open questions, ranked

**F1 — ~~Linear-algebraic character of set rank~~(DONE, settled item 8).**The remaining work in
this direction is generalization, not the identity itself:
`VON-C-000005`. The graph half is **proved**: `A ^ (height + 1) = 0` for a strict order on a finite
type, over any semiring, with no well-foundedness hypothesis (settled item 6). What remains is the
transfer to `ZFSet`:

* **the vertex set is wrong**(found in iteration 2, and the reason `VON-C-000005` is now marked
  REFUTED): `Von.memVerts x h` is `{v // v ∈ Classical.choose h}`, an *arbitrary* witness of `HF x`.
  A closed finite set containing `x` may contain junk of large rank, and the exponent
  `sup height` is a maximum over all vertices, so junk inflates it. Counterexample: `x = ∅` with
  witness `{∅, {∅}, {{∅}}}` has nilpotency index `3`, not `rank ∅ + 1 = 1`.
  The fix is a canonical `tc x` (transitive closure), and the corrected statement is `VON-C-000009`.
* **upper bound**(`A ^ (rank x + 1) = 0`): with `tc x` in place, every vertex satisfies
  `rank v ≤ rank x`, and `height v ≤ rank v` because a chain ending at `v` is a membership chain of
  `v` (`ZFSet.memChain_iff`). So `sup height ≤ rank x` and the nilpotency theorem applies.
* **upper bound: done.**With `tc` in place, `Von.memChain_height` shows the vertex height is
  attained by a membership chain, `height_le_rank` converts that into `(height v : Ordinal) ≤ rank v`
  via `ZFSet.memChain_iff`, `sup_height_le` bounds the maximum by any `k` with `rank x ≤ k`, and
  `Von.memMatrixTC_pow_eq_zero` concludes `A ^ (k + 1) = 0`. So the nilpotency index is at most
  `rank x + 1`.
* **lower bound**(index is *exactly* `rank x + 1`): needs a chain of length `rank x` to produce a
  nonzero entry. The cheap route, now recorded in the task, avoids the walk type entirely: over
  `ℕ`, show `(A ^ j) a_j a_0 ≥ 1` along the chain by bounding the matrix product's sum below by its
  nonzero term, then `Nat.cast_ne_zero`.

This is the single most important lesson of the iteration: an existential witness is not a canonical
representation, and a theorem whose value depends on choosing a *minimal* witness must say so.

**F2 — The recursive Ackermann bijection and its closed form.**
`VON-C-000002`, `VON-C-000006`. Define `dec : ℕ → HF` by `dec n = {dec i | i ∈ n.bitIndices}`
(well founded because `2 ^ i ≤ n` forces `i < n`), and `A : HF → ℕ` by `A S = ∑ 2 ^ A x`. Then
`A ∘ dec = id` and `dec ∘ A = id`. **Settled in the sharp tower form**(`Von/SetTheory/RankTower.lean`). Write
`T 0 = 0`, `T (r+1) = 2 ^ T r`. Then `Von.EncTower_le_enc : rank x = r → T r ≤ A x` and
`Von.EncTower_rank_tight : ∀ r, ∃ x, rank x = r ∧ T r = A x` — so `rank x` is exactly the largest `r`
with `T r ≤ A x`, and that maximum is **attained**, by the chain `∅, {∅}, {{∅}}, …`. That is the honest
form of "the rank is the iterated logarithm of the code": the conjectured *recurrence*
`ackRank n = 1 + ackRank ⌊log₂ n⌋` is about `dec` rather than about `rank`, and is **not** formalized;
the tower form is the invariant statement, true for every hereditarily finite set.

Proved by induction on the code (membership strictly decreases `enc`), not on the rank: the element
witnessing `rank x ≥ 1` has rank `≥ rank x - 1` but possibly larger, so a rank-induction cannot reach it.
Sharpness needed `A {x} = 2 ^ A x`, where the naive rewrite `∅ ∪ {x} = {x}` fails — `enc`'s finiteness
witness depends on the set, so the rewrite motive is not type correct; `enc_congr` transports it instead.
Folklore: no novelty claimed.

**F2b — ~~what the code order forgets~~(DONE, `VON-C-000017`).**Inclusion is exactly **bitwise
containment**: `S ⊆ T ↔ A S &&& A T = A S` (`Von.subset_iff_land_eq`). The numeric order `≤` was the
wrong question: `A` is a sum of powers, so `≤` compares magnitudes while `⊆` compares the *sets of
exponents*, which is what `&&&` compares. `Von.enc_mono` is the corollary that survived. This closes the
dictionary — `⊆ ↦ &&&`, `∩ ↦ &&&`, `⊔ ↦ +`, `\ ↦ −`, `△ ↦ ^^^`, `= ↦ =` — so every set-theoretic
operation has an exact bitwise image and nothing is "lost" except the *numeric* order, which never
corresponded to anything.

**F2c — ~~where the numeric order is meaningful~~(DONE, `VON-C-000019`).**The numeric code order
reflects inclusion **exactly on ordinals**: `S ⊆ T ↔ A S ≤ A T` for hereditarily finite ordinals
(`Von.ordinal_subset_iff_code_le`). It fails on general finite sets (`VON-C-000016`) and on merely
*transitive* ones (301/1296 pairs, exhaustive `VON-E-002`, `VON-C-000018`). So the dictionary is now
complete with an exact row for every relation, and the numeric order has a known and sharp domain:

| relation | code side | domain |
| --- | --- | --- |
| `S = T` | `A S = A T` | all HF sets |
| `⊆` | `A S &&& A T = A S` | all HF sets |
| `⊆` | `A S ≤ A T` | ordinals only |

The proof hinges on "every HF ordinal is a von Neumann numeral"
(`Von.exists_eq_nat_of_isOrdinal`), which needed only Mathlib's `IsOrdinal.toZFSet_rank_eq` plus
hereditariness to make the rank natural.

**F2d — ~~one-sided reflection~~(DONE, `VON-C-000020`).** `(∀ T, S ⊆ T ↔ A S ≤ A T) ↔ S = ∅`
(`Von.reflects_iff_eq_empty`): against an arbitrary partner, no nonempty set's code order stands in for
inclusion, since `T = {S}` has `A {S} = 2 ^ (A S) > A S` while `S ⊄ {S}`. So the ordinal hypothesis of
`VON-C-000019` is a property of a *subfamily*, which is the right level for it. The bounded experiment
`VON-E-003` initially reported 9 reflective codes; eight were artifacts whose witness lies above the
bound — recorded as a methodological finding, since a bounded search cannot refute a universal statement
whose witnesses are out of range.

**F2e — ~~composing the bridges~~(DONE, `VON-C-000021`).** `Von.nilpotency_index_code`: the membership
matrix of `x` is nilpotent with index `k + 1` **and** `T k ≤ A x < T (k+1)`, so the nilpotency index is
`1 + log*` of the code. Neither sets nor ranks appear on either side — the set theory is what makes the two
equal, and it cancels. This is the first statement in the programme relating a *matrix* invariant directly
to an *arithmetic* one, and its natural proof runs through two other disciplines. New module
`Von/LinearAlgebra/NilpotencyCode.lean`.

**F2g — ~~counting~~(DONE, `VON-C-000024`).** `|{x : rank x < r}| = T r`
(`Von.card_hfRankLt`), i.e. **the tower of twos is `|V_r|`**, and the sets of rank below `r` are exactly the
codes `0, …, T r − 1` (`Von.rank_decAux_lt_iff`). So the Ackermann code is a bijection `ℕ ≃ V_ω` whose
initial segments are precisely the cumulative-hierarchy levels. This explains the sharpness of
`VON-C-000006` structurally: the tower is not an artifact of the encoding, it is the level sizes.

**F2g′ — ~~code size vs graph size~~(REFUTED then corrected, `VON-C-000023` → `VON-C-000026`).**The
conjecture `T (n − 1) ≤ A x` (code tower-*larger* than the graph) is **false**: since `A x < T (rank x + 1)`,
any graph wider than a chain (`|tc x| ≥ rank x + 2`) violates it. The correct statement is a sandwich,
now proved:

    T (rank x) ≤ A x < T (|tc x|),

bounded below by the graph's *depth* and above by its *size*, meeting exactly on chains. The height gap
`|tc x| − rank x` measures how far the graph is from a chain — visible to the code only on the upper side.
The refutation is a warning about monotonicity: raising the argument of a monotone lower bound weakens
nothing and can easily invert the claim.

**F2j — ~~the sandwich in matrix terms~~(DONE, `VON-C-000027`).** `Von.nilpotency_sandwich` states, in one
declaration: `M ^ (k+1) = 0`, `M ^ k ≠ 0`, `(∀ s, T s ≤ A x ↔ s ≤ k)`, and `A x < T |tc x|`. One
hereditarily finite set, four descriptions — set, `0/1` matrix, natural number, rooted graph — with their
defining invariants in a single sentence. The programme's thesis in its first machine-checked form. Note
what it does *not* claim: `rank` determines all four invariants, but they do not determine each other
(`|tc x|` does not determine `rank x`, which is exactly the refutation of `VON-C-000023`).

**F2k — ~~multiplicative weights~~(DONE, with a correction — `VON-C-000028`).**Over a ring,
inclusion–exclusion is *solvable*: `Σ_{S∩T} w = Σ_S w + Σ_T w − Σ_{S∪T} w`, and at `w ≡ 1` it gives the
classical `|S∪T| + |S∩T| = |S| + |T|` — set cardinality with no encoding involved. **Correction:** the
earlier note here claimed this would make the `∩` row *derivable* from the `∪` row. It does not: `&&&` is a
statement about bits, not a consequence of a sum identity. The dictionary's rows are related by
inclusion–exclusion but are not derived from one another, and that is now recorded rather than hoped for.

**F2l — ~~the Cartesian product row~~(DONE, `VON-C-000029`).** `|S × T| = |S|·|T|` and
`popcount (A (S×T)) = popcount (A S) · popcount (A T)`. The product has **no** code identity and cannot: `A`
is the *additive* invariant, cardinality the multiplicative one. The dictionary is now split correctly:

| set-theoretic | code (exact) | cardinality (exact) |
| --- | --- | --- |
| `S ⊔ T` | `A S + A T` | `\|S\| + \|T\|` |
| `S ∩ T` | `A S &&& A T` | — |
| `S × T` | — | `\|S\| · \|T\|` |
| `T ^ S` | — | `\|T\| ^ \|S\|` (open) |

Mathlib already had `pair`, `pair_injective`, `prod`, `mem_prod`, and further along `IsFunc`, `funs`, `map` —
the task had been scoped as "requires Kuratowski pairs, which the library lacks", which was simply false.
Check the dependency source before declaring a construction missing.

**F2m — ~~the exponential row~~(DONE, `VON-C-000030`).** `|T ^ S| = |T| ^ |S|` and
`popcount (A (funs S T)) = popcount (A T) ^ popcount (A S)`, via an explicit equivalence between function
graphs and functions (`Von.funsEquivFun`). The trio is complete and the split is exact:

| arithmetic | set operation | carried by |
| --- | --- | --- |
| `+` | disjoint union | the code, `A (S ⊔ T) = A S + A T` |
| `·` | product | cardinality, `\|S × T\| = \|S\|·\|T\|` |
| `^` | function space | cardinality, `\|T ^ S\| = \|T\|^\|S\|` |

The Ackermann code is the additive invariant; cardinality is the multiplicative and exponential one. This is
the sharpest available statement of which arithmetic corresponds to which set structure.

**F2n — ~~relations as function graphs~~(DONE, `VON-C-000032`).** `relComp`, `isFunc_relComp`,
`graphEval_comp`, `relComp_assoc` — the relations horizon has reached Level 3 (operation preservation).
`funs` is now an operation-closed family: a category of hereditary finite sets, function graphs as morphisms.
The transferable finding is the hypothesis analysis — associativity needs `f ⊆ S × T` and `g ⊆ T × U` but
*not* `h ⊆ U × W`, because `relComp`'s witnesses are typed.

**F2o — ~~unit and inverse~~(units DONE, inverse half open, `VON-C-000033`).** `idGraph`, the unit laws,
and `iso → bijective`. The category axioms are complete. The transferable finding is the *one-sided typing
pattern*: **destruction is free, construction is typed** — pulling information out of a composition needs no
hypotheses, rebuilding a set needs `f ⊆ S × T` so that its elements can be exhibited as pairs. That single
observation explains every hypothesis in `Von/Relations/Composition`.

**F2p — ~~bijective → iso~~(DONE, `VON-C-000034`).** `relComp_invertible_iff_bijective` closes the
characterization, and `card_eq_of_relComp_eq_idGraph` gives its quantitative shadow: isomorphic sets have equal
cardinality, so the code is *finer* than isomorphism while its weight (popcount) is *invariant* under it. With
`VON-C-000031` (different sets, equal cardinality) the picture is now fixed: `A` distinguishes more than iso,
and `popcount` less than anything.

The enabling lemma was `graphEval_isFunc_graphOf` — the *pointwise* round trip. It had existed only in
function-level form (`funext` inside `funsEquivFun`), and promoting it to a pointwise statement is what made
the composite calculations go through. Recorded because the previous iteration called this direction "no
conceptual obstruction identified" and was right about the mathematics but wrong about the friction: the
obstruction was a missing named lemma, not a missing idea.

**F2q — ~~groupoid and cancellation~~(DONE, `VON-C-000035`).** `relComp_cancel_left`,
`relComp_inv_unique`, `IsIso` with `isIso_idGraph` / `IsIso.symm` / `isIso_relComp`. Hereditary finite sets
with function graphs form a **groupoid**.

Two findings worth carrying forward. (i) *Cancellation is derived, not assumed*: a six-line `calc` using only
the unit laws and associativity, no extra category structure. (ii) *The methodological one*: `isIso_relComp`
has a six-step associativity proof and a four-line proof through `isIso ↔ Bijective` plus `graphEval_comp`.
The second was available only because the bijection criterion had been proved for its own sake one iteration
earlier. General rule, now observed twice: **once a structural characterization exists, operation-preservation
statements are cheaper through it than through the axioms.**Prefer proving characterizations before closure.

**F2r — ~~counting automorphisms~~(DONE, `VON-C-000036`).** `|Aut S| = |S|!` by restricting
`funsEquivFun` to bijections (`funsEquivPerm`), and `|Aut S| ≤ |S| ^ |S|`. First statement in the programme
relating two rows of the arithmetic table: the exponential row counts all endographs, the factorial the
invertible ones.

**RETRACTED, and the retraction is the finding.**Last iteration's F2r predicted `|Aut S| ∣ |funs S S|`, i.e.
`n! ∣ n^n`. **False**: `n = 3` gives `6 ∤ 27`. The mistake was importing Lagrange's theorem into a setting
that is a *category*, not a group — `funs S S` is closed under composition only for composable pairs and is
not a group, so no divisibility follows. What survives is the subtype inclusion. Rule extracted: **categories
give inclusions, groups give divisibility; check which structure you actually have before predicting a
divisibility.**The check that would have caught it is a single instance — `n = 3` — which is now the first
thing to try on any divisibility conjecture about these objects.

**F2t — the category paper (DELIVERED, `VON-P-004`, `VON-R-005`).**Five iterations of module work
consolidated into the third standing asset. Writing it found two missing audit entries (`relComp`, `idGraph`)
and forced the side-by-side comparison with `VON-P-002` that produced the invariant-resolution table.

**F2u — ~~exact rank transport~~(DONE, `VON-C-000037`).** `Von.height_eq_rank`: for every vertex of the
canonical membership graph, `(height v : Ordinal) = rank v`; and `sup_height_eq_tcRoot`, `univ.sup height =
height root`. `sup_height_le` (an inequality) is superseded by an equality. One well-founded induction.

Task is now closed in its *provable* form, and the original framing is recorded as misguided: counting
rooted graphs "up to rooted isomorphism" needs quotient theory, while the useful content is per-object. With
`height = rank`, the counting theorem reads as "there are `T r` HF sets whose canonical graph has height below
`r`" — no quotient, no classes.

The sets ↔ graphs ↔ matrices chain now goes both ways on *both* hops: canonical graph forward, height = rank
backward; membership matrix forward, nilpotency index = rank + 1 backward (`VON-P-003`). The middle object is
shared, so the composite set → matrix map is rank-faithful in both directions — which is what turns the
nilpotency sandwich (`VON-C-000026`) from a one-way estimate into a two-way bridge statement.

**F2v — ~~level sizes and width~~(DONE: `VON-C-000038` proved, `VON-C-000039` refuted).**Level sizes
`|{rank = k}| = T (k+1) − T k` proved (`Von.card_hfRankEq`) and independently recomputed from codes by
`VON-E-004` (`1, 1, 2, 12, 65520`). The width question is **refuted**: 17 collisions below rank 5, smallest at
`(rank, card) = (3,2)` where codes `5` and `12` have widths `4` and `5`.

The refutation is informative rather than merely negative: width measures **overlap of element closures**,
which depth and root breadth cannot see, and that is precisely the quantity the sandwich's upper bound
`A x < T (|tc x|)` needs. So the bound is not replaceable by anything in terms of `(rank, card)`.

Two method lessons, both now cheap to reuse: pose finite-domain questions about HF sets **about codes**(the
elements of `n` *are* its bit indices, so traversal needs no decoding); and **push rank questions down to `ℕ`
early** — the ordinal `lt_succ` cancellation in `card_hfRankEq`'s inverse direction was avoidable by writing
`rank = s` for a natural `s` and finishing with `omega`.

**F2w — ~~the defect invariant~~(bound PROVED `VON-C-000040`; defect REFUTED `VON-C-000041`).**Two
results from one experiment plus one proof.

*Proved*: `|tc x| ≤ T (rank x + 1)` and hence `A x < T (T (rank x + 1))`. This **closes the sandwich in one
invariant**: for `r = rank x`, `T r ≤ A x < T (T (r+1))`, with no width, cardinality or graph size on either
side. The only missing ingredient was `Von.HF.of_reach` — every set reachable from an HF set is HF — three
lines that had simply never been needed before. The bound is true but **not attained** for `rank ≥ 2` below
rank 5, so the upper side is loose; recorded as a gap, not as sharpness.

*Refuted*: the closure-overlap defect `∑|tc y| − |⋃ tc y|` is **not** determined by `(rank, card, |tc|)` — 61
collisions, smallest at `(3,2,4)`. Combined with `VON-C-000039`, this says no small tuple of counting
invariants summarises the closure's structure; consistent with the proof needing a tower bound rather than an
exact formula.

*Method*: refuting a functional-dependence claim costs a ten-line `dict` over `range(65536)`; proving one costs
hours. **Run the refutation first.**Both refutations in this line came from the same script pattern: group by
the proposed independent variables, look for multiply-valued groups.

**F2x — ~~maximise width at fixed rank~~(DONE, `VON-C-000042`).** `M(r) = 1 + T r`, proved as an upper
bound (`Von.card_tc_le_succ_tower`) and confirmed attained at every rank below 5 (`VON-E-006`). This
**collapses `VON-C-000040`'s tower to a single level**: the width bound goes from `T(r+1) = 2^(T r)` to `1 + T r`,
and the code bound from `T(T(r+1))` to `T(1 + T r)`.

The proof is three lines once the right observation is made: the only vertex of `tc x` with rank *equal* to
`rank x` is `x` itself, so **erasing the root** leaves a set whose elements all have strictly smaller rank.
`VON-C-000040` had proved only `≤` and so could not see it.

A mechanization lesson worth keeping: the first attempt encoded the root as `none` of an `Option`, needing
`beta_reduce`/`split_ifs`/`dif_pos` to prove injectivity. Doing the case analysis **on the finset**
(`Finset.erase`) instead of inside the function turned it into a plain identity map. Also: `Finset.erase` needs
`DecidableEq ZFSet`, which is only available under `Classical` — `open Classical` was absent in that module, so a
local `classical` was required.

**F2y — ~~width vs code maximisers~~(DONE, and it turned into a CORRECTION: `VON-C-000043`).**

Chasing the question "is the code bound attained?" forced the comparison I should have made three iterations
ago: `rank_lt_iff_enc_lt` **already** gives `A x < T (r + 1)`, and `T (r+1) ≤ T (1 + T r)`. So every
width-derived code bound of iterations 30–33 was strictly weaker than one already available, and the sandwich's
upper side `A x < T (|tc x|)` is a *consequence* of `rank_succ_le_card_tc` plus monotonicity, not independent
information.

The correct final statement is a three-link chain:

    T (rank x) ≤ A x < T (rank x + 1) ≤ T (|tc x|)

links 1–2 being the rank characterisation and link 3 the width comparison. **The width adds no bound; it adds
an interpretation** — the gap between `rank + 1` and `|tc|` measures how much wider than a chain the graph is.

Nothing mathematical is lost: `|tc x| ≤ 1 + T (rank x)` (sharp, attained), `height = rank`, and the two
width/cardinality refutations all stand. What was wrong was the *headline* — they are graph theory advertised
as arithmetic.

**The rule, which is the useful output of this iteration:** when a characterisation `P x ↔ Q x` exists, every
later bound on `Q x` must be compared against `P`-at-the-next-index before being called an improvement. The
check is two lines; skipping it cost about three iterations of width-sharpening in a slot that was already full.

**F2z — ~~repair the papers~~(DONE, `VON-R-006`).** `VON-P-002` now states the sandwich as the three-link
chain and marks the width result as graph theory; `VON-P-003` upgrades the set ↔ graph transfer from bounds to
the equality `height v = rank v`. Both papers carry the correction explicitly.

**The gate gained a fifth check, and it was verified by breaking it.**The traceability rule ("every theorem
names its declaration") was aspirational: a scan found **26** cited declarations outside the axiom audit — all
real, none verified. All 26 are now audited (200 total), and `Scripts/gate.py` fails if any paper cites a
`Von.*` name the audit does not cover. Injecting a bogus citation confirmed it reports the paper and the name
and exits non-zero.

Two process failures from that verification, both worth carrying: a probe that reported `exit 1` with empty
stdout had not run at all (`lake` is not on the PATH of a code-execution subprocess) — **a failing exit code
proves nothing about which check fired**; and a regex written through a heredoc needed its actual bytes read
before I could trust that "the check passes" meant *the property holds* rather than *the pattern matches
nothing*.

**F3a — ~~give the width results a home~~(DONE, `VON-P-005`).**A research note on the canonical
membership graph: height = rank exactly, the sharp width bound `|tc x| ≤ 1 + T (rank x)` (attained), the two
independence refutations, level sizes, and — in its own §7 — the correction that the width does *not* bound the
Ackermann code. The note is deliberately separate from the arithmetic papers because the material is about
graphs.

The new gate check paid for itself immediately: it rejected my own first draft for citing
`Von.tcGraph_wf`, which was not audited. **A paper cannot cite a declaration the audit does not cover** — the
rule is now enforced, and it caught its author within one iteration of being written.

**F3b — ~~the spectral question~~(DONE, `VON-C-000044`).**The question's premise was wrong twice over, and
the resolution is better than the question.

* No residual factor: a nilpotent matrix has `charpoly = X ^ (size)` **exactly**. A polynomial with nonzero
  constant term would force a nonzero eigenvalue.
* The exponent is the **width** `|tc x|`, not the height. So the characteristic polynomial measures size and
  the nilpotency index (minimal polynomial) measures depth, `rank x + 1`.

The spectral data therefore **separates** the two invariants that `VON-P-005` had to separate
set-theoretically, and the gap between exponents is exactly the height/width gap — with
`rank_succ_le_card_tc` making it a spectral restatement of "depth ≤ size". That is the form the open question
was reaching for.

Mechanization: `charpoly` needs a ring while the matrix is over a general `Semiring`, so the theorem is stated
for `R = ℤ` (the natural home for a `0/1` matrix); and `Polynomial.X` must be qualified when promoting into a
module that does not `open Polynomial` — bare `X` resolved silently and failed only at the build.

**F3c — two bounded follow-ups**(: `minpoly` form over `ℚ`; the `X^(size−2)` coefficient). Still open,
still bounded. Deferred deliberately: the register was down to bounded follow-ups, which §7 treats as a signal
to plan rather than to proceed.

**F4 — FRONTIER DISCOVERY: order theory (`VON-I-002`).**Surveying the record showed the programme keeps
proving order-like statements — subset as bitwise containment, subset as numeric order on ordinals, iso as
collapse equality, rank monotone along `∈` — **without ever recording the order structure they live in**. The
discipline is present in content and absent in form. `VON-I-002` surveys what exists, what Mathlib supplies
(`ZFSet.IsTransitive`, `mem_wf`), and notes that `⊆` is *decidable* on finite families via bitwise containment,
so every order question is one the experiment workspace can answer.

**F4a — `tc` as a closure operator (DONE, `VON-C-000045`).**Extensive, transitive, minimal inside transitive
supersets — and monotone **only away from the root**. The first statement I wrote, `x ⊆ y → tc x ⊆ tc y`, is
**false**: `⊆` constrains the members of `x` and says nothing about `x` itself.

That is the **third** appearance of one asymmetry, which is now enough to call it structural:

1. `relComp`'s units are one-sided, because witnesses come from `elems` (`VON-C-000032`);
2. the sharp width bound holds *because* the root is the only vertex of rank `rank x` (`VON-C-000042`);
3. closure laws hold modulo the root (this record).

> `⊆` is a statement about members. `tc`, `∈` and composition single out a root. Laws that **move** the root
> need a hypothesis; laws that **consume** it are free.

**F4b — ~~the open characterisation~~(ANSWERED in one iteration, `VON-C-000046`).**

    numeric order reflects inclusion ⟺ the family is totally ordered by inclusion

`Von.reflects_iff_chain`. Two lines: `enc` is monotone and injective, so on a chain `A S ≤ A T` with `S ⊄ T`
forces `T ⊂ S`, hence `A T ≤ A S`, hence `S = T`.

This **answers the mission's §19 question** — and the suggestion there ("consider families totally ordered by
inclusion") was exactly right. It also demotes three earlier records from results to instances:

* `VON-C-000019` (ordinals reflect): ordinals are a chain. The ordinal hypothesis was *sufficient and very far
  from necessary* — any chain reflects, including chains of non-ordinals.
* `VON-C-000016`, `VON-C-000018`: all sets, and transitive sets, are not chains, so they fail. The specific
  counterexamples were never needed to see *why*.

**The methodological lesson is the important part.**The previous iteration registered this OPEN with three
candidate dividing lines and an experimental plan. None was needed: with the ingredients written down
(`enc_mono`, `enc_injective`, `≤` total), the answer is structural. The candidates were the wrong shape of
thinking — property-hunting rather than asking what injective-plus-monotone-already-forces into a total order.

> **Before proposing candidate characterizations, ask what the existing structure already forces.**

Registering it OPEN and then finding it takes two lines is information about how questions were being posed,
and it is recorded as such rather than quietly closed.

**F4c — ~~propagate the answer~~(DONE, `VON-R-007`).** `VON-P-002` gained a §4.1 with the general
characterization and its two-line proof; its abstract now says the numeric order is meaningful on chains and
nowhere wider; `VON-C-000019` and `VON-C-000020` carry visible amendments retitling them as an *instance* and as
a statement about quantification respectively. The strict form was also added:

    Von.ssubset_iff_lt_of_chain : on a chain, Dec m ⊂ Dec n ↔ m < n

i.e. on a chain the code is an **order embedding**, not merely order-preserving-and-reflecting.

Mechanization trap recorded: `⊂` on `Set` is `⊆ ∧ ¬ ⊇`, not `⊆ ∧ ≠` — the contradiction comes from `subset_refl`
after rewriting, not from `rfl`.

**F4d — ~~what do chains look like~~(ANSWERED: `VON-C-000047`, partially formalized).**

    height (V_r, ⊆) = T (r−1) + 1 = 1, 2, 3, 5, 17, 65537, …

The intuition "chains have length ≤ r because rank increases along `⊂`" is **false** — `{{∅}} ⊂ {{∅}, ∅}` are
comparable with equal rank. The true bound: a member of `V_r` has rank `< r`, so all its *elements* have rank
`< r−1`, hence every member of the chain sits inside `V_{r−1}` (which has `T (r−1)` elements), and a chain of
subsets of an `n`-element set has at most `n+1` members.

Both halves of that argument are verified in the library:

    Von.card_le_tower_of_rank_le : rank S ≤ k → |S| ≤ T k
    Von.finset_chain_card_le : a ⊆-chain of subsets of an n-element set has ≤ n+1 members

`VON-E-007` confirms the height exactly, exhaustively to `r = 5`, with the extremal chain ending at `V_{r−1}`.

**The composition is deliberately not formalized**: it needs `Finset ZFSet → Finset (Finset ZFSet)` through
`ZFSet.elems`, whose finiteness witnesses are dependent, so the map is not function-extensional without a
`Classical.choice` wrapper. Bookkeeping, not mathematics — stated as the open half rather than forced with
`sorry`.

**A computation bug worth carrying (§10 discipline):** `VON-E-007` first returned `1, 1, 2, 4, 16` — one short at
every level — because the submask enumeration skipped the empty submask, losing the `∅` end of every chain. The
lesson: **a uniform discrepancy across cases indicts the computation; a sporadic one indicts the conjecture** —
and one hand-checkable instance (`∅ ⊂ {∅}` has length 2 in `V_2`) would have caught it before any interesting
level was computed.

**F4e — ~~the transport~~(DONE, and my recorded obstruction was wrong).**

`VON-C-000047` said the composition needed "a `Classical.choice` wrapper because `elems` demands each set's own
witness". It needs nothing of the kind: **`Finset.attach` carries each element's membership proof**, so on
`C.attach` every set arrives with its witness and the cardinality map is an ordinary function. Then

    Von.chain_card_le : a ⊆-chain of sets of rank ≤ k has at most T k + 1 members

which *is* the height bound: height `(V_r, ⊆) ≤ T (r−1) + 1`. Two supporting lemmas
(`elems_subset_of_subset`, `elems_card_lt_of_ssubset`) reduce the whole thing to "a proper inclusion strictly
increases the element count".

Rule extracted: **when a dependent argument blocks a `Finset` map, look for the subtype-carries-its-proof
constructor (`attach`) before reaching for `Classical.choice`.**I had recorded the wrong obstruction with some
confidence; the correction is the useful artifact.

Still open: **attainment** — the extremal chain `∅ ⊂ {x₁} ⊂ ⋯ ⊂ V_{r−1}` is not constructed in Lean, so the
statement is a verified inequality plus a computational equality (`VON-E-007`, exhaustive to `r = 5`).

**F4f — order theory consolidated into `VON-P-006` (`VON-R-008`).**The paper collects the closure-operator
laws, the chain characterization, the level height bound, and the three demotions of earlier records from
characterizations to instances. Its two prominent corrections: the ordinal hypothesis is not the
characterization, and `tc` monotonicity is false as usually stated.

Two rules extracted, both from cases where the *recorded* difficulty was not the real one:

> Before proposing candidate characterizations, ask what the existing structure already forces.
> Before reaching for `Classical.choice`, look for the subtype that already carries its proof.

**A limitation in the gate itself, found by hand:** it matches only names carrying the `Von.` prefix, so a
misspelled declaration in prose (`ackermannViaDec` for `ackermannEquiv`) passes. The citation check is a
declaration spell-checker, not a prose one — recorded rather than patched, because the fix (matching backticked
identifiers generally) would flood the check with false positives from ordinary words.

**F4g — the closure operator's root exception was an artifact (`VON-C-000048`).** `VON-C-000045` and
`VON-P-006` §4/§6 explained `tc`'s monotonicity exception as a structural root/rest asymmetry. Wrong: `tc`
contains the root, and the standard closure does not. With

    transClos x = tc x \ {x} (`Von.transClos`)

all four laws hold **unconditionally** — extensive, monotone, transitive, minimal. New module
`Von/SetTheory/ClosureOperator`; gate 225. `P-006` §4 and §6 revised, the asymmetry claim restricted to
`relComp`-style operations.

This is the **third** obstruction in the programme recorded with false confidence that dissolved on contact
(after `VON-C-000046`'s "three candidate dividing lines" and `VON-C-000047`'s "needs `Classical.choice`"). All
three dissolved *while attempting something else* — none was resolved by staring at the conjecture. Operational
consequence for how this programme should spend effort: **the frontier advances faster by starting the next
construction than by deepening the analysis of a recorded obstruction.**

**Module-system hazard, recorded:** in a `module` file, declarations are **private by default**, and a `public`
declaration mentioning a privately imported module's names is an error. The failure mode is silent — `lake build`
succeeds, the constant simply does not exist for importers. Diagnose from the `.ilean`'s `_private.` prefixes.
Five build cycles were spent on this; it belongs in the skill, not in the next agent's rediscovery.

**F4j — the transfer principle, and a bound I overstated twice (`VON-C-000050`).**The premise of F4j was
wrong: **no** existing bound carries an `IsTransitive` hypothesis, so there was nothing to drop — the rank, width
and chain bounds were already hypothesis-minimal. Recorded as a refuted premise rather than retconned.

What the attempt did produce:

    Von.transfer_of_transitive : P inherited by subsets, P true on transitive HF sets ⇒ P true on all HF sets
    Von.rank_transClos_eq : rank (transClos x) = rank x

The transfer is **optimal** — `transClos x` is the least transitive superset, so the reflector is the cheapest
witness that could exist. The rank statement is the reflector costing nothing, which is what makes a rank-stated
bound transfer at the same rank.

**And a correction worth more than the theorem.**I first wrote `rank (transClos x) ≤ rank x + 1` and asserted
`x = {{∅}}` as a tightness witness. Both wrong: `{{∅}}` has rank 2, not 1 (I read "one level up" off the syntax
and never computed it), and `VON-E-008` found no set below rank 5 where the `+1` is taken. The uniform absence
of tightness *was* the theorem — equality everywhere forced the other inequality, which holds because each member
of `x` is a member of the closure.

Rule for the experimental workspace, now written into `VON-E-008`: **a uniform extremality across every rank is
usually a theorem; a uniform discrepancy is usually a bug.** `VON-E-007`'s wrong first run and this one had the
same signature with opposite meanings.

**Order-theory line — closure ledger.**Every item opened in this direction, with the record that closed it.
The narrative lives in `VON-R-007`/`VON-R-008` and `VON-P-006`; this is the state, not the history.

| item | question | closed by |
| --- | --- | --- |
| F4 / F4a | is `tc` a closure operator? | `VON-C-000045` — three laws, one root exception |
| F4b | characterise the families where the code order means inclusion | `VON-C-000046` — exactly the chains |
| F4c | propagate the answer to the papers | `VON-R-007`, `VON-P-002` §4.1 |
| F4d | how long can a `⊆`-chain be inside a level? | `VON-C-000047` — `T(r−1)+1`, bound proved |
| F4e | assemble the ZFSet-level height bound | `Von.chain_card_le` — `Finset.attach`, no choice needed |
| F4f | consolidate the order theory | `VON-R-008`, `VON-P-006` |
| F4g | is the root exception structural? | `VON-C-000048` — no, it is definitional |
| F4i | is `transClos` a Galois connection? | `VON-C-000049` — yes, a reflector |
| F4j | drop a transitivity hypothesis via the adjunction? | `VON-C-000050` — premise wrong; produced the transfer principle and rank preservation instead |

**F4h — attainment, still open.**The extremal chain `∅ ⊂ ⋯ ⊂ V_{r−1}` needs an enumeration of `V_k`'s
elements pushed through `ofFinset`. `transClos` now supplies the "least transitive set containing `x`" object the
construction wanted, so the pieces exist; the work is ordinal-indexed bookkeeping, not mathematics. Lower value
than the closure results it accidentally produced, and it stayed lower-value — recorded honestly rather than
dressed up. It is a completeness gap in `VON-C-000047`, not a mathematical question.

**F4k — the transfer principle found no consumer; the width formula became a characterisation (`VON-C-000051`).**
The premise failed for the second time in a row: `nilpotency_index_code` is already stated for all hereditarily
finite sets, and so is every other bound in `Von/`. **The library was already hypothesis-minimal — there was nothing
for the transfer principle to drop.**

Stopping the search and asking the opposite question — *what does transitivity force that nothing else does?* —
produced a characterisation:

    Von.card_tc_eq_succ_iff_transitive : |tc x| = |x| + 1 ↔ x.IsTransitive

`VON-E-009` (65 536 sets, 4 131 transitive) found **zero** non-transitive sets satisfying the formula, which is
what made the converse worth proving. This pins `VON-P-005`'s width bound exactly: for general sets the slack is
non-transitivity, and the bound `1 + T(rank x)` is best possible precisely at the full levels `V_r`.

**F4l — retry the transfer properly.** `Von.transfer_of_transitive` still has no consumer after two
attempts. A transfer principle for a hypothesis the library never uses has only speculative value; the next
attempt must begin from a theorem **not yet in `Von/`**.

---

**F5 — TRANSITION TO COUNTING (`VON-E-010`, `VON-E-011`, `VON-C-000052`, `VON-C-000053`).**With
`|tc x| = |x| + 1 ↔ x.IsTransitive` (`VON-C-000051`) transitivity became decidable by code arithmetic, which
makes transitive sets *countable* as a population. Two experiments, one refutation, one open conjecture:

* **REFUTED**: transitive HF sets of size `n` are not counted by the topology numbers `1, 1, 4, 29, 355, 6942`.
  Computed `1, 1, 1, 2, 9, 26, 83` — agreement fails at `n = 2` and widens. *Resemblance between two closure
  conditions is not a bridge; a bridge needs a map.* (`VON-C-000052`)
* **OPEN**: `x` transitive ⇒ `rank x ≤ |x|`, sharp at `V_n` (`VON-C-000053`). Zero violations below rank 6. This
  is the missing lemma that makes the counts provable, and it explains a spectral asymmetry: on transitive sets
  `charpoly = X^(|x|+1)` while the nilpotency index is `rank x + 1`, so the two polynomials separate **size from
  rank** and their exponent gap is exactly `|x| − rank x`.

**Literature obligation discharged (`§14`).**HF-set enumeration is *solved literature*: Audrito, Tomescu &
Wagner (arXiv:1309.2512, J. Logic & Computation 2014) settle Kirby's 2008 problem for the adjunctive hierarchy's
level sizes, and transitive sets are extensional acyclic digraphs under the Mostowski collapse. **No novelty is
claimed for the counts.**What is ours is the verified test — these numbers are computable from codes without
building sets.

**F5a — CLOSED: `rank x ≤ |x|` for transitive sets (`VON-C-000053`).**

    Von.rank_le_card_of_transitive : x.IsTransitive → rank x ≤ |x|
    Von.rank_le_card_le_tower_of_transitive : rank x = r → rank x ≤ |x| ∧ |x| ≤ T r

Four lines: `rank x = r` gives `MemChain x r`; `Von.memChain_succ_le_card_tc` turns a chain of length `r` into
`r + 1 ≤ |tc x|`; `VON-C-000051` turns `|tc x|` into `|x| + 1`. The sandwich `rank x ≤ |x| ≤ T r` is now a
theorem, and it holds **only** on transitive sets.

**My recorded obstruction was wrong — for the third time in the programme.** `VON-C-000053` asserted that the
missing ingredient was transporting a `MemChain` witness into a `Finset`, blocked by `MemChain` being a `Prop`
recursion. `Von.memChain_succ_le_card_tc` does exactly that transport and predates the conjecture. I wrote the
obstruction into the very record that posed the question, without grepping for the lemma it named as missing.

> **Before writing an obstruction into a record, run the search the obstruction implies, and name it in the
> record.**An obstruction is a falsifiable claim about the library. This is now recorded in the skill as well as
> here, because the rule has failed three times and stating it has not been enough.

**F5b — the counts cannot be extended by level enumeration, and here is why (, closed as infeasible).**
The smallest set of **rank 6** has bit length 65536 — it is `2^65535 + 2^15 + 2^3 + 2 + 1` — because rank 6
requires a member of rank 5, and `V_5` already has code `2^65535 + …`. So `VON-E-010`'s window `rank < 6` cannot be
pushed to `rank < 7` by scanning codes: the numbers are ~19 700 digits wide, not merely large. The rank-5 level
ends at `V_4 = 2^17 − 1 = 131071`, which is exactly where the enumeration stops.

Consequence: `VON-E-010`'s size-6 row stays a lower bound, not because the mathematics is missing (it is now
proved — `VON-C-000053`) but because **the code representation itself becomes useless past rank 5**. Counting
transitive sets of size `n ≥ 6` needs a different generator: enumerate transitive extensional `∈`-relations on
`n` labelled points and quotient by isomorphism, which is the literature's framing (extensional acyclic digraphs)
rather than the Ackermann code's framing. That is a representation-discovery task, not an enumeration-tweak, and it
is recorded as such: ****.

**F5c — consolidated into `VON-P-007` (`VON-R-009`).**The transitivity line now has an organising statement
rather than five separate results: for each invariant pair, what holds in general and what holds under
transitivity. `VON-P-006` §4/§6 is cross-referenced and its withdrawn asymmetry principle is superseded.

The paper carries the programme's three live corrections (the root/rest asymmetry, `VON-P-003` §9's residual
factor, and `VON-C-000053`'s fabricated obstruction) and an explicit novelty statement: HF enumeration is solved
literature, transitive sets are extensional acyclic digraphs, nothing here is new mathematics.

**Gate observation.**The citation check fired on two declarations written `Von.*` in prose where the library has
`ZFSet.*` — a *prose* error invisible to both the build and the audit. Its coverage is papers only, so a wrong
name inside a `Research/` note still slips through; noted rather than fixed, since widening it would flag ordinary
words (see `VON-R-008`).

**F5e — REFUTED in one iteration (`VON-C-000055`, `VON-E-012`).**The guess was that `rank x = |x|` forces
`x = V_{|x|}`. It cannot: `|V_r| = T r = 1, 1, 2, 4, 16, …`, so `V_r` attains the **upper** end of
`VON-C-000053`'s sandwich and the lower end is a different family. Smallest witness against both candidate
families (`V_n` and the towers):

    {∅, {∅}, {{∅}}} code 7, rank 3, size 3, elements mutually incomparable

Complete extremal counts for ranks 0–4: `1, 1, 1, 2, 8`; ranks ≥ 5 truncated by the code representation.

**The transferable lesson, now recorded three times over:** an extremal claim should be checked by computing its
first cases before it is proved. `|V_3| = 4 ≠ 3` is arithmetic, not a theorem. Of the last four hypotheses in this
programme, three died in one script each, and every one of them was cheaper to kill than to prove.

**F5f — the counting wall fell, and both counts are now known (`VON-C-000056`, `VON-C-000057`, `VON-E-013`).**
 asked for a generator that does not depend on Ackermann codes. The construction: `∈` is acyclic on a
transitive set, so order its elements topologically; then each element is a subset of the *earlier* ones, and
conversely any such choice is transitive by construction. Search space `2^(n(n−1)/2)` — 32768 at `n = 6` instead
of `2^65536`.

    size 0 1 2 3 4 5 6 7
    count 1 1 1 2 9 88 1802 75598
    rank=n 1 1 1 2 8 64 1024 32768

**The counts are OEIS `A001192`** — "full sets", i.e. transitive sets, in the Handbook since 1973 (Comtet 1974
p. 123; Tomescu's thesis *Sets as Graphs*, 2011; closed form by Hanna). My `VON-E-010` rows `26` and `83` were
truncated lower bounds for `88` and `1802`, and are corrected in place. **Nothing new** — and the earlier framing,
that computing these was a contribution, was too generous.

**The extremal subfamily is `2^C(n−1,2)`** = labelled graphs on `n−1` vertices, verified to `n = 7`
(`VON-C-000057`, OPEN). That single formula explains `VON-C-000055`'s refutation — chains and towers are two
graphs (complete, empty) among all of them — and would give the classification that asks for, if the
bijection exists.

**F6 — structure verified, explanation refuted, literature half-open (`VON-R-010`).**

* **Verified**(all extremal sets to `n = 6`): every extremal set has **exactly one element of each rank**
  `0 … n−1`. Provable via an *initial segment* lemma (if `k < rank x` on a transitive `x`, some member has rank
  exactly `k`, by descending membership with transitivity keeping the descent inside `x`).
* **Refuted**(mine, one iteration old): the proposed graph bijection. Comparability among the rank-`1…n−1`
  elements yields only `2^C(n−2,2)` classes — `1, 1, 1, 2, 8, 64` against `1, 1, 2, 8, 64, 1024`. The count
  `2^C(n−1,2)` stands; the reason is unknown.
* **Literature**: Tomescu's Chapter 2 is exactly *Combinatorial Enumeration of Sets* (§2.1, §2.1.1 labelled
  extensional acyclic digraphs). The extract reached only headings, so the rank-refined formula is neither
  confirmed nor excluded — recorded as an open check, not a claim.

**F6b — DONE: initial segments of rank (`VON-C-000057` structural half).**

    Von.exists_mem_rank_ge : k < rank x → ∃ y ∈ x, k ≤ rank y
    Von.exists_mem_rank_eq_of_transitive : x transitive, rank x = r, k < r → ∃ y ∈ x, rank y = k
    Von.exists_mem_rank_eq_of_extremal : x transitive, rank x = |x|, k < |x| → ∃ y ∈ x, rank y = k

Two steps, both short: rank read backwards (a supremum's definition), then a descent in which **transitivity is
load-bearing exactly once** — it is what keeps the descent inside `x` after leaving `x` for one of its members.
Strong induction on the member's rank terminates the descent.

**The first proof sketch in this programme to survive contact with Lean unchanged.**Every earlier sketch either
died (the spectral draft), was superseded (`VON-C-000047`'s transport), or turned out to be a lemma that already
existed (`VON-C-000053`). Recorded because "the sketch survived" is evidence about the sketch, not about luck.

**Still open on this line:** uniqueness (each rank occurring exactly once) needs surjectivity plus equicardinality —
a `Finset` counting argument, deliberately not attempted here; and `2^C(n−1,2)` remains unexplained, with its
proposed explanation refuted (`VON-R-010`).

**F6d — `VON-P-007` revised with §7.1 (`A001192`, extremal formula, initial segments).**The paper predated four
results; it now carries the counting programme as its own section, including the correction of my published
truncated counts and the refutation of the graph bijection. `Papers/Index.md` updated.

**F6c — DONE: uniqueness of ranks in extremal sets (`Von.rank_injOn_of_extremal`).**Equal ranks force equal
members, by pigeonhole: the `ℕ`-valued rank map on the `|x|` members has an image containing every `k < |x|`
(existence, `F6b`), hence of full cardinality, hence injective (`Finset.card_image_iff`).

    Von.exists_mem_rank_eq_of_extremal : k < |x| → ∃ y ∈ x, rank y = k (existence)
    Von.rank_injOn_of_extremal : rank y = rank y' → y = y' (uniqueness)

**The extremal structure is therefore complete**: an extremal transitive set has exactly one element of each rank
`0, …, n−1`. Only the *count* `2^C(n−1,2)` and its explanation remain open.

**API risk retired by a two-line probe.** `Finset.image` was untested in `module` public environments (after
`Finset.insert` turned out unavailable), so a throwaway `public theorem` using it was appended and built *before*
the proof was attempted. One cycle, and it decided between two proof routes. This is the right order of operations
and should be the default: **test the environment a route needs before committing to the route.**

**F7 — the rank profile cannot see transitivity (`VON-C-000058`, `VON-E-014`).**Having proved that transitive
sets have initial-segment rank profiles, the next question was sufficiency. It fails completely: **8 160 of 65 536**
sets below rank 5 are non-transitive with a perfect initial-segment profile. Smallest:
`{∅, {∅}, {∅,{∅}}, {{{∅}}}}` (code 27, rank 4) — it takes its height from a member whose own member is absent.

**The contrast is the result.**Three invariants, three different powers over the same population:

| invariant | detects transitivity? |
| --- | --- |
| rank profile | **no** — 12% counterexamples |
| code order | no — only chains (`VON-C-000046`) |
| width `|tc x| = |x| + 1` | **yes, exactly**(`VON-C-000051`) |

Transitivity is a property of the **closure**, not of the height and not of the code. This is the programme's
cleanest instance of its own organising claim: which invariant you carry determines which structural facts are
visible. Rank sees depth; the code sees additive structure; only the closure sees shape.

**F8 — the count remains the only open item on this line, and it is blocked (`VON-C-000057`).** `2^C(n−1,2)` for
the rank-extremal subfamily is verified to `n = 7` and unexplained, with the comparability bijection refuted. The
next move is a literature read of Tomescu §2.1, not a proof — the ambient sequence turned out to be 1973
arithmetic, and this subfamily is exactly the kind of refinement that thesis is about.

**F8b — breadth taken: opened and half-closed (`VON-C-000059`).**After fourteen set-theoretic
iterations, the oldest linear-algebra task was reopened. Result:

    Von.minpoly_dvd_X_pow_of_pow_eq_zero : A ^ k = 0 → minpoly K A ∣ X ^ k
    Von.natDegree_minpoly_le_of_pow_eq_zero : A ^ k = 0 → natDegree (minpoly K A) ≤ k

and the **equality** `minpoly = X ^ (rank x + 1)` is blocked on one missing Mathlib lemma:

> a monic divisor of `X ^ n` over a field is `X ^ d`.

Searched and absent (`dvd_X_pow`, `X_pow_of_dvd`, `eq_X_pow`, *monic divisor*, across
`Mathlib/RingTheory/Polynomial` and `Mathlib/FieldTheory/Minpoly`). Three lines of induction would supply it, and it
is a **candidate upstream contribution** — the backlog's "unglamorous but bounded" description was wrong in
both halves: bounded where Mathlib helps, blocked where the statement lives.

**F9a — the divisor lemma is still the next step, with the instance proved meanwhile.** `VON-C-000059`
now carries the concrete form:

    Von.minpoly_dvd_X_pow_of_memChain : MemChain x k → rank x ≤ k → minpoly ℚ (memMatrixTC x h ℚ) ∣ X ^ (k + 1)

which costs three lines because `memMatrixTC_nilpotency_index` already gives `A^(k+1) = 0`. So the *statement* about
the membership matrix exists over `ℚ`; only its sharpening to `minpoly = X ^ (rank x + 1)` waits on

> a monic divisor of `X ^ n` over a field is `X ^ d`.

The proof is a strong induction on `n`: if `X ∣ p` strip a factor and recurse on `p/X`; otherwise `p.coeff 0 ≠ 0`
forces `q.coeff 0 = 0` in `p * q = X^(n+1)`, so strip a factor from the cofactor and recurse on `n−1`. It needs
`Polynomial.X_dvd_iff`, monicity of a left factor, and cancellation of `X` — all available; the cost is the induction
bookkeeping, not mathematics.

**F9b — decision rule, and it was applied (this iteration went to infrastructure instead).**Four iterations of
the counting line each ended in a literature block, a refuted guess, or a one-lemma Mathlib gap. The rule drawn
from that: prefer steps whose completion does not depend on an absent lemma or an unread paper.

The divisor lemma was attempted and **stopped after two API searches** rather than ground down. Position
recorded: `Polynomial.X_dvd_iff`, `Monic.of_mul_monic_left/right`, `Monic.eq_one_of_isUnit`, `natDegree_X` and
`eval_mul` are all found; the missing bridge is the constant-term identity `p.eval 0 = p.coeff 0` under whichever
name this Mathlib uses, which the induction's non-`X`-dividing case needs. Two searches did not find it and the
iteration was redirected rather than spent.

**F9d — the experiment workspace now has an audit (`Scripts/experiments-audit.py`).**All 11 scripts run,
are deterministic (byte-identical stdout across two runs), and emit valid JSON: `11/11 pass`. The instrument was
**shown to fail** on two injected breakages (a randomised script → nondeterministic; a JSON-less script → missing
artefact) with exit status 1, then 0 when clean.

Deliberately *not* in `Scripts/gate.py`: the gate must stay fast and guards the library; the audit takes minutes
and guards the experiment workspace. Two instruments, two cadences — folding the slow one in would create pressure
to weaken it, which `§13` forbids.

**F9c — DONE: the divisor lemma, and the minimal polynomial with it (`VON-C-000060`).**

    Von.eq_X_pow_of_monic_dvd_X_pow : p.Monic → p ∣ X ^ n → p = X ^ p.natDegree
    Von.minpoly_eq_X_pow : A^(k+1) = 0 → (∀ m ≤ k, A^m ≠ 0) → minpoly K A = X ^ (k+1)
    Von.minpoly_eq_X_pow_of_memChain : MemChain x k → rank x ≤ k → minpoly ℚ (memMatrixTC x h ℚ) = X ^ (k+1)

The first closes the Mathlib gap identified last iteration (coefficient-based strong induction; `nth_rewrite` for
the `n − 1` exponent; `Polynomial.Monic.of_mul_monic_left` namespaced; `IsIntegral.of_finite` for `minpoly.monic`).
The third is `minpoly = X ^ (rank x + 1)` at `k = rank x`, so **the minimal-polynomial half of `VON-P-003` §9 is
proved**, and the width/depth separation now rests on both polynomials rather than one.

`eq_X_pow_of_monic_dvd_X_pow` is a **candidate upstream contribution**(no `ZFSet`, textbook content, absent from
Mathlib).

**F9f — the spectral line is closed, and closed *downward* (`VON-C-000061`, `VON-E-015`).** asked whether
the two exponents jointly determine anything beyond `(rank, |tc|)`. They do not, and one script showed how little
that is:

| measure | value |
| --- | --- |
| sets examined | 200 000 |
| distinct spectra `(rank, width)` | **31** |
| spectra carrying several cardinalities | **29** |
| worst | `(rank 5, width 8)` shared by sets of sizes `2, 3, 4, 5, 6, 7` |

So the membership matrix's spectrum determines `(width, rank)` and **not the cardinality** — hence, since
transitivity is `width = card + 1` (`VON-C-000051`), the spectrum cannot decide transitivity either. The bridge
`set → matrix → spectrum` loses information at every step, and the invariant that does decide transitivity is
strictly finer than what the matrix carries.

This is the correct end state for the linear-algebra horizon of the original brief: the correspondence is real,
exact and lossy, and the loss is now measured rather than assumed. `VON-P-003`'s early hope that the spectrum would
be *the* informative invariant was misplaced in the direction of the loss.

**F10 — FRONTIER REVIEW (62 iterations).**State, counted mechanically from the register rather than from
memory:

| asset | measure |
| --- | --- |
| public modules | 17 |
| audited declarations | 255 |
| conjecture records | 60 — 48 proved, 9 refuted, 1 open, 1 partial, 1 corrected |
| papers | 7, all citations verified against the axiom audit |
| experiments | 12, all deterministic and artefact-checked (`Scripts/experiments-audit.py`) |
| open tasks | 5 |

**What the programme actually established**, in one line each:

* **The Ackermann dictionary**: code is the additive invariant (`+`, bitwise) and cardinality the multiplicative and
  exponential one; inclusion is bitwise, and the numeric order reflects inclusion **exactly on chains**
  (`VON-C-000046`) — which subsumes the whole ordinal story as one instance.
* **The order theory**: `tc` is not a closure operator but `transClos = tc ∖ {x}` is, unconditionally, and is a
  **reflector** onto the transitive sets (`VON-C-000048`, `000049`), rank-preserving (`000050`).
* **Transitivity separates invariants**: width `= |x| + 1` **iff** transitive (`000051`); `rank x ≤ |x| ≤ T(rank x)`
  (`000053`); the spectrum reports size versus depth (`000054`, `000060`).
* **The extremal structure is complete**: exactly one element of each rank (`000057`), count `2^C(n−1,2)` verified
  but unexplained.
* **The spectral bridge is exact and lossy**: `(charpoly, minpoly) = (width, rank)` and **nothing else** — the
  cardinality, and with it transitivity, is not recoverable from the spectrum (`000061`).
* **Nine refutations**, each of which bought a distinction: ordinals are not the characterisation, transitive sets
  are not topologies, rank profiles cannot see transitivity, `V_n` is not the extremal family, the graph bijection
  was wrong, the transfer principle has no consumer, and three obstructions I recorded turned out to be
  non-existent.

**What is genuinely open**, three items, in priority order:

1. — construct the extremal chain `∅ ⊂ ⋯ ⊂ V_{r−1}` to close `VON-C-000047`'s equality. Pure bookkeeping,
   deliberately deprioritised four times; it is the only *completeness* gap in a proved record.
2. — orbit–stabiliser via `funsEquivPerm`, and the `GL(n,q)` transfer. The oldest untouched task; the only
   route into group theory the library has.
3. — `transfer_of_transitive` still has no consumer. Two attempts failed; a third should start from a theorem
   **not yet in `Von/`**.

**What the programme has learned about itself**, and should carry forward:

* Hypotheses die cheaply: nine refutations, most from one script each. Compute the first cases before proving.
* Obstructions recorded without a search are usually false: three of mine were.
* Invert a proved identification and you get the next question (`VON-C-000061` came from `000060`).
* Test the environment a proof route needs before committing to the route (`Finset.insert`, `Finset.image`,
  `Polynomial.Monic.*` all cost cycles to discover).

**F11 — the morphism frontier, opened by killing its naive form (`VON-C-000062`, `VON-E-016`).**Everything
proved so far relates *invariants* of one object. The next frontier is the arrows. The first proposed arrow —
"a bijection `S ≃ T` induces a matrix similarity" — is **false**, and cheaply so: canonicalising membership graphs up
to relabelling gives

| closure size | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- |
| distinct graphs | 1 | 1 | **2** | **8** |

Two sets of the same size routinely have non-isomorphic graphs (`{∅,{∅}}` is a chain, `{∅,{{∅}}}` a "V"), so a
bijection of underlying sets says nothing about `∈`.

**The corrected statement, now registered:** a **rooted membership-graph isomorphism** `φ : ↥(tc x) ≃ ↥(tc y)` with
`φ x = y` and `u ∈ v ↔ φ u ∈ φ v` should give `memMatrixTC y = Pᵀ · memMatrixTC x · P` via `Matrix.reindex`.
Textbook in content; the cost is entirely in the transport through `tc x` and the `HF`/`Finset` witness plumbing —
the same class of cost that has eaten cycles at `VON-C-000051` and `VON-C-000060`.

**Why it is worth a project rather than a paragraph:** it would be the first theorem in the programme about a *map*
between objects rather than an invariant of one. The brief's composition question (`sets ↔ graphs ↔ matrices ↔
linear maps`) has been answered vertex by vertex; the arrows are where the remaining content is.

**F11c — DONE: the first morphism-level theorem (`VON-C-000063`).**

    Von.memMatrixTC_reindex : (e : tcVerts x ≃ tcVerts y) → (∀ u v, tcGraph x hx u v ↔ tcGraph y hy (e u) (e v))
                                     → memMatrixTC y hy R = Matrix.reindex e e (memMatrixTC x hx R)
    Von.memMatrixTC_reindex_of_mem : the same in terms of `∈`

Nine lines, first try, because both sides are entry-level (`adjMatrix E R = fun i j => if E i j then 1 else 0`)
and the isomorphism hypothesis is exactly what entry equality needs. The predicted risk — the `Finset`/witness
plumbing around `tcVerts` — did not materialise; the prediction was wrong in the *useful* direction.

**Why it is `reindex` and not `Pᵀ·M·P`:** the vertex sets are different *types*, so a permutation matrix between
them does not exist without first choosing the equivalence. `reindex` transports entries along `e`; the
`Pᵀ·M·P` form would presuppose the very identification that is the content.

**What it buys:** with `VON-C-000061`, the pair `(width, rank)` is now *functorial* — isomorphic membership graphs
have equal width and rank because `reindex` preserves characteristic and minimal polynomials. The invariants are
invariant for a reason instead of by coincidence.

**F12 — DONE: functoriality, and then the discovery that the arrow is vacuous (`VON-C-000064`, `VON-C-000065`).**

    Von.card_tc_eq_of_iso : (e : tcVerts x ≃ tcVerts y) → |tc x| = |tc y|
    Von.charpoly_eq_of_iso : rooted iso → charpoly (memMatrixTC y) = charpoly (memMatrixTC x)

Three results composed: the matrix bridge (`000044`), the spectral computation (`000060`), the morphism theorem
(`000063`). Width is now carried *by the map* instead of coincidentally coinciding. `rank` is excluded and the
exclusion is stated: `natDegree (minpoly) = rank x` is known only on chains (is the same gap from the other
side).

**Then the experiment reframed the whole frontier.** `VON-E-017`: canonicalise the membership graph of every set
below rank 5 — 65 536 sets, 65 536 distinct graphs, **zero collisions**. Extensionality (Mostowski) forces
isomorphic membership graphs to be equal sets, so the isomorphism arrow of `VON-C-000063` is an identity in
disguise: there is exactly one presentation per set. Structure-preserving maps, at this level, are tautological.

**F12c — distortion: measured, twice mis-proved, corrected twice.**

`δ(x,y)` = min membership edges a bijection `tc x ≃ tc y` must get wrong. `VON-E-018` (exhaustive, width ≤ 5) and
`VON-E-019` (1800 sampled pairs, widths 6–8, ranks to 6) both give **zero violations** of

    |rank x − rank y| ≤ δ(x, y)

with the constant attained (`(3,4)` pair, `δ = 1`). Two other candidates die: `δ ≥ L1(height profile)` and
`δ ≥ 2|Δrank|` (8 violations each).

**Two proof routes proposed, both wrong, both recorded:**

1. *One edge flip moves a height by ≤ 1* — false: 3000 random DAGs give jumps up to 3, and the general claim is
   unbounded (an added edge splices two chains).
2. *Chains survive with `k` broken links* — false as used: a subset of a chain's edges is a chain, but a path needs
   **consecutive** links, so deleting `k` fragments the chain into `k + 1` runs. The repair "telescope heights along
   intact links" dies at the broken link, where the height can *drop*. Only `rank x ≤ (k+1)(rank y + 1)` survives.

**What is proved**(`VON-C-000067`, `Von.height_ge_of_intact_chain`): a fully intact chain of length `r` forces
height `≥ r`. Eleven lines, and it is the `m = 0` (isomorphism) case in pure graph language.

**F12e — CLOSED BY CORRECTION: the evidence base was rank-biased (`VON-C-000069`).**

`E-018`, `E-019` and `E-020` all enumerate `x < N` by Ackermann code. The code of a rank-5 chain is `2^65536`, so any
budget below `10^6` inspects **rank ≤ 4 only** — and at equal width, rank ≤ 4 forces a rank gap of **at most 1**.
`E-020`'s own output exposed it: maximum gap `1` at every width from 5 to 8, which is impossible for real membership
graphs (a width-8 chain has rank 7). The "≈20 000 pair-tests, zero violations" of `VON-C-000066` were all in the
corner where the bound is trivially satisfied.

**Rule extracted, and it applies to every future experiment in this programme:** an experiment that enumerates by
code is an experiment about *small rank*, not about small sets. Width and rank are independent knobs only under
symbolic construction (nested `frozenset`s), which is how `VON-E-013` already worked and how `VON-E-021` now works.

**F12f — the repaired test (`VON-E-021`).**Constructing sets of *exactly* width `w` and rank `r` reaches gaps of 1,
2, 3 at widths 5–8:

| width | gap | δ | δ/gap |
| --- | --- | --- | --- |
| 5 | 1 | 4 | 4.00 |
| 6 | 1 | 4 | 4.00 |
| 7 | 2 | 8 | 4.00 |
| 7 | 1 | 4 | 4.00 |
| 8 | 3 | 12 | 4.00 |
| 8 | 2 | 8 | 4.00 |
| 8 | 1 | 4 | 4.00 |

**Zero violations** — the additive bound survives where it was never tested before, with slack of 9 at width 8. But
the ratio is *exactly* `4` in every row across four widths, which is either a universal law `δ ≥ 4|Δrank|` or an
artefact of comparing a chain against a chain padded at the top.

**F12g — ANSWERED (`VON-C-000070`, `VON-E-022`): the ratio is not universal.**

Hand-built width-8 sets with shape as the only variable:

| pair | gap | δ | δ/gap |
| --- | --- | --- | --- |
| B–D | 1 | 4 | 4.000 |
| B–C | 2 | 9 | 4.500 |
| C–D | 3 | 13 | 4.333 |

Three pairs, three ratios: `δ = 4·gap` is **false as a law**, and the constant in `VON-E-021` was an artefact of
comparing a chain against a chain padded at the top. (The build also mis-sized one intended set to width 9, so the
chain pairs were rejected by the width guard — three valid pairs settle a universality question, but the record says
which grid was actually measured.)

**And no constant above 1 exists:** `VON-E-018` has a width-5 pair with gap 1 and `δ = 1`, ratio `1.0`. Together with
ratios of 4–4.5 at width 8, the minimum ratio **grows with width**, not with shape:

| width | smallest observed δ/gap |
| --- | --- |
| 5 | 1.0 |
| 8 | 4.0 |

**F12h — ANSWERED NEGATIVELY (`VON-C-000071`, `VON-E-023`): no ratio law exists, and sets are not trees.**

The enumeration collapsed for a mathematical reason worth more than the measurement:

> **A set cannot have two equal elements.**A 5-node tree whose root has four identical leaves is not a set — it is
> the 2-node set `{{∅}}`. Membership graphs are DAGs with **pairwise non-isomorphic siblings**, not trees.

The one measurable pair, at width 8 with gap 1, gives `δ/gap = 2.0` — while `VON-E-022` gives `4.0` at the *same*
width and gap. Two values at one point kills every law of the form `δ ≥ f(width)·|Δrank|`.

**Five candidate sharpenings now dead**, in order of their deaths:

| candidate | cause of death |
| --- | --- |
| `δ ≥ 2\|Δrank\|` | 8 violations (`E-018`) |
| `δ ≥ L1(height profile)` | wrong invariant; a bijection repairs profiles cheaply |
| `δ = 4\|Δrank\|` | ratios 4.0/4.33/4.5 on equal-width pairs (`E-022`) |
| `δ ≥ 4\|Δrank\|` | width-5 pair with ratio 1.0 |
| `δ ≥ f(width)·\|Δrank\|` | 2.0 and 4.0 at identical width and gap (`E-023` vs `E-022`) |

**Final for this line: the additive bound `δ ≥ |rank x − rank y|` is the correct simple statement.**It has survived
every population tested — exhaustive small rank, sampled widths 6–8, symbolic gaps to 3, hand-built width-8 families,
and the distinct-sibling subfamily — with zero violations. The ratio is a joint function of width, gap *and* shape.
**The open work is the proof, not a better constant, and the frontier should stop generating sharpenings.**

**Methodology, recorded because it recurred three times in one series:**

| experiment | population error |
| --- | --- |
| `E-018`/`019`/`020` | enumerated by Ackermann **code**, restricting to small **rank** |
| `E-021`/`022` | one **construction**(chain vs padded chain) mistaken for a family |
| `E-023` | enumerated **trees**, which are not sets |

The pattern: *the object being enumerated was never the object under study.* Each time the output looked clean and the
conclusion was wrong for a reason invisible in it. The countermeasure that works is the one `E-013` found for
transitive sets: enumerate the mathematical object directly — topological-order construction, or nested `frozenset`s
with the no-repeated-element constraint — never a convenient proxy for it.

**F12i — the inclusion arrow, and the asymmetry it exposes (`VON-C-000072`).** `VON-C-000065` killed the
isomorphism arrow; the second arrow named there was inclusion, and it survives:

    Von.rank_le_of_subset : S ⊆ T → rank S ≤ rank T
    Von.tc_subset_insert_of_subset : S ⊆ T → tc S ⊆ insert S (tc T)
    Von.card_tc_le_succ_of_subset : S ⊆ T → |tc S| ≤ |tc T| + 1

The proof of the width bound *is* the statement: every element of `tc S` other than `S` is reachable through a member
of `S`, and members of `S` are members of `T`, hence already in `tc T` — only `S` itself can escape, which is the
`+ 1`.

**The asymmetry is the finding.**The strong arrow (isomorphism) is vacuous by extensionality and carries nothing.
The weak arrow (inclusion) is not vacuous and carries both invariants. So "the morphism frontier is empty" was wrong;
it is *one-sided*, and the interesting maps are the order-theoretic ones rather than the structure-preserving ones.

**F12j — DONE (`VON-C-000073`): the `+ 1` is removed, the bound is sharp.**

    Von.card_tc_le_of_subset : S ⊆ T → |tc S| ≤ |tc T|
    Von.rank_lt_of_reach : Reach S T → T ≠ S → rank T < rank S
    Von.eq_of_subset_of_reach : S ⊆ T → Reach S T → S = T

The mechanism is well-foundedness, as sketched — but the sketch mislocated the work: the induction belongs on `Reach`,
not on `Finset`. The `Finset` part is three lines.

**And a companion refutation nobody asked for:** proper inclusion does **not** strictly increase rank. 149 204 of the
671 508 proper pairs in `V₄` have `rank S ≥ rank T`, equality included (`S = {∅,{∅}} ⊂ T = {∅,{∅},{∅,{∅}}}`, both rank 2).

| invariant | monotone under `⊆` | strict under `⊂` |
| --- | --- | --- |
| width | yes, sharp | yes (equal width + `S ⊆ T` forces `S = T`) |
| cardinality | yes | yes |
| rank | yes | **no** |

**That table is the complete answer to "what does the inclusion arrow carry?"** — and it is the paper's thesis in one
line: **the strong arrow (isomorphism) is vacuous by extensionality; the weak arrow (inclusion) is faithful up to
rank.**

**F12k — the width failure criterion (`VON-C-000075`), and a correction of `VON-C-000073`.**

`VON-C-000074` killed the strict form (`S ⊂ T ⟹ |tc S| < |tc T|`) with 29 438 counterexamples in `V₄`. The exact
criterion is now proved:

    Von.card_eq_iff_tc_eq_insert_erase :
        S ⊆ T → (|tc S| = |tc T| ↔ tc T = insert T (tc S \ {S}))

Width is preserved exactly when `T` adds **no vertex beyond itself**. This is also a cleaner proof of the sharp bound
than the original: every element of `tc S` except `S` is already in `tc T`, `T` is not (`not_mem_tc_erase_self`), so
`|insert T (tc S \ {S})| = |tc S| ≤ |tc T|`, with equality iff the inclusion of sets is an equality.

**Both halves of the previous record needed different treatment and got it:** the inequality was proved and stands; the
strictness was *asserted* and was false. `VON-C-000074` records the over-claim verbatim, and the rule extracted is the
one this programme keeps re-deriving — **a proved non-strict inequality licenses nothing about strictness.**

**F12l — the remaining asymmetry (recycled):** what is the analogous criterion for *rank*? Rank stays fixed
across a proper inclusion in 149 204 of 671 508 pairs, so there is plenty of structure to explain; a criterion
analogous to `tc T = insert T (tc S \ {S})` should exist and has not been looked for.

**F12l — ANSWERED BY DISSOLUTION (`VON-C-000076`): there is no rank criterion, there is a hierarchy.**

 asked for a structural criterion for `rank S = rank T` under inclusion, analogous to the width criterion. It does
not exist: by monotonicity, `rank S = rank T` *is* `rank T ≤ rank S`, so the order-theoretic statement is the whole
content. What was missing was not a criterion but the **hierarchy**:

    Von.rank_eq_of_card_tc_eq : S ⊆ T → |tc S| = |tc T| → rank S = rank T

    cardinality ⟹ width ⟹ rank

Data first: **all** 29 438 width-preserving proper pairs in `V₄` preserve rank (none raises it), while **597 034**
rank-preserving pairs strictly shrink width. The proof rests on one fact worth naming — **the only element of `tc S` of
maximal rank is `S` itself**(`rank_lt_of_mem_tc_of_ne`) — so the width criterion `tc T = insert T (tc S \ {S})` forces
every member of `T` below `rank S`.

**This is the cleanest instance in the programme of a question that dissolves when the neighbouring result is proved
first.** looked like a gap and was a consequence of `VON-C-000075`.

**F12m — what the hierarchy leaves open:** whether it continues below rank (the Ackermann code,), and whether the
three implications can be sharpened to characterisations at each level.

**F12m — CLOSED: the invariant lattice is complete (`VON-C-000077`).**

 asked whether the hierarchy extends to the Ackermann code. It does, and every piece already existed
(`enc_mono`, `enc_lt_enc_of_ssubset`, `enc_injective`, `enc_mono_not_reflect`, `elems_subset_of_subset`,
`elems_card_lt_of_ssubset`, `card_tc_le_of_subset`, `rank_le_of_subset`). Assembly, not proof.

        code (complete; strictly finer than inclusion — enc_mono_not_reflect)
          │
        inclusion
         ╱ ╲
    cardinality width (incomparable: VON-C-000061)
                  │
                 rank (width ⟹ rank: VON-C-000076)

**For every pair of the four invariants it is now known whether one determines the other, with a proof or an explicit
counterexample. No question of this shape remains.**That is a closed sub-frontier, and `VON-P-008` §8.6 records it.

**F15 — the next frontier must be a different shape.**The remaining register items are: the distortion *proof*
(/, an optimisation bound — hard, twice-failed), orbit–stabiliser (, group theory — never attempted),
attainment of the extremal chain (, bookkeeping). None is a variant of the invariant question. Candidate new
sub-field, generated from what this line exposed: **the combinatorics of level counts** — how many sets have a given
height profile, and does the profile determine anything the invariants do not? `VON-C-000058` already showed the profile
does *not* determine transitivity (8 160 of 65 536), which is exactly the kind of partial information that makes an
enumerative question worth asking.

**F15 — the profile sub-field is open, and its first survey says the *method* is the obstacle (`VON-C-000078`).**

Level-count profile `(a_0, …, a_r)` = number of elements of `tc x` at each rank; a joint refinement of width and rank
(`Σ a_i = width`, `r + 1 = rank + 1`, `a_0 = 1`). Survey of all 65 536 sets in `V₅`:

1. **21 profiles cover 17 widths, and every width ≥ 9 admits exactly one.**The profile looks like a function of width —
   but only because `V₅` caps rank at 4. This is a **methodological** finding: the question is degenerate on `V_n`, and
   the sub-field needs a family where rank and width move independently. That is the *same* obstruction that killed three
   distortion experiments (`VON-C-000069`) — `V_n` and the Ackermann code both fail to provide two free knobs.
2. **19 of 21 profiles mix transitivity**; only `(1)` and `(1,1)` are pure. So the profile cannot detect transitivity
   anywhere it could plausibly work, and with `VON-C-000061` the conclusion is that **transitivity is invisible to every
   coarse invariant the programme has** — width, rank, cardinality, spectrum, profile.
3. The dominant profile at every width ≥ 6 is the **spindle** `(1,1,2,k,1)`: generic bounded-rank sets have a unique top
   and a single huge level beneath it.

**F15b — DONE, and it produced the obstruction rather than the instrument (`VON-C-000079`, `VON-E-025`).**

A direct `(rank, width)` construction now exists: level `i` = elements of rank `i`, level 0 and 1 unique, top unique
(forced), middle filled. The feasible widths per rank come out **contiguous** — rank 0..6 gives 1, 2, 3, 4–5, 5–8, 6–13,
7–22 — which is what makes it usable for stating profile questions at a chosen `(r, w)`.

**But the interval tops are not free.**Writing `a_i` for the number of elements of `tc x` of rank `i`:

    a_0 = a_1 = 1, a_r = 1 (r = rank x), a_i ≤ (2^{a_{i−1}} − 1) · 2^{a_0 + … + a_{i−2}}

which gives level-size bounds `1, 1, 2, 12, 65520, …` and **maximum widths `1, 2, 3, 5, 17`** at ranks 0–4. So a rank-3
set has width **at most 5** and a rank-4 set at most 17: **there are no two independent knobs.**The construction is
maximal at rank ≤ 3 and submaximal from rank 4 (8 against a bound of 17); the Fibonacci-looking frontier
`1,2,3,5,8,13,22` is a curve of this construction, *not* a law.

**That single recursion retro-explains three independent failures:**

| failure | explanation |
| --- | --- |
| `V₅` profile degeneracy (`VON-C-000078`) | rank ≤ 4 caps width at 17, so the profile is nearly determined |
| distortion only ever reached gap 1 (`VON-C-000069`) | at equal width and low rank, ranks are forced adjacent |
| padding was the only way to widen a shallow set (`VON-E-021`) | rank-3 sets simply cannot be wide |

It is also the level-count face of the tower bound `card ≤ T(rank)` (`VON-C-000053`) — the same fact from the other side,
which is the strongest sign that the recursion is intrinsic rather than an artefact.

**F15c — re-run the profile survey inside the wedge:** one set per feasible `(r, w)` plus middle-level *shape*
variants, with the question restated as "does the middle-level shape determine anything `(r, w)` does not?" Any profile
experiment that varies width at fixed low rank is now known in advance to be measuring the recursion.

**F15d — the profile's endpoints are now theorems (`VON-C-000080`).**

    Von.rank_eq_zero_iff : rank x = 0 ↔ x = ∅
    Von.rank_eq_one_iff : rank x = 1 ↔ x = {∅}
    Von.eq_root_of_mem_tc_of_rank_eq : v ∈ tc S → rank v = rank S → v = S

So `a_0 = a_1 = a_r = 1` in **every** level-count profile — which turns `VON-C-000079`'s feasibility recursion from an
assumption into a theorem:

    a_0 = 1, a_1 ∈ {0,1}, a_r = 1, a_i ≤ (2^{a_{i−1}} − 1) · 2^{a_0+…+a_{i−2}}

Mathlib had neither `rank_eq_zero` nor `rank_eq_one`; both are new. `rank_eq_one_iff` cost a probe — the lemma
`lt_one_iff` is not exported for ordinals, but `simp` reduces `a < 1` to `a = 0` on its own, which is the version that
works.

**This is the first piece of the profile sub-field that is mathematics rather than measurement**, and it is precisely
what explains why the first survey (`VON-C-000078`) found so little freedom: the endpoints are fixed and the interior is
tower-bounded.

**F15e — the question is now well-posed:** with `(r, w)` pinned and the endpoints pinned, the only free data in
a profile is the interior `(a_2, …, a_{r−1})`. Does the interior determine anything `(r, w)` does not? Before this record
that question could not even be stated, because the endpoints might have varied.

**F15e — the interior is free but bounded, and linear algebra cannot see it (`VON-C-000081`, `VON-E-026`).**

Realisable interiors at fixed `(rank, width)`:

| rank | widths → count of realisable interiors |
| --- | --- |
| 3 | 4–5 : 1, 1 (one interior level ⇒ forced) |
| 4 | 5–11 : 1, 2, 2, 2, 1, 1, 1 (`a_2 ≤ 2`, so freedom peaks then collapses) |
| 5 | 6–12 : 1, 3, 5, 7, 8, 9, 10 (two interior levels ⇒ trades available) |

**The sharp negative, and it is a one-line composition:** `charpoly = X^width` depends on width alone, so **two sets of
equal width have identical characteristic polynomials regardless of interior**. The whole spectral apparatus of the
programme is blind to the profile's interior. Hence whatever the interior means must appear in *combinatorial*
invariants — transitivity, edge counts — never in the spectrum. This is also `VON-C-000061` seen from a new angle: the
spectrum sees `width` and (through the minpoly gap) at best `rank`, which is exactly the pair that pins the endpoints and
nothing more.

**Charter for the sub-field, as recorded:** the interior is where the remaining content of a hereditarily finite set
lives as far as these invariants go, and combinatorics is its only possible audience.

**F15f — the open question inside the wedge:** at rank 5 / width 12, with ten distinct interiors, does the
interior determine transitivity? Or the edge count `Σ_v |v|`, which the matrix can see (sum of entries) but the spectrum
cannot?

**F15f — the refinement ladder, with one rung filled and one gap named (`VON-C-000082`, `VON-E-027`).**

Enumerating **every** set at small `(rank, width)` and grouping by interior shows that the interior does not fix the edge
count: at `(5, 8)` with interior `(1,2,2)`, 2 640 sets span edge counts 9 through 19. So

    (rank, width) ≺ profile ≺ edge count ≺ the set

with each `≺` strict and measured, not assumed. This is the first non-trivial level structure the sub-field has produced.

**And transitivity sits in exactly one profile:** a transitive set has `tc x = x` and `rank x = |x|`, so
`|tc x| = rank x + 1` (`VON-C-000051`), hence every level count is exactly 1. Every profile with an interior entry > 1 is
automatically non-transitive — which is why the 5 500-odd enumerated sets contain none. **The converse fails**: the
all-ones profile mixes (`VON-C-000078`). So transitivity has a clean necessary condition in profile language and no
sufficient one. Recorded explicitly as a **re-derivation** of `VON-C-000051`/`000053`, not as a new fact — the sub-field's
first contribution must not be an old theorem in new clothes.

**F15g — the next rung:** is the edge count `Σ_v |v|` monotone under inclusion? Nothing in the library says so,
and it is the one rung of the ladder with no entry at all. Also open: whether *any* finite invariant decides transitivity,
given that rank, width, cardinality, spectrum and profile all fail (`VON-C-000061`, `VON-C-000078`).

**Phase status of the sub-field:** three iterations have produced a construction, proved endpoints, a measured freedom
range and a strict refinement ladder. That is a coherent first phase — the infrastructure to ask real questions, and no
pretence that the ladder is complete.

**F15g — the profile sub-field is published (`VON-P-009`).**Nine sections consolidating `VON-C-000078`–`000082` and
`VON-E-024`–`027`: the endpoint theorems, the two-knob obstruction with its max-width sequence `1, 2, 3, 5, 17`, the
interior's freedom counts and its proven invisibility to the spectrum, the refinement ladder, and the transitivity
criterion (all-ones profile necessary, not sufficient). §7 lists the limitations plainly — everything measured sits at
rank ≤ 5 — and §8 states the prior art: level sequences are classical in poset theory, the profile is one, and the
report's content is what is true of it for *membership* graphs, where extensionality forces the recursion. A literature
search on the specific question is owed, as `VON-C-000068` was owed and paid for the distortion series.

**The three-record arc this report consolidates, in one line each:**

| record | what it settled |
| --- | --- |
| `VON-C-000079` | the two knobs are never independent — one recursion with max widths `1, 2, 3, 5, 17` |
| `VON-C-000080` | the endpoints are theorems (`a_0 = a_1 = a_r = 1`), no longer conventions |
| `VON-C-000081`/`000082` | the interior is free but bounded, invisible to the spectrum, and strictly coarser than the edge count |

**F15h — the last rung, and the honest state of its proof:** edge-count monotonicity has a clean argument
(`E(S) = |S| + Σ_{tc S ∖ {S}} |v| ≤ |T| + Σ_{tc T} |v| = E(T)`, from `tc S ∖ {S} ⊆ tc T` and `|S| ≤ |T|`) that has not
been formalised. The obstacle is `Finset` bookkeeping, not mathematics: "the members of `v` computed inside two different
closures agree" needs a `HF`-of-closure-element lemma that the library does not yet have (`ZFSet.HF.of_mem_tc`), which is
the natural first step and is one `Reach` induction.

**F15h — the ladder's blocker removed, not the rung climbed (`VON-C-000083`).**

    ZFSet.HF.of_mem_tc : HF x → v ∈ tc x → HF v
    ZFSet.edgeCount : (x : ZFSet) → HF x → ℕ -- Σ_{v ∈ tc x} |v|

`of_mem_tc` is one `Reach` induction and cost **three** failed attempts, all for one Lean reason: the induction motive kept
capturing the membership hypothesis, so the IH arrived as a *function* (`w ∈ tc x → HF w`) instead of a fact. The fix is
`clear hv` after introducing `hr : Reach x v` separately. **General pattern, not a fact about sets** — it will recur
wherever a `Prop` hypothesis is in scope while inducing on the structure that witnesses it.

`edgeCount` sums over `(tc x).attach`, the same `Finset.attach` device `VON-C-000047` introduced, for the same reason:
the subtype carries each vertex's proof. The `∑ v in s, f` notation does not parse inside a `def` here; the explicit
`Finset.sum` form is used.

**Monotonicity has a four-step plan with no mathematically open step** — `sum_erase_add`; `tc S ∖ {S} ⊆ tc T ∖ {T}`
(via the no-cycle argument); term agreement from `mem_elems`; and `sum_le_sum_of_subset_of_nonneg` with `|S| ≤ |T|`. It
is recorded rather than rushed because the remaining work is `Finset` plumbing, and this programme's record on `Finset`
plumbing is that it costs more iterations than it looks like (`VON-C-000051`, `VON-C-000060`, and the three attempts in
this very record).

**F15i — two questions, one after the other:** prove `edgeCount_mono` (plumbing only), and then decide whether
the ladder has a rung *between* profile and edge count — the edge count is one candidate, not obviously the only one.

**F13 — the series is published (`VON-P-008`).**Nine sections consolidating `VON-C-000062`–`000067` and
`VON-E-016`–`019`: the naive arrow and its counting refutation, the `reindex` morphism theorem, functoriality of
width and characteristic polynomial, the extensionality result that makes the arrow vacuous, the distortion
measurements with three candidate bounds decided, and both falsified proof routes. §10 states novelty honestly:
**`δ` is graph edit distance**(Bunke 1997) restricted to vertex permutations, §5 is Mostowski collapse plus one
consequence, §3 is permutation similarity at a type boundary. Nothing is claimed as new until the literature is
searched — .

**The methodological finding of the series, which is worth more than any single theorem:**Lean falsified both
proof routes I invented for the distortion bound, and each was wrong differently — one assumed local stability of an
invariant that is globally unstable, the other assumed a path survives partial deletion when only an edge set does.
Both errors are the kind that survive a prose proof. Recording them in the register (rather than deleting the
attempts) is what makes the next attempt cheap.

**F3c — two bounded follow-ups.**(i) State the minimal-polynomial half in `minpoly` form over `ℚ`; Mathlib has
no general "nilpotent ⟹ minpoly = X ^ k", so this is unglamorous but bounded. (ii) The coefficient of
`X ^ (size − 2)` should be a symmetric function of the graph — one experiment before any proof, following the
"refute first" rule.

**F3d — the frontier is thinning.**Looking at the register: 44 records, 2 open tasks, and both are bounded
follow-ups rather than open directions. The mission is explicit that an empty register is a signal to plan, not
to stop (§7, §20). Before the tasks run out, the next frontier-discovery investigation should draw on what the
programme now has that it did not have at the start: an exact rank/height identification, a category of function
graphs, a spectral reading of the matrix, and — importantly — *two* refutations saying the closure structure is
not captured by scalar invariants. The unexplored neighbour with the strongest claim is **order theory**: the
programme keeps proving order-like statements (subset ↔ bitwise, ordinals ↔ `≤`, rooted iso ↔ collapse equality)
without ever formalising the partial orders they generate.

**F3b — the spectral question (next, from `VON-P-003` §9).**The one genuinely open direction in the
nilpotency paper: is the characteristic polynomial of the membership matrix always `X ^ n` times a polynomial
with nonzero constant term, with `n = height = rank`? A single vertex with two children suggests the exponent
is right but the residual factor is not trivial. Tractable experimentally first (small cases, `VON-E-007`),
then either a proof or a counterexample. This is the natural way back into linear algebra, which the
programme's horizon list names and which has been untouched since `VON-P-003`.

**F3a — give the width results a home (next).**They are graph theorems stranded in arithmetic papers: the
sharp bound `|tc x| ≤ 1 + T (rank x)` (attained at every rank), the independence refutations
(`VON-C-000039`, `000041`), and `height = rank`. Candidates: extend `VON-P-003` (whose subject is the
graph ↔ matrix hop) into a paper on the canonical membership graph, or write a focused note on width. Decide
by asking whether the material is *about* nilpotency (extend) or about width (new note) — it is about width,
so a note.

**F2z — repair the papers (next).** `VON-P-002` and `VON-P-003` both present the sandwich as if its upper side
were informative about the code. They need the chain above, and `VON-P-002`'s additive/multiplicative table
needs a note that the width bounds are graph results. This is a publication-integrity task, not a
research one, and it comes before any further width work.

**F2y — two different maxima (next).**Width and code have *different* maximisers at fixed rank: width is
maximised broadly (many sets, `V_r` among them), while the code at rank `r` is maximised by `T (r+1) − 1`
alone. So `A x < T(1 + T r)` being attained is a separate question from `M(r)` being attained, and the
sandwich couples the two quantities. Recording the distinction to prevent conflating the extrema.

**F2x — maximise width at fixed rank (next).**The bound `|tc x| ≤ T(r+1)` is loose; the true maximum at fixed
rank is open. Candidates: `x = V_r` (transitive, `|tc| = T r`) versus sets containing a near-maximal rank
`(r−1)` element. Data says the maximum grows far slower than `T(r+1)`; determining it would sharpen the upper
side of the sandwich into something usable, and it is a purely combinatorial question about level structure.

**F2w — the defect invariant (next).** `|tc x| = 1 + |⋃_{y∈x} tc y|` is immediate, so the content is the
shortfall of the union from the sum: `defect x := ∑_{y∈x}|tc y| − |⋃_{y∈x} tc y|`. Codes 5 and 12 have
different defects at the same `(rank, card)`. The questions: is `defect` determined by
`(rank, card, |tc|)`? Is it monotone along the sandwich? Is it what the code's upper bound actually tracks?
Drafted in `VON-C-000039`'s successor section, not attempted.

**F2v — level sizes and width (next).**Two quantitative successors. (i) `|{x : rank x = k}| = T (k+1) − T k`
from the counting theorem, which by `height_eq_rank` doubles as the count of canonical graphs of height exactly
`k`. (ii) Is the *width* `|tc x|` determined by `(rank x, card x)`? The sandwich `T (rank x) ≤ A x < T (|tc x|)`
separates rank from size, but says nothing about whether cardinality constrains width.

**F2s — where divisibility really lives (next).** `Aut S` *is* a genuine group and acts on `elems S`; through
`funsEquivPerm` the action can be transported to `Equiv.Perm ↥(elems S)`, and orbit–stabiliser then gives
divisibility statements about *orbits* rather than about `funs`. That is the honest home for a Lagrange-style
result. Secondary: the linear-algebra transfer — the analogue of `card_aut` for `GL(n, q)` is a product
formula, not a divisibility, and `|GL(n,q)| ≤ q^{n²}` is the inclusion that does survive.

**F2h — the graph enumeration, stated (next, task).**The counting theorem is proved for
hereditarily finite *sets*; the same cardinality transported across the Mostowski bridge
(`VON-C-000003`: rooted extensional accessible acyclic graphs up to rooted isomorphism are exactly the
hereditarily finite sets) gives: exactly `T r` such graphs of height below `r`, up to rooted isomorphism. The
transport is not yet formalized — it requires packaging the collapse as a bijection on isomorphism classes,
which `Von.rootedIso_iff_collapse_eq` almost provides. This is the natural continuation and the first
*graph-theoretic* enumeration result the programme would have.

**F2i — ~~weighted finite sets~~(DONE, `VON-C-000025`).**Inclusion–exclusion holds for an *arbitrary*
weight on a hereditarily finite set (`Von.sum_elems_union_add_inter`), and the dictionary's union row is now
hypothesis-free: `A (S ∪ T) + A (S ∩ T) = A S + A T` (`Von.enc_union_add_inter`). This removes the
disjointness assumption that `VON-P-002` had recorded as an unformalized caveat, and it opens Horizon IV
(vectors / weighted finite sets) at its most basic level: a finite measure on a material set is additive and
satisfies inclusion–exclusion. Natural next step from here: carry a weight taking values in a *semiring*
rather than `ℕ`, so that multiplicities and matrix-like weights become available.

**F3 — ~~Rooted-isomorphism form of Mostowski~~(DONE, settled item 9).**

**F4 — ~~Relations and functions as bipartite graphs~~(DONE, settled item 10).**The remaining
work in this direction is the *weighted* version (Horizon V): the same double counting over a
semiring gives `1ᵀ M 1 = 1ᵀ Mᵀ 1`, which is where matrix multiplication as path aggregation starts.

**F6 — resolved.** `VON-C-000008` is proved (settled item 12), with the hypothesis
`1 ≤ Fintype.card α` that the empty type forces. Two facts came out of it that outlive the
conjecture: `Von.exists_chain_height` (every height is realised by a chain — the general form of
`Von.memChain_height`) and `Von.height_lt_card` (no vertex of a finite strict order is taller than the
vertex count). The obvious next question is the *converse* direction of F1's lower bound: now that
`height < card` is available for any strict order, does `rank x + 1` also follow from the `card` form
without the `CharZero` argument? It should, because the two bounds now meet.

**F5 — Hereditarily finite sets through `Finsets`.**Mathlib has a stub computable ZFA model
(`Mathlib/SetTheory/Lists.lean`, `Finsets α = Lists α / Equiv`, only `DecidableEq` proved). A
bridge `Finsets α ≃ {x // ZFSet.HF x}` for `α = Empty` would give computable HF sets *and*
connect two of Mathlib's set universes; it also unlocks executable experiments on genuine
hereditarily finite objects rather than on codes.

## Explicitly not on the frontier

* Reproducing Mathlib's `Finset.equivBitIndices` (already there).
* Re-deriving the von Neumann hierarchy (`ZFSet.vonNeumann` exists).
* "Graph rewriting" and coalgebra horizons (VII): no foundation yet, and no candidate theorem
  with a plausible cross-disciplinary transfer.