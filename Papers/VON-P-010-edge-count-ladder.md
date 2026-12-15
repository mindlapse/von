# VON-P-010 — The edge-count ladder: bounds, extremality, and the two numeral systems

*Formalization report. Every statement below is a proved theorem of `Von` unless the row says otherwise; the declaration
name is given in each case. No novelty is claimed for any mathematical statement — see §8.*

## 1. What this is about

Take a hereditarily finite set `x`, and look at its **membership graph**: vertices `tc x`, an edge `v → u` whenever
`u ∈ v`. The **edge count**

    E(x) = Σ_{v ∈ tc x} |v| (`ZFSet.edgeCount`)

counts those edges; `|tc x|` counts the vertices, which the programme calls the **width**. This report studies the pair
`(E, width)`: the exact bounds relating them, which sets attain the bounds, and what the three representations of such a
set — graph, order (rank), arithmetic (Ackermann code) — say about it.

The graph-theoretic translation is immediate: `E` is the number of edges of the membership graph and `width` its order.
A connected graph on `n` vertices has at least `n − 1` edges; the closure graph is connected by construction. That gives
the lower bound of §3, whose equality case turns out to classify a classical sequence.

## 2. First: `E` is a total popcount

    Von.edgeCount_eq_sum_bitIndices : E(x) = Σ_{v ∈ tc x} popcount (A v)

where `A` is the Ackermann code (`enc`) and `popcount n` is `n.bitIndices.length`. This is `Von.card_eq_bitIndices_length`
applied termwise: **cardinality is popcount**, so the sum of cardinalities over the closure is the total number of set bits
in the codes of its elements. The identification is one rewrite, and its value is that it relocates a question: a bound on
`E` is a bound on a total popcount, not on graph structure.

**What `E` is, in the standard vocabulary.** `E(x)` is the **arc count of the extensional acyclic digraph** of `x` (its
membership digraph), and counting hereditarily finite sets by that parameter is not new: it is a thesis chapter (A. I.
Tomescu, *Sets as Graphs*, Udine 2011, §2.1.2, "counting … by sources, vertices of maximum rank, or arcs"). This report
therefore studies a known invariant; `VON-L-004` records the audit and the claims it removes.

A companion:

    Von.edgeCount_eq_zero_iff : E(x) = 0 ↔ x = ∅

## 3. The spanning-tree bound, and why it needs no graph theory

*In the standard vocabulary this section is one sentence:* the comparability graph of a poset on `n` elements has at least
`n − 1` edges (a connected graph on `n` vertices) and at most `C(n,2)`. What follows is the set-theoretic proof that a
formalisation needs, not a new mathematical fact.

    Von.card_tc_le_edgeCount_succ : width ≤ E + 1

Every nonempty set has a member, so each nonempty vertex contributes at least `1`; `∅` is the only set with no members, so
at most one term of the sum is `0`. Hence `E ≥ width − 1`. **The proof uses no graph theory** — no spanning tree, no
connectivity lemma, only that `∅` is unique.

Two sharpenings follow by the same counting split:

    Von.card_tc_le_edgeCount_of_two_le_card : 2 ≤ |x| → width ≤ E
    Von.card_tc_le_edgeCount_of_two_le_card_mem : v ∈ tc x → 2 ≤ |v| → width ≤ E

The second says the root is not special: *any* vertex with two members makes the bound strict. That observation is what
makes §4 short.

## 4. The extremal sets are the iterated singletons

    Von.edgeCount_eq_iff_forall_singleton :
        E = width − 1 ↔ ∀ v ∈ tc x, v = ∅ ∨ ∃ w, v = {w}

    Von.exists_chain_of_edgeCount_eq : E = width − 1 → ∃ r, x = chain r
    Von.edgeCount_chain : E(chain r) = width(chain r) − 1
    Von.edgeCount_eq_iff_exists_chain :
        E = width − 1 ↔ ∃ r, x = Von.chain r

where `Von.chain` is the family `chain 0 = ∅`, `chain (r+1) = {chain r}` — the **Zermelo numerals**(§8). Two supporting
facts: `Von.tc_singleton_eq : tc {w} = insert {w} (tc w)` (an equation between Finsets — `tc` is a vertex set), and
`Von.edgeCount_eq_of_forall_singleton` for the converse direction.

So: **a set's membership graph is a tree exactly when the set is a Zermelo numeral.**Extremality is also hereditary:
`Von.edgeCount_eq_of_mem_tc : E(x) = width(x) − 1 → ∀ v ∈ tc x, E(v) = width(v) − 1`.

## 5. The ladder rung is monotone, and the bound has another side

For `E` to deserve a place in the invariant ladder `(rank, width) ≺ profile ≺ edge count ≺ the set` it must be monotone:

    Von.edgeCount_mono : S ⊆ T → E(S) ≤ E(T)

Note `tc S` is *not* contained in `tc T` (the root `S` need not be reachable from `T`); what holds is
`tc S ∖ {S} ⊆ tc T ∖ {T}` together with `|S| ≤ |T|`, and `T ∉ tc S` is an ordinal rank contradiction.

The upper side uses that a vertex's members lie in the closure and no set is a member of itself:

    Von.card_elems_le_card_tc_sub_one : v ∈ tc x → |v| ≤ width − 1
    Von.edgeCount_le_card_mul : E ≤ width · (width − 1)

So `width − 1 ≤ E ≤ width·(width − 1)`, with the lower end attained exactly by the Zermelo numerals. The **sharp** upper
bound is now proved, as the *exact* form

    Von.two_mul_edgeCount_le : 2·E ≤ width·(width − 1) i.e. E ≤ C(width, 2)

by counting three pairwise-disjoint subsets of `tc x × tc x`: the membership pairs (`E` of them), their transposes (`E`),
and the diagonal (`width`), so `2E + width ≤ width²`. Rank antisymmetry — no set is a member of itself, and two sets cannot
be members of each other — is the only set-theoretic input. It required two double-counting lemmas Mathlib lacks
(`Finset.card_sigma'`, `Finset.sum_card_filter_eq_card_filter_product`, both now in `Von/Combinatorics` and offered
upstream).

Finally, on the extremal family both quantities are explicit: `card (tc (chain r)) = r + 1`
(`Von.card_tc_chain`) and `E(chain r) = r` (`Von.edgeCount_chain_eq_rank`) — **the edge count of the `r`-th chain is its
rank.**

## 6. What the three bridges agree on

The extremal family is recognisable in every representation at once:

    Von.extremal_recognised :
        E = width − 1 → ∃ r, x = chain r ∧ rank x = r ∧ enc x = EncTower r
    Von.eq_of_extremal_same_rank :
        two extremal sets of equal rank are equal

The rank clause is `Von.chain_rank`, the code clause is `Von.chain_enc` — both already in `Von/SetTheory/RankTower`. So a
set singled out by the *graph* invariant is, with the same index `r`, the element of rank `r` and has Ackermann code
`2↑↑…`. Exactly one extremal set per rank.

**The third representation is now available quantitatively.** `E` is also a function of the Ackermann code alone, and the two
counts are the same:

    Von.edgeSum_enc : edgeSum (enc x hx) = ZFSet.edgeCount x hx

where `edgeSum t = Σ_{v ∈ closure t} |kids v|` is the edge count of the *interned tree* `t` (`Von/GraphTheory/EdgeCountTransport`).
So every inequality in this paper has a code-side form, and `E` can be computed by a recursion on the number rather than by a sum
over a closure of sets. The bridge's two halves are `Von.kids_enc : kids (enc x hx) = codes hx` (`VON-C-000374`) and this transport
(`VON-C-000375`).

## 7. The two classical numerals are the two extreme set graphs

`VON-E-032` measures, for `n ≤ 5`:

| family | graph | `E` | status |
|---|---|---|---|
| Zermelo `n+1 = {n}` (`chain`) | path | `width − 1` (minimum) | **proved**(`Von.edgeCount_chain`) |
| von Neumann `n = {0,…,n−1}` | complete graph | `C(width,2)` (maximum) | **proved, and characterising**(`Von.two_mul_edgeCount_vNum_eq` for attainment; `Von.two_mul_edgeCount_eq_iff` for the converse: *only* these attain it) |

i.e. the two classical encodings of the natural numbers are the two extreme membership graphs — the path and the clique.
Both halves are now theorems, and — as §7.1 shows — both are **characterisations**, not merely attainments. The von Neumann side runs on `Von.vNum` (`vNum 0 = ∅`, `vNum (n+1) = insert (vNum n) (vNum n)`),
its membership characterisation (`v ∈ vNum n ↔ ∃ j < n, v = vNum j`), the closure recursion
`tc (vNum (n+1)) = insert (vNum (n+1)) (tc (vNum n))`, and `2·E(vNum n) = n(n+1) = width(width−1)`
(`VON-C-000109`). The only non-membership fact needed — `vNum (n+1) ∉ tc (vNum n)` — comes from **rank**, not from a rank
formula.

### 7.1 Attaining the maximum is exactly being a von Neumann numeral

§7 gives attainment, not characterisation. The characterisation is now a theorem:

    Von.two_mul_edgeCount_eq_iff :
      2 · E(x) = width(width − 1) ↔ ∃ n, x = vNum n

So the clique is not merely one extremal graph among others: **it is the only one**, and the encoding of `ℕ` that produces
it is unique up to nothing — `Von.vNum_injective` says the index is recoverable from the set, and
`Von.exists_vNum_unique` says so as an `∃!`.

The proof is worth stating because it needed no new counting. `Von.comparable_of_extremal` (§5's packing lemma) converts
`2E = width(width−1)` into *comparability of the closure under `∈`*. Then, by rank induction:

* `Von.vertex_transitive_of_comparable` — comparability plus `rank` makes every vertex a **transitive set**: if `v ∈ z` were
  the case instead of `z ∈ v`, one would have `rank v < rank z < rank y < rank v`;
* `Von.mem_iff_rank_lt_of_comparable` — hence a vertex's members are exactly the closure elements of *smaller rank*, so a
  totally comparable closure has **one vertex per rank**;
* the indices of a vertex's members form a finite downward-closed subset of `ℕ` — downward closure *is* transitivity — which
  is an initial segment (`Finset.eq_range_of_downwardClosed`, `VON-C-000113`);
* so `v = {vNum i : i < width v} = vNum (width v)`, and `x` is the numeral of its own width.

**The global inequality, corrected (iteration 115).**An earlier version of this section said that `2E ≤ width(width−1)`
for an *arbitrary* set was "still not proved". That was wrong: it is `Von.two_mul_edgeCount_le`, and the binomial
form `E ≤ C(width,2)` is `Von.edgeCount_le_choose`. With §7.1 the `E`-programme is closed as a *statement*:

    Von.edgeCount_squeeze : width − 1 ≤ E(x) ≤ C(width, 2) for every hereditarily finite x
    Von.edgeCount_extrema : E = width − 1 ⟺ x = chain r
                             E = C(width,2) ⟺ x = vNum n

The error is itself the interesting part, and is recorded rather than removed: see §3(a) below.

### 7.2 What the maximum *means*: `E` counts comparable pairs

§7.1 characterises the top of the ladder. §3.5's bounds say where the ladder's ends are. Neither says what `E` measures.
It is now exact:

    Von.card_memPairs : #{(u,v) : u, v ∈ tc x, u ∈ v} = E(x)
    Von.card_incomparablePairs : #incomparable + 2E + width = width²
    Von.card_incomparable_eq : #incomparable = 2 · (C(width,2) − E)

The closure's ordered pairs split four ways — `u ∈ v`, `v ∈ u`, `u = v`, incomparable — and since `∈` is asymmetric (rank),
the first two classes are disjoint and each has exactly `E` elements. Hence the deficit is half the incomparable count:

> **`C(width,2) − E(x)` is the number of incomparable pairs of the closure, counted once.**

The extremal characterisation of §7.1 is therefore not an isolated fact: `2E = width(width−1)` is exactly
`#incomparable = 0`, i.e. total comparability — which is how §5's packing lemma was found in the first place. `VON-E-033`
checks both forms on all 65,536 sets below rank 5 (0 violations) and finds `#incomparable = 0` at exactly one set per width 1–5.

**A formalization note worth recording.**These statements would not elaborate in a `module` file at all: filtering the
closure by `∈` needs `DecidablePred`, which is only classical, and neither `open Classical` nor
`attribute [local instance] Classical.propDecidable` reaches statement positions there. The fix was to name the filtered
products as `noncomputable def`s — `memPairs`, `incomparablePairs` — which is the same "name the construction" discipline
that turned §5's inequality into an equality, now applied to make a statement type-check.

### 7.3 The level profile sharpens the bound, and where it stops

`∈` strictly decreases rank, so **vertices of equal rank are never comparable**. Every same-rank pair is incomparable, and
`#incomparable = 2(C(width,2) − E)` (§7.2) gives

    Von.two_mul_edgeCount_add_sameRank_le : 2E + #sameRankPairs ≤ width(height−1)
    Von.edgeCount_lt_choose_of_sameRank : #sameRankPairs > 0 → E < C(width,2)

i.e. `E` plus *half* the same-rank pair count is at most the clique bound, so **the clique is never attained when any level
carries two vertices**(§7.1's conclusion, reached here from the level profile alone rather than by rank induction).

**The converses fail, and the experiment says so.** `VON-E-034` checks all 65,536 sets below rank 5: the bound and the
sufficiency direction hold (0 violations), but **71 sets have all-singleton levels and are still not cliques** — the smallest
has width 3, `E = 2` against a clique of 3, with levels `{0,1,2}`. Incomparability also occurs *across* ranks: `∅` and
`{{∅}}` are unrelated by `∈`. So the level profile is a necessary condition on attainability, not a sufficient one.

This is the experimental workspace doing the job it is for: the first version of `VON-E-034` tested the biconditional
`E < C(width,2) ⟺ #sameRankPairs > 0` — a claim I had not proved — and reported 71 violations, which is how the false
converse was caught before it could reach this paper.

### 7.4 The defect splits into a forced part and a structural part

`§7.3` showed the level profile forces incomparability. It does not exhaust it. Define

    crossNonEdges x h := { (u,v) : (rank u < rank v ∧ u ∉ v) ∨ (rank v < rank u ∧ v ∉ u) }

Then (`Von.incomparablePairs_eq_union`, `Von.disjoint_sameRank_crossNonEdges`, `Von.card_incomparable_split`):

    incomparablePairs = sameRankPairs ⊔ crossNonEdges
    C(width,2) − E = ½·#sameRankPairs + ½·#crossNonEdges

and for `rank u < rank v` the pair is incomparable **exactly** when `u ∉ v`, since `v ∈ u` is impossible by rank. So the
clique defect decomposes into

* a part **forced by the level profile** — same-rank pairs, unavoidable without changing the ranks;
* a part that is **genuine structural content** — non-membership across ranks.

`VON-E-035` verifies both identities on all 65,536 sets below rank 5 (0 violations). With the profile restricted to one
vertex per level (76 sets), the cross count takes every even value from 0 to 12 — 5 sets at 0 (the numerals), then 10, 18,
21, 15, 6, 1 at 2, 4, 6, 8, 10, 12. Realisability is therefore a family of counts, not a single number, which is why §10
lists classification as the open question rather than counting.

**Summary of the three levels.** §7.2 identifies `E` as a comparable-pair count; §7.3 bounds it by the profile; §7.4 splits the
remaining defect. The characterisation `E = C(width,2) ⟺ x = vNum n` is the case where both summands vanish.

### 7.5 What the defect can and cannot be

The cross count of §7.4 is subject to one hard parity constraint:

    Von.even_card_crossNonEdges : 2 ∣ #crossNonEdges

`crossNonEdges` is closed under coordinate swap, which has no fixed point there (the two ranks are strictly ordered and swap
reverses them), so the set splits into two equal halves, cut by `rank p.1 < rank p.2`. The parity is a consequence of the
linear order on ranks — no encoding injectivity is needed.

Beyond parity, the *values* attained are measured but not explained. Grouping all 65,536 sets below rank 5 by level profile
(`VON-E-036`) gives 21 profiles, and:

* no profile realises an odd cross count (as the theorem requires);
* every profile realises a **contiguous run** `{min, min+2, …, max}` — no exceptions among the 21;
* the widest profile `(1,1,2,5,1)` realises `10, 12, …, 34`.

So the realisable counts for a fixed profile appear to form an interval of even numbers. This is stated as a conjecture in
§10 and not as a theorem: realisability of a given count is an existence question about hereditarily finite sets, and no
construction is known. §7.2–§7.5 thus end at a clean boundary — the *count* of the defect is fully decomposed and
characterised, and the *classification* of its realisable values is an open, sharply posed question.

### 7.5 Where the defect lives, and why its halves are even

The split of §7.4 partitions the defect into same-rank pairs and cross-non-edges. Both halves are **even in number**, and the
reason is the same for both:

    a set invariant under a fixed-point-free involution has even cardinality
    (`Finset.even_card_of_involution` — verified.)

Swapping coordinates preserves both `sameRankPairs` and `crossNonEdges` (the defining disjunction of the latter is symmetric in
its two arms), and neither set contains a fixed point — a fixed point would force `rank u < rank u` for a cross-non-edge, and
is excluded outright by `p.1 ≠ p.2` for a same-rank pair. Hence `2 ∣ #sameRank` and `2 ∣ #crossNon`
(`Von.even_card_sameRankPairs`, `Von.even_card_crossNonEdges`).

This is worth stating because it explains an experimental observation that could otherwise be mistaken for a pattern.
`VON-E-035` computed the cross counts of every set of width 6 and found only `0, 2, 4, 6, 8, 10, 12`: no odd value appears. The
parity is not an accident of small cases; it is forced, and the general lemma that forces it is applicable to any symmetric
off-diagonal relation on a finite set, not merely to this one.

What the parity does **not** explain is the *interval*: whether every even value between the extremes is actually attained for a
fixed level profile. That question is open, and it is now sharp — the parity constraint is no longer part of it.

## 8. Prior art, stated plainly

* **The sets–graphs bridge is a published programme.**E. G. Omodeo, A. Policriti, A. I. Tomescu, *On Sets and Graphs:
  Perspectives on Logic and Combinatorics* (Springer, 2017) studies membership graphs as its principal object, including
  the undirected graphs underlying sets; see also Omodeo–Piazza–Policriti–Tomescu on membership graphs, and L. Kirby,
  *Ordinal operations on graph representations of sets* (2012) and *Digraph parameters and finite set arithmetic* (2015).
* **`Von.chain` is the Zermelo numeral sequence** `0 = ∅`, `n + 1 = {n}`, contrasted with the von Neumann numerals in
  every text on the two encodings; written `{∅}^n` in current hereditarily-finite-set work (Cantone–Omodeo–Policriti,
  CEUR-WS Vol-3428). The identification of §4 is therefore: *the tree-shaped hereditarily finite sets are exactly the
  Zermelo numerals* — folklore in that framework, one line from "a set is a Zermelo numeral iff its transitive closure is
  a chain".
* **The Ackermann code** of §2 is Ackermann's bijection; recent treatments include D'Agostino–Policriti and
  Cantone–Policriti, *Encoding sets as real numbers* (2018), already cited in `Research/Literature/index.md`.
* **The programme this belongs to, found late.** `VON-L-004` records a literature audit done after the results, and it
  changes the framing: `E` **is** the arc count of the extensional acyclic digraph, and that parameter is counted in
  A. I. Tomescu, *Sets as Graphs* (PhD thesis, Udine 2011), §2.1.2 ("counting weakly extensional acyclic digraphs by
  sources, vertices of maximum rank, or arcs"); membership digraphs are the subject of the five-paper series *Set graphs*
  I–V (*Hereditarily finite sets and extensional acyclic orientations*, Discrete Appl. Math. 2011,
  doi:10.1016/j.dam.2011.11.027; *Complexity of set graph recognition*, Theoret. Comput. Sci. 2014,
  doi:10.1016/j.tcs.2014.06.017; *On representing graphs as membership digraphs*); their undirected structure is
  characterised in Omodeo–Policriti–Tomescu, *On Sets and Graphs* (Springer 2017) ch. 4 (Hamiltonian-path graphs are set
  graphs; claw-free graphs are the largest hereditary class of set graphs; recognition is NP-complete); and enumeration by
  size parameters is in Audrito–Tomescu–Wagner, *Enumeration of the adjunctive hierarchy of hereditarily finite sets*,
  J. Log. Comput. 25 (2015), arXiv:1309.2512.
* **Nothing here is claimed as new mathematics**, and the earlier "folklore" attribution (`VON-L-003`) is now the stronger
  statement: the invariant is a studied counting parameter. What this report contributes is the Lean formalisation — an
  audited axiom base (`propext`, `Classical.choice`, `Quot.sound`), machine-checked two-sided characterisations with
  uniqueness, and reusable `Finset` infrastructure Mathlib lacked.
* **What could not be checked.**The bodies of the thesis chapter and the paywalled series were not accessible, so whether
  the extremal characterisation of §7.1 is stated there is **unknown, not absent**. It is likely to be one line in
  comparability-graph language.

## 9. Failures kept in the record

* **A dependent representation made a true theorem hard.** `edgeCount` originally summed over the subtype
  `{v // v ∈ tc x h}`, so two closures could not be compared term by term; four attempts at monotonicity died on coercion
  errors before the fix — totalise cardinality to `ZFSet.setCard : ZFSet → ℕ` and sum over plain sets.
* **An experiment can be circular.** `VON-E-030` reported 12 realisable trees at `n = 7` by comparing
  `Frozenset`-unfoldings against tree tuples — testing the criterion against itself. The vertex-level redo (`VON-E-031`,
  brute-force rooted isomorphism) finds exactly one per `n`, the path, confirming §4 independently. `VON-E-030` is kept and
  marked superseded.
* **An arborescence proof was never needed.** §4 was expected to require disjointness of branches; what worked was the
  counting split, applied at an arbitrary vertex.

* **A theorem was "deferred" after it had been proved.** — the sharp upper bound — was recorded as open across six
  iterations, with four attempted proofs and three named `Finset` obstacles, while `Von.two_mul_edgeCount_le` and
  `Von.edgeCount_le_choose` sat in the same module proving it, and the backlog marked it `done`. Every subsequent
  document inherited the claim. The cause is structural rather than careless: records were written from the attempt log,
  and an attempt log cannot tell you that the target was already hit. The repair is a gate check
  (`Scripts/open-claims-audit.py`) that cross-references prose against both the declaration list and the backlog;
  it found eleven instances of this single error on first run, in this paper, the frontier and three research records.

## 10. Open

1. The **global upper bound** `2E ≤ width(width − 1)` for an arbitrary set (, four attempts, all on `Finset`
   plumbing). §7.1 characterises the extremal *level* — which sets attain the value — but does not bound sets below it.
2. Kirby's digraph parameters (path multiplicity, out-degree sums) as set invariants, now cheap with `setCard`.
3. **The interval conjecture**(§7.5): for a fixed level profile, the realisable cross counts appear to be exactly
   `{min, min+2, …, max}`. Measured on 21 profiles, 0 exceptions. A local move toggling one membership between vertices of
   different rank would settle it.
4. Whether the ladder rung is *strict*: a family of sets with equal width and profile but different `E` is measured
   (`VON-C-000082`) but not proved.