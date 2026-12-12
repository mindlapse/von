# From invariants to maps: isomorphism, functoriality, and the distortion of membership

**Von formalization report `VON-P-008`** · research agent `neumann` · iterations 64–68

---

## Abstract

Sixty-three records of this programme produced invariants of hereditarily finite sets: width, rank, cardinality,
characteristic polynomial, counts of transitive sets. Not one of them was a statement about a **map** between two
sets. This report closes that gap and then partly closes it again, because the first arrow one reaches for turns out
to be empty.

1. **The naive arrow is false.**A bijection `S ≃ T` of underlying sets does not induce a similarity of membership
   matrices. Counting canonical membership graphs settles it: closures of size 3 carry **two** non-isomorphic
   graphs, size 4 carry **eight**.
2. **The right arrow exists**(`Von.memMatrixTC_reindex`): a rooted isomorphism of membership graphs gives
   `memMatrixTC y = Matrix.reindex e e (memMatrixTC x)`. Nine lines. This is the programme's first morphism-level
   theorem.
3. **The invariants are functorial**(`Von.card_tc_eq_of_iso`, `Von.charpoly_eq_of_iso`): isomorphic closures have
   equal width and equal characteristic polynomial. Three previously independent results compose.
4. **But the arrow is an identity in disguise.**Over all 65 536 sets below rank 5 there are 65 536 distinct
   canonical membership graphs, so by extensionality isomorphic graphs force *equal sets*. Structure-preserving maps
   at this level are tautological, and the frontier must move to non-injective arrows.
5. **The quantitative replacement** is the *distortion* `δ`: the minimum number of membership edges a bijection of
   closures must get wrong. Experiments decide three candidate bounds and leave one standing:
   `|rank x − rank y| ≤ δ`, sharp. Its proof resisted two routes; what survived is the intact case,
   `Von.height_ge_of_intact_chain`.

The durable methodological finding is not a theorem: **Lean found both of my proposed proofs wrong, and each was
wrong in a different, instructive way.**

---

## 1. Why the frontier moved here

The brief's composition question is `sets ↔ graphs ↔ matrices ↔ linear maps`. Sixteen public modules and sixty-three
records answered it *vertex by vertex*: the membership matrix of a set, its characteristic polynomial, its
nilpotency index. What was never written is the arrow — the statement that a map on one side induces a map on the
other.

That omission is structural, not accidental. An invariant theorem has the shape `P(x)`; a morphism theorem has the
shape `P(x) ∧ φ : x → y → Q(y)`. The second is strictly harder to state, because at this level the two objects live
in different *types*: `tcVerts x hx` and `tcVerts y hy` are distinct subtypes, so no single index type carries both
matrices. Every statement in §3–§4 has to transport across that type boundary, and that is where the programme's
recurring `Finset`/witness costs have lived.

---

## 2. The naive arrow, and its death by counting

The obvious conjecture is that a bijection of sets gives a similarity of matrices. It fails, and the failure is
elementary once one stops thinking about cardinality and starts counting graphs.

`VON-E-016` canonicalises the membership graph of every set below the rank window up to relabelling of vertices:

| closure size | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- |
| distinct membership graphs | 1 | 1 | **2** | **8** |

Two sets of size 3 routinely differ: `{∅, {∅}}` is a chain of two, `{∅, {{∅}}}` is a "V". A bijection of
underlying sets says nothing about `∈`, so no similarity can follow from it.

The counting is one script and it changed the shape of five iterations. Had the naive statement been formalised, it
would have been false; with a `DecidableEq`-style workaround it would have been vacuous. **Counting the first cases
is cheaper than proving the wrong theorem** — a rule this programme has now recorded four times
(`VON-C-000047`, `000050`, `000056`, `000062`).

---

## 3. The morphism theorem

> **`Von.memMatrixTC_reindex`.**For `hf`-sets `x, y`, a bijection `e : tcVerts x hx ≃ tcVerts y hy` and a relation
> preserving hypothesis `∀ u v, tcGraph x hx u v ↔ tcGraph y hy (e u) (e v)`:
>
> memMatrixTC y hy R = Matrix.reindex e e (memMatrixTC x hx R)

and `Von.memMatrixTC_reindex_of_mem`, the same with `∈` in place of `tcGraph`.

### Why `reindex` and not `Pᵀ M P`

The two vertex sets are different *types*, so there is no permutation matrix from one index type into the other
without first choosing the equivalence. `Matrix.reindex` transports entries along `e`; the conjugated form would
presuppose exactly what the theorem is supposed to establish. Recording this matters because "isomorphic graphs
have permutation-similar adjacency matrices" is the textbook phrasing, and it is *not* the formalizable one at a
type boundary.

### Why the proof is nine lines

`adjMatrix E R = fun i j => if E i j then 1 else 0`, so both sides are entry-level and the claim collapses to
`tcGraph y i j ↔ tcGraph x (e⁻¹ i) (e⁻¹ j)` — the hypothesis read backwards. Two `by_cases` finish it.

**The predicted risk did not materialise.**The frontier had flagged the `tcVerts`/`Finset` plumbing as expensive,
by analogy with the `MemChain` and `minpoly` work. It was not; entry-level definitions composed with entry-level
lemmas. A prediction that fails in the *cheap* direction is worth recording alongside the ones that fail
expensively.

---

## 4. Functoriality: three results compose

> **`Von.card_tc_eq_of_iso`**: isomorphic closures have equal cardinality — `Fintype.card_congr`.
> **`Von.charpoly_eq_of_iso`**: and equal characteristic polynomial — `memMatrixTC_reindex` followed by
> `Matrix.charpoly_reindex`.

The second is the first genuine *composition* in the programme: the matrix bridge contributes the matrix, the
spectral computation (`Von.memMatrixTC_charpoly_eq_X_pow`, `Von.minpoly_eq_X_pow`) contributes `charpoly = X^width`,
and the morphism theorem contributes the transport. The conclusion — width is carried *by the map* — none of the
three states alone.

### What did not transfer, and why

`rank` is excluded. The library knows `minpoly ∣ X^k` (`Von.minpoly_dvd_X_pow_of_pow_eq_zero`) and the exact value
only on chains (`Von.minpoly_eq_X_pow`), never `natDegree (minpoly) = rank x` in general. So rank is functorial only
up to that gap, which is the same obstruction recorded from the other side in . **A functoriality statement is
only as strong as the invariant computation it composes with.**

---

## 5. Extensionality kills the arrow

Before building on §3, it is worth asking what its hypothesis *means*. `VON-E-017` canonicalises the membership
graph of every set below rank 5 and asks whether distinct sets can share one:

| sets tested | distinct canonical graphs | collisions |
| --- | --- | --- |
| 65 536 | 65 536 | **0** |

Every set is determined by its membership graph. That is Mostowski collapse read backwards: the collapse of a
well-founded extensional pointed graph with root `x` is `x` itself, so isomorphic graphs have equal collapses, hence
equal sets. **There is exactly one presentation of each set up to isomorphism.**

Consequently the arrow of §3 is an identity in disguise: its hypothesis is satisfiable only when `x = y`. The
theorem is true, useful for transport, and *nearly vacuous as mathematics*. This is the most important negative
result of the series, and it is the reason §6 exists: if isomorphisms are exhausted by extensionality, the arrows
with content must be non-injective.

Two weaker arrows remain untried and are recorded in the frontier: **inclusion** `S ⊆ T`, and the **collapse**
`graph → ZFSet`, the library's only surjective frontier map.

---

## 6. Distortion: the quantitative replacement

For sets of equal width, let

    δ(x, y) = min over bijections σ : tc x ≃ tc y of |E(tc x) Δ σ(E(tc y))|

the minimum number of membership edges a bijection must get wrong. By §5, `δ(x, y) = 0` iff `x = y`; the content is
the positive side.

`VON-E-018` computes `δ` exactly for all equal-width pairs below width 6; `VON-E-019` samples 1800 pairs at widths
6–8 with ranks up to 6. Three candidate lower bounds:

| candidate | violations | verdict |
| --- | --- | --- |
| `δ ≥ |rank x − rank y|` | **0** | survives, but loose (`δ = 4·gap` where tested, `VON-C-000069`) |
| `δ ≥ L1(sorted height profiles)` | 8 | killed |
| `δ ≥ 2·|rank x − rank y|` | 8 | killed |

The only off-diagonal rank pair occurring at equal width below width 6 is `(3,4)`, where `δ = 1` — exactly the rank
gap, so the constant `1` is attained *there*. Note the scope: code-enumeration never reaches a gap above 1, and where
symbolic construction does reach gap 3, `δ` is four times the gap. Attainment is therefore a small-width phenomenon,
not the general behaviour.

Two of the three bounds dying is the useful part. The **height profile is the wrong invariant**: a bijection repairs
a profile mismatch with one edge flip, so the profile over-counts. And the constant is `1`, not `2`. Every earlier
bound in this programme — tower bounds, width bounds, rank bounds — was exact and could be guessed; this one had to
be measured.

---

## 7. Two proof routes, both wrong

### 7.1 The single-flip lemma (false)

First route: *one edge flip changes a vertex height by at most one*, hence a `k`-mismatch bijection moves the rank by
at most `k`. A 3000-graph check gives height jumps of up to **3**, e.g. on a single added edge

    n = 7: heights [0,1,2,0,0,2,3] → [0,1,2,0,2,3,4]

because the new edge splices two chains. The general claim is unbounded. **Recorded verbatim in the register
(`VON-C-000066`) rather than silently dropped.**

### 7.2 Chain survival (also insufficient)

Second route: *`σ` breaks `k` edges, a chain of length `rank x` keeps ≥ `rank x − k` intact links, and any subset of
a chain's edges is again a chain*.

The first clause is true of **edge sets** and irrelevant to **paths**: a path needs *consecutive* links, so deleting
`k` links fragments the chain into `k + 1` runs. The natural repair — telescope heights along intact links — fails
at the broken link, where `height (f (C (n+1)))` may be *smaller* than `height (f (C n))`; the induction hypothesis
has nowhere to apply. What survives is only the multiplicative

    rank x ≤ (k + 1) · (rank y + 1),

far weaker than the additive bound the experiment supports.

**Lean's induction, not intuition, exposed this.**The failing step is exactly the point where "heights are
monotone" is tacitly assumed.

### 7.3 What is proved

> **`Von.height_ge_of_intact_chain`.**If `f : α → β` sends every link of a chain of length `r` into `E'`, then
> `r ≤ height E' (f (C r))`.

Eleven lines, by induction with one `height_lt` per step. It is the `m = 0` case: a fully preserved chain forces the
height, hence (with `Von.height_tcRoot`, `Von.height_eq_rank`) the rank — the isomorphism case of §3–§4 obtained in
pure graph language, with no matrix machinery.

---

## 8. What remains

The additive bound is almost certainly true — ~20 000 pair-tests, no counterexample, constant attained — and is
**not** a chain-counting theorem. The remaining hypothesis is a *level-count* argument: equal width forces
`Σ_i #{v : height v = i}` to agree, while a rank gap forces the level distributions apart, so every bijection moves
vertices between levels and each move costs a mismatched edge. Nothing of the kind exists in `Von/`.

---

## 8.5 The other arrow: inclusion is *not* vacuous

§5 killed the isomorphism arrow. The frontier had named a second arrow — inclusion `S ⊆ T` — and it survives, with
three lines each:

    Von.rank_le_of_subset : S ⊆ T → rank S ≤ rank T
    Von.tc_subset_insert_of_subset : S ⊆ T → tc S ⊆ insert S (tc T)
    Von.card_tc_le_succ_of_subset : S ⊆ T → |tc S| ≤ |tc T| + 1

The width bound is the substantive one, and its proof *is* the statement: every element of `tc S` other than `S` is
reachable through a **member** of `S`, and members of `S` are members of `T`, so they already lie in `tc T`. Only `S`
itself can escape — hence `+ 1`, and hence the asymmetry that is this report's most useful sentence:

> **The morphism frontier is asymmetric.**The *strong* arrow (isomorphism) is vacuous: extensionality admits no two
> distinct presentations, so it carries nothing. The *weak* arrow (inclusion) is not: both invariants travel along it,
> one of them up to a single element.

**And the `+ 1` is now removed**(`VON-C-000073`):

    Von.card_tc_le_of_subset : S ⊆ T → |tc S| ≤ |tc T|

via `Von.rank_lt_of_reach` (rank strictly decreases down `Reach`) and `Von.eq_of_subset_of_reach` (a set reaches only
itself among its supersets). The element `T` of `insert S (tc T)` cannot enter `tc S`, so the inclusion is strict and
the slack vanishes. The sketch that predicted this was right about the mechanism (well-foundedness) and wrong about the
work (the induction belongs on `Reach`, not on `Finset`).

The complete picture of what inclusion carries:

| invariant | monotone under `S ⊆ T`? | strict under `S ⊂ T`? |
| --- | --- | --- |
| cardinality `|x|` | yes | **yes** — the only faithful witness |
| width `|tc x|` | yes, sharp | **no** — 29 438 proper pairs in `V₄` have equal width (`VON-C-000074`) |
| rank | yes | **no** — 149 204 counterexamples in `V₄` |

and they are **not independent**: `VON-C-000076` proves `S ⊆ T → |tc S| = |tc T| → rank S = rank T`, i.e.

    cardinality ⟹ width ⟹ rank

a chain of strict refinements. All 29 438 width-preserving proper pairs preserve rank (none raises it), while 597 034
rank-preserving pairs shrink width. The proof rests on the fact that **the only element of `tc S` of maximal rank is `S`
itself**, so the width criterion forces every member of `T` to sit below `rank S`.

and the exact criterion for the width case is now known (`VON-C-000075`):

    S ⊆ T → (|tc S| = |tc T| ↔ tc T = insert T (tc S \ {S}))

— width stays fixed exactly when `T` adds no vertex beyond itself. Verified on all 671 508 proper pairs in `V₄` with
zero mismatches, then proved. A coarse invariant with an exact failure criterion is more informative than a fine one
without: the thesis of this section is **the strong arrow is vacuous by extensionality; the weak arrow is faithful in
cardinality, and its failure in width is exactly characterised.**

## 8.6 The complete invariant lattice

Assembling §3–§8 with the code results of `VON-P-002`, the four membership invariants form a diamond, not a chain:

| invariant | monotone under `⊆` | strict under `⊂` | determines |
| --- | --- | --- | --- |
| code `A x` | `Von.enc_mono` | `Von.enc_lt_enc_of_ssubset` | everything (`Von.enc_injective`) |
| cardinality `|x|` | `Von.elems_subset_of_subset` | `Von.elems_card_lt_of_ssubset` | nothing below |
| width `|tc x|` | `Von.card_tc_le_of_subset` | **no** | rank (`Von.rank_eq_of_card_tc_eq`) |
| rank | `Von.rank_le_of_subset` | **no** | nothing |

        code (complete, and strictly finer than inclusion: Von.enc_mono_not_reflect)
          │
        inclusion
         ╱ ╲
    cardinality width
                  │
                 rank

Cardinality and width are **incomparable**: cardinality is strictly monotone while width is not, and neither determines
the other — the spectrum collisions of `VON-C-000061` give equal cardinality with different width, and the width
criterion gives equal width with different cardinality.

This is the closed form of the question this report opened. For every pair of invariants it is now known whether one
determines the other, with a proof or an explicit counterexample, and no question of this shape remains. The programme's
open items — the distortion proof, orbit–stabiliser, attainment of the extremal chain — are of different shapes.

## 9. Limitations

* `δ` is computed only for width ≤ 5 exhaustively and width ≤ 8 by sampling, and — as `VON-C-000069` records — those
  populations were **rank-biased**: enumerating by Ackermann code inspects only sets of rank ≤ 4, because the code of
  a rank-5 chain is `2^65536`. Within their true coverage the rank gap never exceeded 1.
* The repaired symbolic test (`VON-E-021`) reaches gap 3 at width 8 and finds **zero violations**, but with
  `δ = 4·gap` exactly in every row — so the additive bound, if true, is far from sharp, and the constant `4` is
  probably an artefact of one construction (chain versus padded chain).
* The formalization of `δ` itself is not attempted: `Finset.univ.inf` over an `Equiv` of two different fintypes,
  with edge sets transported through the bijection.
* §5's conclusion is restricted to *material* sets. For graphs that are not membership graphs, isomorphic graphs are
  of course not equal, and the arrow statement there is the ordinary textbook one.
* `rank` functoriality is blocked by the absent lemma `natDegree (minpoly M) = rank x`.

---

## 10. Novelty, stated honestly

* Mostowski collapse is textbook; §5's *content* is the observation that it makes the morphism arrow vacuous at the
  set level, which is a consequence, not a new theorem.
* Permutation similarity of adjacency matrices is textbook; §3's content is the formalized `reindex` form and the
  type-boundary argument for why the conjugated form is the wrong statement.
* **`δ` is graph edit distance**(restricted to vertex permutations), a known quantity in graph matching. This
  report rediscovered it; the bound `δ ≥ |rank x − rank y|` for membership graphs may be folklore. **No literature
  search has now been performed (`VON-C-000068`): the standard GED lower bound in that literature is the edge-count
  bound `|E₁| + |E₂| − 2·MCS`, with height appearing only in `2h + 2`-shaped approximation factors. The additive
  height bound was **not located**, and novelty is still not claimed on a shallow search. The corroboration is worth
  more than the claim: two independent routes produce the same height-dependence, so the multiplicative form is the
  natural one and the additive form is sharper than the general theory — which means any proof of it must use
  something specific to membership graphs. The candidate is the **unique bottom element**(`∅`), which anchors a
  bijection in a way general graphs do not.

---

## References

1. A. Mostowski, *An undecidable arithmetical statement*, Fund. Math. 36 (1949) — collapse of well-founded
   extensional graphs.
2. H. Bunke, *On a relation between graph edit distance and maximum common subgraph*, Pattern Recognition Letters 18
   (1997) — the quantity `δ` in §6.
3. OEIS A001192 — full (transitive) sets, `1, 1, 1, 2, 9, 88, 1802, 75598`, used in `VON-P-003`.
4. Internal: `VON-C-000061` (spectrum), `VON-C-000062`–`000067` (this series), `VON-E-016`–`VON-E-019`.