# The bridges

*Required by §12: for each bridge, its source and target, its domain, what it preserves, what it reflects, what it loses,
what inverses exist, and how it relates to the others. Written at iteration 90 after 89 iterations and 9 papers had
produced the bridges without ever inventorying them.*

A **bridge** here is a map from hereditarily finite sets to another structure, with theorems on both sides. The
programme's thesis is that value lies in the *translation*, so the inventory is the asset — not the theorems, which are
its consequences.

---

## 1. The Ackermann code — sets → `ℕ`

`A : HF → ℕ`, `A x = Σ_{y ∈ x} 2^{A y}`; inverse `decAux` (`VON-P-002`).

| property | status |
| --- | --- |
| **preserved** | equality (bijection, `enc_injective`); inclusion → bitwise containment; `⊆ → ≤` (`enc_mono`); `⊂ → <` (`enc_lt_enc_of_ssubset`) |
| **reflected** | *only on chains*: `A S ≤ A T → S ⊆ T` holds iff the family is totally ordered by inclusion (`VON-C-000046`) |
| **not reflected** | `enc_mono_not_reflect`: `A {∅} = 1 ≤ 2 = A {{∅}}` yet `{∅} ⊄ {{∅}}`. The numeric order is **strictly finer** than inclusion |
| **operations preserved** | intersection ↦ bitwise and; union ↦ or; symmetric difference ↦ xor (`VON-P-002`); cardinality ↦ popcount |
| **operations not preserved** | set product and function space are *additive/exponential* in a different sense — the code is an additive invariant, and the multiplicative one is cardinality |
| **lost** | nothing (bijection), but *arithmetic is not the inverse*: computing `S ∩ T` from codes is cheap, computing `S ∪ T` from a non-bitwise comparison is not |
| **inverse** | `decAux`, proved inverse |
| **relation to others** | the code is the finest bridge; `rank` reads off it (`rank_lt_iff_enc_lt`), which is how the tower bounds were first derived |

---

## 2. The canonical membership graph — sets → rooted digraph

*This bridge has a published research programme behind it: Omodeo, Policriti & Tomescu, **On Sets and Graphs**(Springer
2017), plus Kirby's digraph-parameter papers. See `Research/Literature/VON-L-003`. Von's theorems here are formalizations
of folklore in that framework, not new mathematics.*

`tcGraph x h` on `tcVerts x h` (`VON-P-001`, `VON-P-005`).

| property | status |
| --- | --- |
| **preserved** | rank = vertex height, exactly (`height_eq_rank`, `height_tcRoot`); width = vertex count; membership = edge |
| **reflected** | isomorphism → equality: `VON-E-017` shows 65 536 sets below rank 5 have 65 536 distinct graphs, so **extensionality makes the arrow rigid**(`VON-C-000065`) |
| **lost** | *multiplicity*: a set cannot have two equal elements, so siblings are pairwise distinct (`VON-C-000071`). A rooted tree with repeated subtrees is **not** a set — which is why "tree-shaped" families are far rarer than trees |
| **operations preserved** | none directly; the graph is a *presentation* |
| **inverse** | Mostowski collapse (`collapse`, `collapse_memGraph`) |
| **relation to others** | the source of the matrix bridge (adjacency) and the rank/height equality that everything about rank rests on |

---

## 3. The membership matrix — sets → 0/1 matrices

`memMatrixTC x h R : Matrix (tcVerts) (tcVerts) R` (`VON-P-003`).

| property | status |
| --- | --- |
| **preserved** | width ↦ degree of `charpoly` (`charpoly = X^width`, exact); rank ↦ nilpotency structure (index `≤` rank; equality on chains only) |
| **reflected** | rooted graph isomorphism → `Matrix.reindex` similarity (`VON-C-000063`) — the programme's first morphism-level theorem |
| **lost** | **cardinality, transitivity, the profile's interior**(`VON-C-000061`, `VON-C-000081`): the spectrum is blind to everything but width and (partly) rank |
| **operations preserved** | none: union/intersection do not correspond to matrix operations, because the vertex sets differ |
| **inverse** | none — the map is highly non-injective |
| **relation to others** | composes the graph bridge (adjacency) with spectral theory; its blindness is the reason the profile bridge had to be invented |

---

## 4. The function space — sets → functions

`funs S T`, with `funsEquivFun` (currying) and `funsEquivPerm` (`VON-P-004`).

| property | status |
| --- | --- |
| **preserved** | cardinality: `|funs S T| = |T|^|S|` (`card_elems_funs`); currying |
| **reflected** | equality of function spaces ⟹ equality of factors, in the finite case |
| **lost** | all internal structure of `S` and `T` — only sizes matter |
| **operations preserved** | currying is an equivalence, not just a bijection |
| **inverse** | uncurrying; permutations act invertibly |
| **relation to others** | the only bridge whose target is an *operation* rather than a structure; dormant since was retired (`VON-C-000084`) |

---

## 5. The inclusion order — sets → poset

| property | status |
| --- | --- |
| **preserved** | rank monotone (`rank_le_of_subset`); width monotone, **sharply**(`card_tc_le_of_subset`); cardinality strictly monotone (`elems_card_lt_of_ssubset`) |
| **reflected** | equal width + `S ⊆ T` forces nothing beyond `S ⊆ T` (`VON-C-000074`); but the *exact* criterion for width preservation is known: `tc T = insert T (tc S ∖ {S})` (`VON-C-000075`) |
| **not strict** | width and rank are monotone but **not** strictly so (29 438 and 149 204 counterexamples in `V₄`); cardinality is the only faithful witness |
| **lost** | nothing about the sets, but the order is *partial*: incomparable pairs lose all comparison |
| **inverse** | none needed — it is a sub-order, not a map |
| **relation to others** | `transClos` is a **reflector** onto transitive sets, rank-preserving (`VON-C-000050`) — the order's only functorial structure |

---

## 6. The level profile — sets → level sequences

`(a_0, …, a_r)` (`VON-P-009`).

| property | status |
| --- | --- |
| **preserved** | `Σ a_i = width`, `r + 1 = rank + 1` — the profile is a joint refinement of the pair the invariant lattice had just closed |
| **reflected** | nothing: the profile cannot decide transitivity (19 of 21 profiles mix, `VON-C-000078`), nor width-vs-cardinality |
| **lost** | the edge count is **not** determined by the profile (`VON-C-000082`): the ladder is `(rank,width) ≺ profile ≺ edge count ≺ the set` |
| **constrained** | `a_0 = a_1 = a_r = 1` (proved), `a_2 ≤ 2` (proved), `a_3 ≤ 12` (classified) — the level recursion of `VON-C-000079` |
| **inverse** | none |
| **relation to others** | provably **invisible to the matrix bridge**(`charpoly = X^width`): the profile and the spectrum are orthogonal, which is what makes it a genuinely new layer |

---

## 7. Distortion — pairs of sets → `ℕ`

`δ(x,y)` = min members edges a bijection `tc x ≃ tc y` gets wrong (`VON-P-008`).

| property | status |
| --- | --- |
| **preserved** | nothing — it is a *metric-like* quantity, the first non-exact bridge |
| **reflected** | `δ = 0 ⟺ x = y` (Mostowski, `VON-E-017`) |
| **not established** | `δ ≥ |rank x − rank y|`: five sharpenings refuted, ~20 000 pair-tests without violation, **proof open**(/) |
| **lost** | everything: `δ` is an invariant of the pair, so it cannot reconstruct either set |
| **relation to others** | the only bridge that is *quantitative* rather than exact — and the programme's weakest, precisely because it has no exactness to compose with |

---

## What the inventory shows

1. **Four bridges are exact**(code, graph, matrix, order) and three of those four are **lossy in a specific, named way**:
   the code loses order-reflection off chains, the matrix loses everything but width, the profile loses the edge count.
2. **Only one bridge is bidirectional** — the code, via `decAux` — and even it does not transport *arithmetic* faithfully:
   it preserves the Boolean operations and popcount, not products or exponentials.
3. **Every blindness result was productive.** `enc_mono_not_reflect` produced the chain characterisation; the matrix's
   blindness to cardinality produced the profile; the profile's blindness to the edge count produced the ladder. **A
   bridge's failures are more informative than its successes**, which is the operational form of the programme's rule
   that refutations are the asset.
4. **Composition is under-exploited.** `sets → graph → matrix → spectrum` has been composed exactly once
   (`VON-C-000064`: functoriality of width and charpoly), and `sets → code → arithmetic` not at all since `VON-P-002`.
   The inventory's main implication for the next phase is that the *arrows between bridges* are, again, where the
   content is.

## Bridge: sets ↔ `0/1` matrices (entry-sum transfer) — `VON-C-000141`

| | |
|---|---|
| Source | hereditarily finite sets with the membership relation (`ZFSET.HF`) |
| Target | `Matrix (tcVerts x h) (tcVerts x h) ℕ` — the `0/1` membership matrix `memMatrixTC` |
| Inverse | not total: the matrix determines the relation on the closure, hence `x` up to its isomorphism class; the closure is recoverable but the underlying *code* is not |
| Preserved | the whole membership relation on `tc x`, hence nilpotency index = rank (`memMatrixTC_nilpotency_index`), and the **edge count**: `∑ᵢⱼ Aᵢⱼ = E(x)` (`entrySum_memMatrixTC`) |
| Reflected | `2·∑ᵢⱼ Aᵢⱼ = n(n−1)` ⟺ `x` is a numeral (`two_mul_entrySum_eq_iff`) — maximal weight has a set-theoretic meaning |
| Lost | the *names* of the vertices (indexing is by the closure, so statements are invariant under vertex relabelling only if they avoid indices); also rank/width are not matrix invariants but index-set invariants |
| Assumptions | `HF x`; `ℕ` coefficients (any semiring for nilpotency, but the sum identity needs `ℕ` for counting) |
| Computational | the entry sum is computable from the matrix; `E` itself needs the closure, so the matrix route is not cheaper here, but it makes `E` available to matrix-level tools |
| Related bridges | rank ↔ nilpotency index (`VON-C-000005`); `E` ↔ popcount of codes (`edgeCount_eq_sum_bitIndices`) |

**Honest note.**The transfer is an *identification*, not a new inequality: the bound on the entry sum is the bound on `E`,
transported. Its value is that `E` is now reachable from the matrix side, and the numeral characterisation can be stated without
mentioning sets' internal structure.

### Matrix side: transitivity of the entry relation — `VON-C-000143`

| | |
|---|---|
| Statement | `(∀ a b c, A a b ≠ 0 → A b c ≠ 0 → A a c ≠ 0) ↔ x` is a von Neumann numeral |
| Which direction carries content | the set → matrix direction: 's elementwise hypothesis is exactly relation-transitivity |
| Needs | `entrySum`/`memMatrixTC` identification (`VON-C-000141`) and the elementwise characterisation (`VON-C-000142`) |
| Not preserved | nothing new is lost — this is the same property read on the other side; the transfer's value is that matrix-level tools (relation algebra, path counting) now see the numeral condition |

## Arithmetic on the numerals themselves — `VON-C-000145`

| | |
|---|---|
| Source | `(ℕ, ≤, max, min)` |
| Target | `(HF, ⊆, ∪, ∩)` restricted to the numeral family `{vNum n}` |
| Preserved | `≤` (`vNum_subset_iff`), `max` (`vNum_union`), `min` (`vNum_inter`) — exactly, as set operations |
| Not preserved | `+`: no binary set operation among `∪, ∩, ∖` computes it; only iteration of `x ↦ insert x x` does (`vNum_iterate_succ`) |
| Contrast | the *encoding* bridge (`VON-P-002`) makes `+` natural (disjoint union) and `max`/`min` invisible; the numerals do the opposite |
| Inverse | `|vNum n| = n` recovers the index from the cardinality |

## Comparison: von Neumann vs Zermelo numerals under set operations — `VON-C-000146`

| operation | von Neumann `vNum n = {0,…,n−1}` | Zermelo `chain n = {chain (n−1)}` |
|---|---|---|
| membership lemma | `vNum_mem_iff` (an *existential*: a member is some numeral) | `mem_chain` (an *equation*: the member is the predecessor) |
| `⊆` | `↔ m ≤ n` — the index order | `↔ m = 0 ∨ m = n` — essentially equality |
| `∪` | `vNum (max m n)` — in the family | never in the family (`m,n ≥ 1`, `m ≠ n`) |
| `∩` | `vNum (min m n)` — in the family, informative | always a numeral but degenerate: `chain m` if `m = n`, else `∅` (`chain_inter_eq`) |
| `\` | a numeral only if `n = 0` or `m ≤ n` (`vNum_diff_numeral_iff`); otherwise an *interval* | degenerate, as for `∩` |
| successor | `insert x x` (adds all previous) | `insert x ∅ = {x}` (adds one) |
| edge count | `C(w,2)` — thick | `w − 1` — thin |

The row that carries the whole contrast is the first: an existential membership lemma describes a *nested* family, an equational one
describes a *stacked* family. Everything else follows.

## Coefficient ring: integral vs rational linear algebra on the membership matrix — `VON-C-000222`

| property | content |
|---|---|
| Source | `ℤ`-module `tcVerts → ℤ` with `A_ℤ = memMatrixTC x h ℤ` |
| Target | `ℚ`-vector space with `A_ℚ = memMatrixTC x h ℚ` |
| Preserved | **vanishing of `A *ᵥ c`** — `A_ℤ *ᵥ c = 0 ↔ A_ℚ *ᵥ (↑· ∘ c) = 0` (`mulVec_int_eq_zero_iff`) |
| Preserved | entries under the cast (`memMatrixTC_apply_int_cast`), and the matrix itself (`memMatrixTC_eq_int_cast`) |
| Preserved | singularity and zero permanent over both rings (`det_memMatrixTC_eq_zero_int`, `permanent_memMatrixTC_eq_zero_int`) |
| Lost | the field structure: `ℤ` has no division, so **rank and nullity are not defined over `ℤ`** and `finrank` arguments cannot be transported downward |
| Necessary assumption | none on the set — the bridge is unconditional; it is the *casting* that needs the two identity lemmas, because Mathlib has no `Matrix.map_mulVec` (`map_mulVec_intCast`) |
| Contrast | the bridge goes **up** freely (any integer dependence is rational) but not down: a rational kernel vector is integral only if it is integral *as a vector*, which is what makes the coefficient bound of `VON-C-000165` a statement about integer points of a rational subspace |

The bridge is a one-way street with a one-way ticket: `ℤ → ℚ` preserves vanishing and destroys divisibility. That asymmetry is the whole reason
the kernel-lattice question (`VON-C-000199`) is about *integral* vectors inside a rational kernel rather than about the kernel itself.

## The interned tree layer — trees ↔ `ℕ`, composed with the Ackermann code — `VON-C-000370`, `-000371`, `-000373`, `-000374`

`code : Finset ℕ → ℕ`, `code s = Σ_{i∈s} 2^i`, with `kids` its inverse (`kids_code`, `code_kids`). A tree is one natural number;
the recursion is well founded on `ℕ`'s own order (`kid_lt`), so no finiteness predicate and no quotient are needed (`VON-C-000288`).

| property | status |
| --- | --- |
| **preserved** | the tree *is* the number (`code_injective`, `code_surjective`); height is a `locallyFiniteHeight` instance (`kids_wf`); the subtree set is a `Finset` (`closure`, `subtree_le` makes it an initial segment) |
| **reflected** | `closure`, `profile`, `edgeSum` are functions of the code alone — every invariant of the layer is decidable on `ℕ` |
| **lost** | nothing structural (bijection), but a tree is *unordered*: `kids` is a set, so sibling order is gone, which is exactly what makes the layer extensional by construction |
| **operations preserved** | the total edit `rebuildCode` with its exact height law `H (rebuildCode a b t) = max (H a + 1 + depth b t) (H t)`; the level profile; the edge count |
| **composed with §1** | `kids_enc : kids (enc x hx) = codes hx` (`VON-C-000374`) — **the children of a code are the codes of the members**. Hence `numCode n = enc (vNum n)` and `enc (chain r) = sp r`: the code layer's two numeral recursions produce exactly the Ackermann codes of the von Neumann and Zermelo numerals |
| **quantitative transfer** | **proved for the numerals, open in general**: `edgeSum (enc (vNum n)) = (n+1).choose 2`, `edgeSum (enc (chain r)) = r`; `edgeSum (enc x) = ZFSet.edgeCount x` for arbitrary `x` needs `closure (enc x) = image enc (tc x)` (task `F151a`) |
| **what this bridge is for** | it turns counting questions about sets into recurrences on `ℕ`: the chain-profile fibre's size (`2^C(n,2)`), its binomial edge-count distribution, and the two numerals as its extremes are all theorems in this layer (`§F147`–`§F151`) |

**The one thing that had to change to make the composition visible**: `kids` had to be `@[expose]`d. A `public def`'s body is invisible
across a `module` boundary, and `bitIndices_enc` said the bit positions of `enc x` are `codes hx` — the bridge is the observation that
`kids` *is* that set. Third occurrence of this toll in the programme (`profile`, `sp`, `kids`); the rule is now in `VON-C-000327`.
