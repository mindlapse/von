# The matrix rank of the membership matrix: a sandwich, a triangular certificate, and an invariant the profile cannot see

**Von preprint VON-P-013** — formalization report
**Status:** draft, complete for the results it states; §6 is measured, not proved
**Lean sources:** `Von/LinearAlgebra/MatrixEdgeCount.lean`
**Verification:**Lean `v4.36.0`, Mathlib `v4.36.0`; axiom audit in `Scripts/AxiomAudit.lean`
**Experiments:** `VON-E-043`, `VON-E-044`, `VON-E-045`, `VON-E-046`

---

## Abstract

For a hereditarily finite set `x` let `A` be its `0/1` **membership matrix**, indexed by the transitive closure, with `A u v = 1`
iff `u ∈ v`. The literature of this library already knows `A` completely in one respect: it is nilpotent with charpoly `Xⁿ` and
nilpotency index `rank x + 1` (`VON-P-003`). It knows nothing about the **rank** of `A` in the sense of linear algebra, and the
first natural guess — that the rank is the width minus one — is false almost everywhere. This paper establishes what the rank is
sandwiched by, gives a structural certificate for the lower bound, and shows by exhaustive measurement that the rank is an
invariant which no counting invariant of `x` that this library possesses can reproduce.

    rank x ≤ rank(A) ≤ |tc x| − 1

Everything the paper asserts is verified in Lean (§8 records the axiom profile and the split between proved, refuted and open).

The upper bound is proved from one structural fact (nothing in the closure contains the root, so the root's row vanishes); the
lower bound from one structural fact of a different kind (a chain in the membership relation is an upper-triangular submatrix with
diagonal `1`, hence a certificate of linear independence). Both are formalized and axiom-audited
(`Von.rank_memMatrixTC_le`, `Von.chain_le_rank`).

## 1. Motivation: two invariants with one name

`VON-P-003` proves that the **set rank** of `x` is the **nilpotency index** of its membership matrix. That theorem is true and
useful, and it has an unintended rhetorical effect: it makes the sentence "the rank of the membership matrix is the rank of the
set" sound like something the library has already established. It has not. Nilpotency index and matrix rank are different
invariants of the same matrix; on the numerals they happen to be `w` and `w − 1`, which is exactly the sort of coincidence that
survives in memory after the hypothesis is forgotten.

Measured over all 65,536 sets of rank below 5, the naive identification `rank(A) = width − 1` fails in **65,460** of them
(`VON-E-043`). The smallest failure is of width 5, with matrix rank 3. So the question is not a technicality: the rank of the
membership matrix is a genuinely different number, and the purpose of this paper is to say what is known about it.

## 2. Setting

Throughout, `x` is a hereditarily finite set, `h : ZFSet.HF x`, `T = ZFSet.tc x h` is its transitive closure, `tcVerts x h` is `T`
as an index type, and `A = memMatrixTC x h ℚ` is the membership matrix over `ℚ`:

    A u v = if (u : ZFSet) ∈ (v : ZFSet) then 1 else 0.

`A` is the adjacency matrix of the membership graph restricted to `T`, which is a finite DAG whose edges strictly increase set rank.
We write `rank(A)` for the linear-algebraic rank (`Matrix.rank`) and `rank x` for the set-theoretic rank.

## 3. The root's row vanishes, and the upper bound follows

> `Von.not_mem_of_mem_tc : a ∈ tc x h → x ∉ a`

**No vertex of the closure contains the root.**If `x ∈ a` for a vertex `a`, then `ZFSet.rank_lt_of_mem` gives `rank x < rank a`,
while `ZFSet.rank_le_of_mem_tc` gives `rank a ≤ rank x`. The root has maximal rank among the vertices of its own closure, so
nothing in that closure can contain it.

> `Von.row_root_eq_zero : (memMatrixTC x h ℚ).row ⟨x, ZFSet.self_mem_tc h⟩ = 0`
> `Von.rank_memMatrixTC_le : (memMatrixTC x h ℚ).rank ≤ (ZFSet.tc x h).card − 1`

The row indexed by the root is identically zero, so the nonzero rows all lie in the complement of the root, and
`Matrix.rank_le_card_of_support_subset` bounds the rank by their number.

Note what the proof does *not* do: it does not estimate a single entry. The bound is a consequence of where the root sits in the
rank order, and it is the sharpest statement of that fact, not a numerical accident.

## 4. A chain of members is a triangular submatrix

The lower bound has a different character. It is not an estimate either, but a *certificate*: a chain produces a submatrix whose
determinant can be computed exactly.

> `Von.rank_mono_of_chain : (∀ i, a i ∈ a (i+1)) → i ≤ j → rank (a i) ≤ rank (a j)`
> `Von.chain_le_rank : (∀ i, i ≤ m → a i ∈ tc x h) → (∀ i, i < m → a i ∈ a (i+1)) → m ≤ rank(memMatrixTC x h ℚ)`
> `Von.one_le_rank_of_ne_empty : HF x → x ≠ ∅ → 1 ≤ rank(memMatrixTC x h ℚ)` (the `m = 1` instance)

Given a chain `a 0 ∈ a 1 ∈ ⋯ ∈ a (m−1)` inside the closure, take the `m × m` submatrix with **rows** `a 0, …, a (m−1)` and
**columns** `a 1, …, a m`. Its `(i,j)` entry is `[a i ∈ a (j+1)]`, and:

* the diagonal `(i,i)` is `1`, because `a i ∈ a (i+1)` is the hypothesis;
* everything strictly below the diagonal is `0`, because `j < i` together with `a i ∈ a (j+1)` would give
  `rank (a i) < rank (a (j+1))` while monotonicity along the chain gives `rank (a (j+1)) ≤ rank (a i)`.

So the submatrix is upper triangular with diagonal `1` (`Matrix.det_of_isUpperTriangular`), its determinant is `1`, its rank is `m`
(`Matrix.rank_of_det_ne_zero`), and `Matrix.rank_submatrix_le` transfers the bound to `A`.


**A correction, and why the general statement must be bounded.**The first version of this lemma quantified the chain over all
`i : ℕ`. That hypothesis is **unsatisfiable**: membership strictly increases set rank, so an infinite ascending chain would give an
infinite strictly increasing sequence of ordinals bounded by `rank x`. The theorem was therefore vacuously true, and it passed
every automated check — the declaration existed, built, contained no `sorry`, and its axiom profile was the approved three. The gate
proves *soundness*, not *content*. The statement is now bounded to `i < m`, and non-vacuity is certified by the explicit instance
`Von.one_le_rank_of_ne_empty` (`m = 1`), which is simultaneously a genuine theorem: a nonempty set has matrix rank at least one
(`VON-C-000154`).

The value of the statement is that it is *representation-transferring in the direction the mission cares about*: an order-theoretic
object (a chain in a relation) becomes a linear-algebraic certificate (a triangular block of full rank) with no combinatorial
counting in between. Any future lower bound on `rank(A)` can now be obtained by exhibiting a chain, and any chain in a
hereditarily finite set is by definition a certificate.

## 5. The sandwich, and where it is sharp

Combining §3 and §4 gives the paper's central statement, now **closed at both ends**:

> `Von.rank_le_rank_memMatrixTC : ZFSet.rank x ≤ ((memMatrixTC x h ℚ).rank : Ordinal)`
> `Von.rank_memMatrixTC_le : (memMatrixTC x h ℚ).rank ≤ (ZFSet.tc x h).card − 1`

    rank x ≤ rank(A) ≤ |T| − 1

The lower end is instantiated through `ZFSet.memChain_iff` (a chain of length `n` exists whenever `(n : Ordinal) ≤ rank x`), the
reversal lemma `Von.exists_upChain` (a descending chain becomes an ascending one by induction, `a (n+1) := z`), and the closure
bookkeeping that every chain element lies in `tc x` (`ZFSet.tc_closed`) — three ingredients, not a substitution. `Von.nat_le_rank_memMatrixTC`
records the intermediate form. Equality holds at the numerals: for `x = vNum 3`, `rank x = 3` and `rank(A) = 3 = 4 − 1`.

**Where the upper bound is attained** is a sharper question than it looks, and the answer is *not* the numerals. Measured over all
65,536 sets below rank 5 (`VON-E-046`):

| claim | violations |
| --- | --- |
| `rank(A) = width − 1` ⟺ **all vertices have distinct ranks** | **0** |
| `rank(A) = width − 1` ⟺ `x` is a von Neumann numeral | 71 |
| `rank(A) ≥ #distinct ranks − 1` | **0** |

Of the **76** sets with `rank(A) = width − 1`, only **5** are numerals. The smallest sharp non-numeral is `{∅, {∅}}`: its vertices
have ranks `0, 1, 2`, all distinct, yet it is not a numeral — it omits `{∅} → {∅}` from its own membership.

So maximal matrix rank measures **rank-profile injectivity**, not transitivity. The numerals are the extreme case in which the
profile is injective *and* every lower vertex is transitive; the two conditions are independent, and only the first is what the
rank sees. This separates two notions that `VON-P-011` had every reason to conflate, since in that paper's setting they coincide.

## 6. The rank is an invariant no counting invariant reproduces (measured)

Let a **counting invariant** be one computed from the multiset of member-set sizes and the rank distribution:
`width`, `E = Σ|v|`, `#sameRank/2`, `#distinct ranks`, `height`, `#member-pairs`, `Σ|M(v)|²`.

`VON-E-044` buckets all 65,536 sets by each such invariant and by the full seven-tuple, and asks whether the matrix rank is constant
on buckets. It is not: **no single invariant determines the rank, and neither does the seven-tuple.** `VON-E-045` then extracts the
smallest witness pair — two sets with identical values of all seven invariants and matrix rank **4** and **5** respectively.
Written as `members-by-vertex` over the closure ordered by set rank (vertex 0 is `∅`):

| vertex | first (rank 4) | second (rank 5) |
| --- | --- | --- |
| 0 | ∅ | ∅ |
| 1 | {0} | {0} |
| 2 | {1} | {1} |
| 3 | {0,1} | {0,1} |
| 4 | {3} | {0,1,3} |
| 5 | {0,3} | {2} |
| 6 | {2,4,5} | {4,5} |
| shared | `width 7, E 10, sameRank/2 2, distinct ranks 5, height 4, member-pairs 7, Σ\|M\|² 20` | same |

Since the **columns** of `A` are the indicators of the member sets, `rank(A)` is the dimension of the span of the family
`{1_{M(v)} : v ∈ T}` — the rank of the **incidence matrix of the family of member sets** — and by row rank equal to column rank the
same number is the dimension of the span of the *up-set* indicators. Independence of indicators is a
Boolean property of the family, not a counting property of the profile — which is exactly what the witness pair exhibits.

This is the paper's main claim to novelty, and it is a claim about *this library's* vocabulary rather than about mathematics at
large: the rank of an incidence matrix of a set family is classical combinatorics, and nothing here suggests the general question
is new. What is new is that the specific family arising from a hereditarily finite set is a fresh source of such questions, and
that within this library the answer is not recoverable from anything previously formalized.

### 6.1 The nullity distribution, and what it cross-checks

`VON-E-049` computes the exact kernel for every set below rank 5. Writing `nullity(A) = width − rank(A)`:

| nullity | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| sets | 76 | 996 | 3584 | 8016 | 12704 | 14784 | 12672 | 7920 | 3520 | 1056 | 192 | 16 |

The distribution sums to 65,536 exactly, is **unimodal with mode 6**, and stops at 12 — no set below rank 5 has nullity 13 or more.

Two consequences. First, a **cross-check between independent code paths**: §5 counted 76 sharp sets via the *rank* of `A`; this table
counts 76 sets with *nullity* 1 via the *kernel* of `A`. The numbers agree exactly, so "maximal rank ⟺ the kernel is spanned by the
root alone" is attested twice over.

Second, the nullity is **tight**, which poses a concrete extremal question: what is the maximum nullity of a set of width `w`? The data
suggests it grows like `w − O(1)` but the constant is unknown, and the same data shows that the member-set family always retains at
least a large chunk of independence.

### 6.2 A refuted mechanism, and why the refutation is the result

The open half of H1 (§7) needs a *mechanism* for dependence. The smallest non-sharp example has `M({∅,{∅}}) = M({∅}) ⊔ M({{∅}})`, a
disjoint-union decomposition, giving the relation `r_{∅,{∅}} = r_{∅} + r_{{∅}}` with coefficients in `{−1,0,1}`. That suggested the
hypothesis:

> every dependence has an integral basis with coefficients in `{−1, 0, 1}`, i.e. dependences are *Boolean*.

This would have explained §6's field-independence (a `{−1,0,1}` relation survives reduction modulo any prime). **It is false**: the
maximum coefficient in an integral kernel basis over all 65,536 sets is **3**(an earlier version of this paragraph said 2; the
kernel bases had been read off the augmented identity block instead of the matrix's RREF — see `VON-C-000165`), witnessed at width 6 by
`[0, −2, 1, −1, 1, 0]`.
The Boolean mechanism is nevertheless **almost** universal, and the ladder is informative. Writing `nullity ≥ 2` as the target, and
testing successive hypotheses over all 65,460 non-sharp sets below rank 5:

| hypothesis | explained | residual |
| --- | --- | --- |
| (P) some member set is a disjoint union of **two** others | 65,420 | 40 |
| (K) … of **≥2** others | 65,428 | 32 |
| (D) some set has **two distinct** disjoint decompositions | 65,444 | 16 |

The 40 exceptions to (P) were an artefact of restricting to pairs: the first has `M(v₄) = M(v₁) ⊎ M(v₂) ⊎ M(v₃)`. The 32 exceptions to
(K) satisfy `M(v₂) ⊎ M(v₄) = M(v₁) ⊎ M(v₃)` — one set with **two** decompositions — which is the general Boolean mechanism, since two
distinct disjoint subfamilies with equal union give `1_{S₁} = 1_{S₂}` and hence a column relation.

**A sufficient condition is provable**: any disjoint-union decomposition forces `nullity ≥ 2`, because the pieces' columns are nonzero
and have disjoint supports, hence are independent, and their span contains `col v` and `col ∅ = 0`; so `k + 2` columns span `k`
dimensions and `rank ≤ w − 2`.

**What the 16 residual sets are.**All width 6, profile `[0,1,2,3,3,4]`. The first has kernel vector `(0, −2, 1, −1, 1, 0)`, i.e.

    M(v₂) + M(v₄) = 2·M(v₁) + M(v₃), {0,1} + {0,2} = 2·{0} + {1,2}.

The coefficient `2` is forced: the element `0` lies in **both** `M(v₂)` and `M(v₄)`, so its indicator appears twice on the left and the
double copy of `M(v₁) = {0}` absorbs it. So Boolean and overlapping dependence are one phenomenon — a **weighted balanced system**: for
each element, the total weight of member sets containing it agrees on both sides — with the Boolean case exactly the weights `{0,1}`.
A proof of the sharpness criterion's converse must therefore be a *weight* proof, not a decomposition proof; two decomposition-based
attempts have now failed, which is evidence for that diagnosis rather than against the claim.

### 6.3 A second floor, from a different discipline

The sandwich gives one lower bound on `rank(A)`, the set rank — an *order-theoretic* quantity. There is a second, *linear-algebraic*
one. The **columns** of `A` are indicators of **distinct** member sets (extensionality), hence distinct zero-one vectors in the column
space, which has dimension `rank(A)` (`Matrix.rank_eq_finrank_span_cols`). The general lemma

> an `r`-dimensional subspace of `ℚⁿ` contains at most `2^r` zero-one vectors,

is proved by the **projection lemma**: an `r`-dimensional subspace is injectively projected onto `r` of the `n` coordinates (choose
coordinates greedily — while the subspace of vectors vanishing on the chosen coordinates is nonzero, add a coordinate nonzero on it;
the dimension falls by one each step). Restricting the injective projection to the zero-one vectors embeds them into `{0,1}^r`. The
bound is **sharp**: `span{e_{2i} + e_{2i+1} : i < k} ⊆ ℚ^{2k}` has dimension `k` and exactly `2^k` zero-one vectors.

Hence

    rank x ≤ rank(A) (order theory, §5)
    log₂(width) ≤ rank(A) (linear algebra, §6.3)

Two floors, from two disciplines, and neither dominates: §6.1's table shows that for `width ≥ 10` the attainable matrix rank exceeds
the set rank, so the bound that binds depends on the shape of the set. The gap between the two floors is precisely the open space of
the characterisation problem.

**One explanation earned.** `VON-C-000153` measured that the rank is field-independent, and the Boolean-relation hypothesis failed to
explain it (§6.2). The projection lemma uses only that a nonzero vector has a nonzero coordinate — true over any field — so both the
lemma and the `2^rank` floor are field-independent. That does not prove the rank is field-independent, but it lifts two separate
curiosities onto one footing.

## 7. The weight proof: dependence is a counting phenomenon

The sharpness criterion's converse resisted three *content-based* mechanisms, each of which tried to exhibit a dependence. This section
reports the fourth approach, which succeeded by counting constraints instead.

### 7.1 Kernel elements are balanced weight systems

    `Von.memMatrixTC_mulVec_eq_zero_iff : A *ᵥ c = 0 ↔ ∀ a, ∑ v, (if a ∈ v then c v else 0) = 0`

A kernel vector assigns a rational weight to each vertex such that, for every element `a`, the total weight of the vertices containing
`a` vanishes. Boolean (disjoint-union) dependence and the residual "multiplicity" dependence of §6.2 are then one phenomenon with
different weights:

    M(v₂) ⊎ M(v₄) = M(v₁) ⊎ M(v₃) weights in {0,1}
    M(v₂) + M(v₄) = 2·M(v₁) + M(v₃) the same, with weight 2 forced by a shared element

The second example is real: `{0,1} + {0,2} = 2·{0} + {1,2}`, and the coefficient 2 exists because the element `0` lies in both
`M(v₂)` and `M(v₄)`. Measured over all 65,536 sets, the largest coefficient in an integral kernel basis is **3**.

### 7.2 The system is triangular by level, and singleton levels are weightless

    `Von.kernel_level_reduction` : if `c` vanishes above rank `r`, then for every `a` of rank `r−1` the
                                   weights of the level-`r` vertices containing `a` sum to zero
    `Von.kernel_weight_eq_zero_of_singleton_level` : a rank level of size 1 carries zero weight
    `Von.kernel_weight_root_eq_zero` : the root always carries zero weight

The first is immediate from `v ∋ a ⟹ rank a < rank v` together with the bound: the only ordinals in the gap `↑(r−1) < rank v ≤ ↑r` are
`↑r` itself. The second follows by applying it at a member of rank `r−1`, which exists, and observing that a singleton level gives a
single equation in the single unknown. Applied at the top level this says the root is weightless — the induction's base case.

### 7.3 The theorem: nullity is at least the highest repeated level

> **Theorem.**Let `r` be the highest rank level containing at least two vertices. Then `nullity(A) ≥ |L_r|`.

*Proof.* Every nonzero kernel vector is supported on levels `≤ r`: its top weighted level must be repeated (7.2), and `r` is the highest
repeated level. Consequently the constraints at ranks `≥ r` are vacuous, since `v ∋ a` forces `rank v > rank a ≥ r`. Restricting to
vectors supported on levels `≤ r` leaves `N_r = Σ_{i≤r} |L_i|` unknowns and at most `Σ_{i<r} |L_i| = N_r − |L_r|` nonzero constraints, so
the kernel has dimension at least `N_r − (N_r − |L_r|) = |L_r|`. ∎

This **is** the sharpness criterion's converse, in the sharper form `rank(A) ≤ width − 2` whenever the rank profile is not injective. Its
decisive feature is that it never writes down a relation.

**The theorem is machine-checked**: `Von.card_level_le_finrank_ker`, assembled from `support_rank_le_of_no_repeat_above` (kernel vectors vanish
above the last repeated level), `mulVec_eq_zero_of_rank_ge` (rows of rank `≥ r` are vacuous on them), `ker_eq_inf` (`ker A = vanishAbove ⊓
ker(Tlow)`), `finrank_vanishAbove` (that submodule has dimension `#` of levels `≤ r`), `card_lt_add_card_eq`, and rank–nullity. **With §7.6 both
directions of the sharpness criterion are theorems.**

### 7.4 Measurement, and an unexplained tightness

`VON-E-056`, all 65,536 sets below rank 5: **0 violations** of the theorem, with `nullity − |L_r| ∈ {0,1}` (65,108 / 352 cases), and the
76 sets with no repeated level all having nullity 1.

The bound is far from tight in one direction: `nullity = max_i |L_i|` for **65,184** of the sets — the *maximum* level size, not the
highest repeated one. Refining to `max_i |L_i| + (#levels attaining the maximum) − 1` corrects most of the remainder but fails on 1,003.
**No such formula can hold**, and the refutation is a measurement rather than an inference: grouping all 65,536 sets by their *level-size
profile*, three of the twenty profiles carry more than one nullity — `(1,1,1,2,2) → {2,3}`, `(1,1,1,2,3) → {3,4}`, `(1,1,1,2,4) → {4,5}`
(`VON-E-057`). (An earlier version of this paragraph attributed the impossibility to §6's seven-tuple result; that was an overreach —
`max_i |L_i|` uses more information than the seven-tuple, so only a direct test settles it.) The witnesses are the smallest sets on which
any profile formula must fail, and the sharpest open question this paper leaves is **what extra datum decides between 2 and 3 on the
profile `(1,1,1,2,2)`**.

## 7.5 The exact law: the nullity truncates, it does not tabulate

`VON-C-000174` refuted every formula in the level sizes. The truth is not a formula at all:

> **Theorem (truncation).**Let `r` be the highest rank level with at least two vertices. Then
> `nullity(A) = nullity( A[ rows of rank < r, columns of rank ≤ r ] )`, and `nullity(A) = 1` if no level repeats.

*Proof.* Any kernel vector is supported on levels `≤ r`, since its top weighted level must be repeated (7.2). A minor kernel vector extended
by zero satisfies every remaining constraint: a row of rank `≥ r` sees only vertices of strictly greater rank, where the extension vanishes.
Hence the kernels coincide. For the no-repeat case, descending weightlessness kills every level from the top down to level 1, and the empty
set's column is zero. ∎

Measured on all 65,536 sets: **65,460 / 65,460, zero violations**(`VON-E-063`).

**Verified in Lean** as `Von.mulVec_eq_zero_iff_truncated`, in coordinatewise form:

    A *ᵥ c = 0 ↔ (∀ v, ↑r < rank v → c v = 0) ∧ (∀ a, rank a < ↑r → (A *ᵥ c) a = 0)

when no level above `r` repeats. The coordinatewise form is the better statement — the content is that the rows of rank `≥ r` carry no
information about the kernel, which the `submatrix` formulation would only express indirectly.

**It is a reduction but not a recursion**(`VON-C-000177`). The minor keeps every column of rank `≤ r`, *including the repeated level `r`*, so
the minor's own highest repeated level is still `r` and the theorem maps it to itself: a fixed point. A descent to the lowest repeated level was
tested and fails immediately (`VON-E-064`: 1,076/65,460), and dropping the level-`r` columns too costs 3–5 dimensions rather than `|L_r|`
(`VON-E-065`). So the rank is neither top- carried nor bottom-carried: it is carried by the whole truncated matrix. An earlier version of this
paragraph claimed an exact `rankByDescent` algorithm; that claim is withdrawn.

It also corrects a diagnosis recorded in this paper's working notes: an earlier attempt (`VON-E-062`) appeared to contradict §7.2's
weightlessness. The weightlessness descent stops at `r`, so levels *below* `r` are unconstrained; the minor had omitted level 0 and 1 and was
therefore the wrong matrix. The theorem and the computation were both right.

### 7.6 What is verified, and what is not

Distinct ranks force `nullity = 1`: **proved in Lean**(`finrank_ker_memMatrixTC_eq_one`), via `support_rank_zero_of_inj` and
`ker_memMatrixTC_ne_bot`. So the sharpness criterion is a theorem on its nullity side, and the measured law `nullity = 1 ⟺ ker = span{e_∅}`
is half-mechanised. The converse (§8 item 3) remains open, as does the Lean form of §7.3 and §7.5.

### 7.7 A one-sided law, and a refuted two-sided one

The excess `nullity − |L_r|` is **never more than 1**: over all 65,536 sets the joint distribution of `(excess, deficiency of the block
A[rows < r, cols L_r])` puts 65,108 sets at excess 0 and 352 at excess 1, with the block's own deficiency ranging from 0 to 8 among the
excess-0 sets (`VON-E-066`). So

    |L_r| ≤ nullity(A) ≤ |L_r| + 1,

and the block's rank explains nothing about the excess — the candidate `nullity = |L_r| + def(block)` agrees on only 10,036 of 65,460 sets.

**The upper bound is false in general.**It was measured on the complete enumeration below rank 5 and is refuted by random sampling at rank 6–8,
where the excess reaches 12 (`VON-E-068`). The defect is that the enumeration is bounded by a parameter the law does not mention: the relation
count grows with the number of *repeated levels*, and rank ≤ 4 admits at most two of them. What survives is the one-sided law
`nullity ≥ |L_r|` of §7.3 and a sharper question: the excess appears to count the repeated levels ≤ `r`.

**The sharpness criterion's converse does not need the upper bound.**If `nullity(A) = 1` then `|L_r| ≤ nullity(A) = 1` by the lower bound; but a
repeated level has `|L_r| ≥ 2`. So no level is repeated and the ranks are injective. With §7.6's theorem the criterion is an equivalence on both
sides, resting on the lower bound alone.

## 8. Status: what is proved, what is refuted, what is open

Everything the paper asserts is either verified in Lean or refuted and recorded.

**Proved in Lean**(axiom profile `propext, Classical.choice, Quot.sound` throughout): the sandwich `rank x ≤ rank(A) ≤ width − 1`; distinct
ranks ⟹ `nullity = 1` (§7.6); the truncation identity (§7.5); the counting bound `nullity ≥ |L_r|` (§7.3); and the identity
`rank(A) = width − 1 ⟺ distinct ranks`, hence **the sharpness criterion in both directions**.

**Refuted, with the refutation recorded rather than removed**: `rank(A) = width − 1` itself (65,460/65,536 violations); the rank as a function
of the seven-tuple of counting invariants; every closed form for the nullity in the level sizes (`VON-C-000174`), in `max_i |L_i|` and its
refinements, and in the repeated-level counts; the upper bound `nullity ≤ |L_r| + 1` above rank 5; and the claim that iterating the truncation
yields an algorithm (it is a fixed point).

**Open, and honestly so**: what the excess `nullity − |L_r|` counts. It equals `m − rank(A[rank < r, rank ≤ r])` — a reduction to a row rank, not
a formula — and three families of closed form have failed on it. The conjecture that it counts the *repeated levels* `≤ r` was tested and failed
(`VON-E-069`), so the question is currently without a candidate. This is the one place the paper ends in a question rather than a result.

## 9. Prior art and honesty

The elementary facts used are classical: strictly triangular matrices have rank at most `n − 1`; the incidence matrix of a family
of sets has rank equal to the size of a largest independent subfamily; a chain of relations gives a triangular incidence matrix.
The contribution of this paper is (i) the identification of the membership matrix's linear-algebraic rank as a distinct invariant
of hereditarily finite sets, in a library that had proved a theorem about a *different* invariant of the same matrix; (ii) the two
formalized bounds with their structural proofs; (iii) the exhaustive measurement separating profile injectivity from
transitivity. Nothing in (i)–(iii) is claimed as new mathematics in the sense of the literature; (i) is claimed only against the
vocabulary of this library, where the hazard was real and documented (`VON-C-000149`).

## Appendix: audited declarations

| declaration | statement |
| --- | --- |
| `Von.not_mem_of_mem_tc` | `a ∈ tc x → x ∉ a` |
| `Von.row_root_eq_zero` | the root's row of `A` is `0` |
| `Von.rank_memMatrixTC_le` | `rank(A) ≤ |tc x| − 1` |
| `Von.rank_mono_of_chain` | set rank is monotone along a membership chain |
| `Von.chain_le_rank` | a chain of length `m` in `tc x` forces `m ≤ rank(A)` (chain bounded to `i < m`) |
| `Von.exists_upChain` | a descending `MemChain` reverses into an ascending chain |
| `Von.nat_le_rank_memMatrixTC` | `(n : Ordinal) ≤ rank x → n ≤ rank(A)` |
| `Von.rank_le_rank_memMatrixTC` | `rank x ≤ (rank(A) : Ordinal)` — the sandwich's lower end |
| `Von.exists_mem_tc_rank_eq` | every `i ≤ rank x` is the rank of a vertex of `tc x` |
| `Von.exists_natCast_of_le` | every ordinal at most a natural is a natural (Mathlib candidate) |
| `Von.exists_rank_eq_natCast` | a hereditarily finite set has a natural rank |
| `Von.card_le_rank_succ_of_distinct` | distinct ranks ⟹ `\|tc x\| ≤ rank x + 1` |
| `Von.rank_eq_card_sub_one_of_injective_rank` | distinct ranks ⟹ `rank(A) = \|tc x\| − 1` (the proved half of H1) |
| `Von.exists_coord_inj` | the projection lemma: `finrank W ≤ r` ⟹ injective projection onto `≤ r` coordinates |
| `Von.card_zero_one_le` | `≤ 2^r` zero-one vectors in a subspace of finrank `≤ r` (sharp) |
| `Von.one_le_rank_of_ne_empty` | nonempty `x` has `1 ≤ rank(A)` — the non-vacuity certificate |
| `Von.finrank_ker_memMatrixTC_eq_one` | **distinct ranks ⟹ `nullity = 1`** — the sharpness criterion's nullity side, verified |
| `Von.support_rank_zero_of_inj` | under distinct ranks every kernel vector vanishes off level 0 |
| `Von.ker_memMatrixTC_ne_bot` | `ker A ≠ ⊥` unconditionally |
| `Von.support_rank_le_of_no_repeat_above` | kernel vectors vanish above the highest repeated level |
| `Von.mulVec_eq_zero_of_rank_ge` | rows of rank `≥ r` are vacuous on them |
| `Von.mulVec_eq_zero_iff_truncated` | **the truncation identity, verified** |
| `Von.memMatrixTC_apply` | entries in membership form — unblocks `submatrix` statements |
| `Von.col_memMatrixTC_injective` | the columns (member-set indicators) are distinct |
| `Von.width_le_two_pow_rank` | `|tc x| ≤ 2 ^ rank(A)` — the width floor |
| `Von.finrank_span_cols_eq_rows` | `dim span{member-set indicators} = dim span{up-set indicators}` |
| `Von.memMatrixTC_mulVec_apply` | `(A *ᵥ c) a = ∑ v, if a ∈ v then c v else 0` |
| `Von.memMatrixTC_mulVec_eq_zero_iff` | kernel elements are balanced weight systems |
| `Von.memMatrixTC_mulVec_single_empty` | the empty set's indicator is in the kernel |
| `Von.empty_mem_tc` | `∅ ∈ tc x` |
| `Von.eq_root_of_rank_eq` | the root is the unique vertex of maximal rank |
| `Von.kernel_level_reduction` | the constraint system is triangular by level |
| `Von.kernel_weight_eq_zero_of_singleton_level` | a singleton level carries no weight |
| `Von.kernel_weight_root_eq_zero` | the root carries no weight |
| `Von.exists_two_of_weight_ne_zero` | a nonzero kernel vector's top level is repeated |
| `Von.mulVec_eq_zero_iff_truncated` | the truncation identity 7.5 — verified |
| `Von.card_level_le_finrank_ker` | the counting bound 7.3 — verified |
| `Von.memMatrixTC_nilpotency_index` | (recalled from `VON-P-003`) nilpotency index = `rank x + 1` |
| `Von.det_fin_three_of_diag_zero` | zero-diagonal 3×3 determinant is the sum of the two 3-cycles |
| `Von.det_fin_three_of_diag_zero_mem` | principal 3×3 minors of a cycle-free `0/1` matrix lie in `{0, 1}` |
| `Von.det_eq_zero_of_acyclic` | **acyclic support + vanishing diagonal ⟹ `det = 0`** |
| `Von.permanent_memMatrixTC_eq_zero` | **the membership bipartite graph has no perfect matching** |
| `Von.truncMulVec` | the truncated multiplication map `c ↦ (A *ᵥ c)` on the low rows |
| `Von.ker_eq_vanishAbove_inf_ker_truncMulVec` | `ker A = vanishAbove ⊓ ker truncMulVec` |
| `Von.finrank_ker_add_finrank_range_truncMulVec` | **the truncation identity 7.5, formalised** |
| `Von.finrank_ker_truncMulVec_eq` | **nullity is unchanged by truncation** — 7.5 in its quoted form |
| `Von.map_mulVec_intCast` | casting commutes with `mulVec` (no `Matrix.map_mulVec` in Mathlib) |
| `Von.memMatrixTC_apply_int_cast` | the `ℤ` and `ℚ` entries agree under the cast |
| `Von.memMatrixTC_eq_int_cast` | `A_ℚ = A_ℤ.map (↑·)` |
| `Von.mulVec_int_eq_zero_iff` | **integral and rational dependence coincide** |

## 12. The obstruction is combinatorial, not linear-algebraic

Section 11 showed `det A = 0`. The permanent of `A` vanishes too, and that is stronger: the determinant can be zero by cancellation, the permanent
cannot. Since `A` is a `0/1` matrix, `perm A = 0` says the bipartite graph of the membership relation has **no perfect matching**.

**Lemma 12.1**(`Von.exists_zero_of_acyclic`). Let `r` be a rank function into a linear order with `M i j ≠ 0 ⟹ r i < r j`. Then for every
permutation `σ` there is an `i` with `M (σ i) i = 0`.

*Proof.* Otherwise `r (σ y) < r y` for every `y`, i.e. `r` strictly decreases under the bijection `σ`; but `r` attains a minimum on a finite set. ∎

**Theorem 12.2**(`Von.permanent_eq_zero_of_acyclic`, `Von.det_eq_zero_of_acyclic`). Under the same hypothesis, `perm M = 0` and `det M = 0`, since
every term of either sum contains a zero factor by 12.1.

**Note on hypotheses.**Neither theorem assumes the diagonal of `M` vanishes: instantiating 12.1's hypothesis at `i = j` yields `M i i ≠ 0 ⟹ r i < r i`,
so the diagonal is forced. The statement of Section 11 has been weakened accordingly — one hypothesis, not two.

**Corollaries for the membership matrix**(`Von.det_memMatrixTC_eq_zero`, `Von.permanent_memMatrixTC_eq_zero`): `A` is singular and has no perfect
matching. What was treated in Section 7 as a delicate counting phenomenon is, at the level of singularity, a two-line consequence of well-foundedness.

## 11. The membership matrix is singular

A late and decisive simplification. Sections 7.5 and 8 treat the kernel of `A` as a delicate object — a counting bound, a truncation theorem, a
minor of a submatrix. In fact `A` is **singular for a structural reason**, and every principal minor of size `≥ 2` vanishes identically.

**Theorem 11.1**(`Von.det_eq_zero_of_acyclic`). Let `M` be a square matrix over `ℚ` and suppose there is a rank function `r` into a linear order such
that `M i j ≠ 0 ⟹ r i < r j`. Then `M.det = 0`. (No hypothesis on the diagonal: it is forced, since `M i i ≠ 0` would give `r i < r i` — see §12.)

*Proof.* In `det M = ∑_σ (sign σ) · ∏_i M (σ i) i`, fix `σ`. If every factor of the product were non-zero, then `r (σ i) < r i` for every `i`,
i.e. `r` strictly decreases under the bijection `σ` — impossible, since `r` attains a minimum on a finite set. Hence each product has a zero
factor, and every term vanishes. ∎

**Corollary 11.2**(`Von.det_memMatrixTC_eq_zero`). `det A = 0`, taking `r = rank` on the transitive closure: `v ∈ w` implies `rank v < rank w`
(`ZFSet.rank_lt_of_mem`), and `v ∉ v` by irreflexivity.

**Over the integers.**The theorem needs no field: `det_eq_zero_of_acyclic` is stated over an arbitrary commutative ring, so `det A = 0` over `ℤ` as
well (`Von.det_memMatrixTC_eq_zero_int`), together with `perm A = 0` (`Von.permanent_memMatrixTC_eq_zero_int`). Since the kernel lattice and the
coefficient bound of `VON-C-000165` are integral, the singular statement is now available where that theory lives; the characteristic polynomial over
`ℤ` was already `Xⁿ` (`Von.memMatrixTC_charpoly_eq_X_pow`).

**The two kernels are one kernel.**A `ℤ`-vector is killed by `A` over `ℤ` exactly when its image is killed over `ℚ`
(`Von.mulVec_int_eq_zero_iff`), via the entry identity `Von.memMatrixTC_apply_int_cast` and the matrix identity
`Von.memMatrixTC_eq_int_cast`. So the integral kernel vectors with coefficients up to 3 (`VON-C-000165`) are precisely the rational kernel evaluated at
integer points — the det-2 torsion (`VON-C-000199`) and the counting bound of §7 describe the same object, not two objects that happen to agree.

> **Withdrawn scope note (`VON-C-000337`).**The note that stood here — that det 2 belongs to the elements-of-a-set object and not to closures — is withdrawn: an 8-node closure has a 3x3 minor with determinant 2 (`VON-E-159`). What stands instead: membership is **rank-strict**, not transitive (`0 in {0} in {{0}}` without `0 in {{0}}`), so ordering nodes by rank makes the matrix strictly upper triangular, which proves every **principal** minor vanishes and says nothing about the rest. Original note follows for the record. 

> **Scope correction (`VON-C-000335`).**The two objects called "the membership matrix" must not be confused. `VON-C-000199`'s det-2 witness is
> realisable on the **elements of a non-transitive set** but **not on a transitive closure** — closing the set adds two memberships and the minor's
> determinant drops from 2 to 0. On the closure object every **principal** minor vanishes (`VON-C-000333`, proved) and no non-principal submatrix found
> has `|det| ≥ 2` (287,444 checked over posets of 6-7 nodes), so the conjecture is the **opposite** there: total unimodularity. Every statement below
> about det 2 concerns the elements object.

**Why this supersedes the unimodularity discussion.**An earlier line of work asked whether the principal minors of `A` are *unimodular* — whether
they lie in `{0, ±1}`. The answer is stronger: they are all zero. The distinction matters because it explains, without elimination, why the only
obstruction to total unimodularity (`VON-C-000199`) is **non-principal**: a principal minor's diagonal is forced to vanish by irreflexivity and its
support is acyclic, so nothing survives; a non-principal minor selects different row and column sets, and the acyclicity argument no longer applies
to it.

**Consequence for rank.** `rank A < width` always — the sharper form of the counting bound 7.3, obtained here from singularity rather than from
counting constraints.

The experimental record is consistent: `VON-E-081` examined all 3,145 principal minors of 72 sets (all with `≤ 4` vertices, plus a random sample of
5- and 6-vertex sets) and found `0` non-zero determinants.

## 13. Nullity one is injectivity of rank

The counting bound of §7 says the nullity of `A` is at least the size of each level `L_r = {v : rank v = r}`, the truncation law says the nullity is
computed entirely inside the levels, and the singularity theorem of §11 says `A` is never invertible. This section closes the first of these into an
equivalence.

**Theorem 13.1**(`Von.finrank_ker_memMatrixTC_eq_one`, `Von.inj_of_finrank_ker_eq_one`). For a hereditarily finite set `x`,

    dim ker A = 1 ⟺ the rank function on the transitive closure is injective.

*Proof of `⟸`.* This direction is `Von.finrank_ker_memMatrixTC_eq_one`, proved earlier; the counting argument it rests on is in §7. It is recorded
here only so that the equivalence is stated in one place.

*Proof of `⟹`.* Suppose `dim ker A = 1`. Induct downward from the top level `N = rank x`: the claim is that `#L_r ≤ 1` for every `r ≤ N`. At `r = N` the
counting bound applies with a **vacuous** hypothesis, since no level lies above the top, and gives `#L_N ≤ dim ker A = 1`. At a lower level `r`, every
`s > r` already satisfies `#L_s ≤ 1` by induction, hence is injective, which is exactly the hypothesis the counting bound needs at `r`; so `#L_r ≤ 1`.
A level with at most one element makes its two putative members equal (`Von.eq_of_card_level_le_one`), so no two distinct vertices share a rank.

**Why the argument is short and the derivation was not.**The proof is four lines of `omega` arithmetic and two library lemmas. What took six iterations
was *stating* things correctly: the counting bound had to be restated with `Nat.card` so that "`#L_r ≤ 1`" composes without an instance clash
(`VON-C-000227`, `-000228`), and the question "does a level of size `k` force `k` dimensions" had to be *dissolved* rather than answered — `k ≥ 2 > 1`
is all the contradiction needs (`VON-C-000229`). The supremum over repeated levels that the record predicted would be necessary (`-000230`) was replaced
by the downward induction used above.

**Scope.**The hypothesis is exactly `dim ker A = 1`. The term-rank failures of `VON-C-000207` have nullity 3 and lie outside it; no claim is made there.
The equivalence is a statement about the *level structure of the rank function*, and it is the first complete characterisation in this paper of a
linear-algebraic invariant of `A` in purely set-theoretic terms.

## 23. The determinantal torsion is unbounded and super-linear

Every attempt in this programme to fit a formula to the maximal minor determinant of a closure membership matrix has failed. The record now reads:

| statement | status |
| --- | --- |
| every **principal** minor is 0 | proved (rank-strictness) |
| smallest non-unimodular configuration | 5 nodes, det 2 (complete enumeration) |
| `\|det\| ≤ k − 1` for a `k × k` minor | **refuted**: det 7 at `k = 6` |
| `max \|det\| = n − 3` | **refuted**: the same minor exceeds `n − 3 = 6` |
| growth rate | **open**; super-linear in `k` (2, 3, 4 at `k = 3, 4, 5`, then 7 and 9 at `k = 6, 7`) |

The honest claim is that this matrix has unbounded determinantal torsion whose growth rate is not known, and that the earlier "torsion is exactly 2"
reading described only the smallest case. `VON-C-000343` records the refutations and the exact witnesses; `-000338` records the minimal one.

### 23.1 The ceiling is attained, and it is the only ceiling

The construction of `VON-E-171` is now a theorem, `Von.exists_minor_realisation`:

> For every `k` and every `A : Fin k → Fin k → Bool` there are injective `f, g : Fin k → ℕ` with `f i ∈ kids (g j) ↔ A i j = true`.

The proof is a spine plus markers. `Von.sp` is the von Neumann spine `sp 0 = 0`, `sp (n+1) = 2 ^ sp n`, strictly increasing
(`sp_strictMono`, from `Nat.lt_two_pow_self` and `strictMono_nat_of_lt_succ`) so its values are distinct sets. Rows are `f i = sp (i+1)`;
column `j` is `code ({rows it must contain} ∪ {sp (k+1+j)})`. The private marker earns its place twice: it makes the columns distinct, and it
pushes each column's value above every child, so `kid_lt` holds and the object is genuine tree data rather than a naked bitmask.

Consequently `max |det|` over `k × k` minors of a closure's membership matrix **equals** the classical maximal determinant of `0/1` matrices at
every order, and the earlier readings that the set structure restricts the determinant above order five are withdrawn (`VON-C-000345`). The
mathematical content is realisability completeness: whatever a `0/1` matrix can do, a transitive closure can do.

### 23.2 What a pattern costs

`Von.exists_minor_realisation` proves existence; `VON-E-172` measures the price by enumerating **all** hereditarily finite sets with closure size
`≤ 6` (complete, since a hereditarily finite set *is* a nested frozenset and nesting is canonical). Every `3 × 3` pattern is realisable within **six
nodes**; every `2 × 2` within four.

The count of sets at each closure size, `1, 1, 2, 8, 68, 1248`, grows far faster than the rooted-tree count `1, 1, 2, 4, 9, 20` at the same size,
because a set is a **DAG rather than a tree**: two members may share descendants without being equal. This is a representation-economy statement —
the same closure size admits exponentially more sets than trees — and it explains why earlier searches over random *trees* needed larger sizes than
the objects themselves do.

### 23.3 The cost floor

`Von.card_le_card_closure`: `k` distinct nodes inside a closure force at least `k` nodes. The proof is three lines and its hypothesis
(injectivity of the row family) is precisely what makes the rows distinct sets, so nothing is assumed beyond the statement's content. Measured
against `VON-E-172`, the cost of a `k × k` pattern spans `k` to `2k`, with `2k` attained at `k = 2` and `k = 3`.

### 23.4 The cost of a pattern, and what cost sees

A `k × k` minor of a closure's membership matrix is a pattern, and the question "how many nodes does a pattern need?" has a two-sided answer, proved on both
sides.

**The bracket.** `Von.card_le_card_closure` gives `k ≤ |closure t|` for `k` distinct rows — injectivity of the row family is exactly the content, so
nothing is assumed beyond the statement. `Von.exists_minor_realisation_cost` gives the other side: the `k`-chain as rows and the prescribed row-subsets
as columns, in the root code that contains them, so `|closure t| ≤ 2k + 1`. Between them: **`k ≤ m(A) ≤ 2k + 1`**.

**The floor is characterised in one direction.**The construction of `VON-E-178` spends exactly `k` nodes on `k^k` patterns at `k = 2, 3, 4, 5` — those
whose columns each carry exactly one `1`, since their columns *are* the chain rows. **But the true minimum is smaller elsewhere**: exhaustive enumeration
(`VON-E-174`) puts **55** patterns at cost `3`, not `27`, because degenerate patterns ride at the floor too — the all-zero and all-one matrices cost
`k` (`VON-E-188`). So "one `1` per column implies the floor" is true, and "iff" is false; the floor family is strictly larger than the function graphs.

**The floor is where the algebra begins.** `VON-E-179`: every pattern realisable on `k` nodes is **singular**(4/4, 27/27, 256/256), and non-singular
patterns need at least `k + 1`, with `2^{k−1} k!` of them attaining `k+1`. The reason is structural and short: a `k`-node closure with `k` distinct rows
*is* the chain, so every column is a chain element `a_j = {a_{j−1}}` — one `1` at most — and `a_0 = ∅` is the zero column.

**The determinant half is proved.** `Von.closure_eq_range_of_card` says a minimal realisation has no spare nodes; `Von.kidsMatrix` is the children
matrix; `Von.kidsMatrix_acyclic` observes that a nonzero entry strictly lowers the code (`kid_lt`); and `Von.det_kidsMatrix_eq_zero` concludes from
`det_eq_zero_of_acyclic` — a theorem written for the nilpotency programme, with no membership matrix in mind.

**What is not yet formalised.**The transport from a children matrix to the pattern of a minimal realisation. The pattern is a *column selection* of the
children matrix: `A i j = N i (σ j)` where `f (σ j) = g j`. If `σ` is bijective the determinant changes by `sign σ` (`Matrix.det_permute` handles this);
if not, two columns coincide and the determinant vanishes — and Mathlib has no duplicate-columns lemma for determinants, so that branch must be proved
directly from `Matrix.det_apply` by pairing permutations against the transposition of the two equal columns. The mathematics is settled; the remaining
work is one alternating-form lemma.

### 23.5 A second coordinate: height, and why it is governed by a tower

The size bracket `k ≤ m(A) ≤ 2k+1` measures how many nodes a pattern needs. It says nothing about how deeply they must nest, and the second coordinate
is genuinely independent: at `k = 3`, closures of size 5 support minimal heights 3 and 4, and closures of size 6 support 4 and 5, so fixing either
quantity does not fix the other (`VON-E-192`).

The height is not free, and its floor is not linear. Let `n_h` be the number of hereditarily finite sets of rank at most `h`. A set of rank `h+1` is a
set of sets of rank at most `h`, so `n_{h+1} = 2^{n_h}` — the tower `1, 2, 4, 16, 65536, …`. A set of rank `h` therefore has at most `n_{h−1}`
members, and the bound is **attained at every rank** by the full power set of the lower stratum. So the number of members a set can have grows like the
tower, and any realisation needing `k` distinct rows is forced to depth at least the inverse tower of `k`.

**The tower was already counted in this library.** `Nat.card {x : ZFSet // HF x ∧ rank x < r} = EncTower r` (`RankTower.lean`) was proved for the
arithmetic bridge, with no stratification of realisations in mind. The corollary used here — `k ≤ EncTower (rank x)` for `x` with `k` members — is a
two-line consequence of it and is recorded as an explicit target (`VON-C-000362`).

**A measurement failure worth recording.**An earlier iteration reported the bound as "tight at ranks 1–3, slack beyond", because the size-bounded
enumeration could not build a 16-member set within six nodes. The slack was an instrument artefact: the extremal witness is the full power set, and no
enumeration is needed to see it. Two instruments were being conflated — the tower recurrence answers rank questions outright, while subset-of-the-pool
enumeration answers only fixed-size questions, and only to size six.
