# VON-P-002 — The Ackermann code as a bridge between hereditarily finite sets and arithmetic

**Kind:** formalization report
**Status:** draft, complete for the stated results
**Toolchain:**Lean 4 (`leanprover/lean4:v4.36.0`), Mathlib pinned at `v4.36.0` (`fc4f59e5`)

## Abstract

We describe a machine-checked dictionary between structural operations on hereditarily finite sets and
arithmetic operations on a single natural number, the Ackermann code

    A(S) = Σ_{x ∈ S} 2 ^ A(x).

On the side of operations the correspondence is exact for one invariant and coarser for another: the
Ackermann code carries the **additive** structure exactly (disjoint union is `+`, intersection and
*inclusion* are bitwise `&&&`, difference is `−`, symmetric difference is `^^^`, equality of sets is equality
of codes), while **cardinality** — which is the popcount of the code — carries the multiplicative and
exponential ones (`|S × T| = |S|·|T|` and `|T^S| = |T|^|S|`). Neither invariant subsumes the other. We emphasise two results that are easy to state wrongly. First, the subset relation
corresponds to *bitwise containment*, not to the numeric order: `A S ≤ A T` is implied by `S ⊆ T` but does
not reflect it — and it does reflect it **exactly on the families totally ordered by inclusion**, so the
numeric order is meaningful on chains and nowhere wider (§4.1). Second, the set-theoretic rank is related to the code by an iterated logarithm, and we
establish this as a two-sided bound, `T (rank x) ≤ A x < T (rank x + 1)` for the tower of twos `T`, from
which the rank is recovered as the largest tower fitting below the code. Finally we record a computable
presentation: Mathlib's quotient `Finsets` of extensional prelists is in bijection with the hereditarily
finite sets, on the pure (atom-free) fragment.

None of this mathematics is new. The code is Ackermann's (1937); the bitwise dictionary is essentially
the definition read correctly; the rank bound is folklore. The contribution is that these statements are
machine-checked against a pinned toolchain, that the correct statements are separated from plausible wrong
ones, and that the wrong ones come with counterexamples.

## 1. Motivation

A finite set and a natural number are usually treated as different kinds of object. The recursive
Ackermann code makes them interchangeable: it is a bijection between the hereditarily finite sets and `ℕ`.
The interesting question is not whether such a bijection exists — it does — but *which structure survives
the translation*, and in which direction.

There are three distinct ways structure can pass through a bijection, and they are frequently conflated:

1. **Operations commute.**An operation on sets becomes an operation on numbers, exactly.
2. **Order is preserved**(but perhaps not reflected).
3. **Invariants transfer**, possibly with a distortion that must be measured.

This report separates the three for the Ackermann code, because in each case the naive expectation is
wrong in an instructive way, and one of them (the order) is wrong in a way that cost two conjectures.

## 2. The code and its inverse

For a hereditarily finite set `S`, define

    A(∅) = 0, A(S) = Σ_{x ∈ S} 2 ^ A(x).

The code is defined by well-founded recursion along membership, since each `A(x)` with `x ∈ S` is needed
first. Membership strictly decreases the code — `x ∈ S → A x < A S` — which is the only structural fact
the inductions in this report require, and which we use repeatedly as the induction measure.

The inverse decodes a natural number one bit at a time:

    dec(n) = { dec(i) : the i-th bit of n is set }.

Then `A(dec n) = n` and `dec (A S) = S`, so

    A : {x : ZFSet // x is hereditarily finite} ≃ ℕ.

**Declaration.** `Von.ackermannEquiv : ℕ ≃ {x : ZFSet.{u} // ZFSet.HF x}` — verified.
Supporting: `Von.enc_injective`, `Von.enc_decAux`, `Von.enc_lt_enc_of_mem`, `Von.enc_surjective`.

The map is `noncomputable`: the set-level definition quantifies over a finiteness witness and extracts a
finite vertex set by choice. A computable presentation is available separately (§6).

## 3. The dictionary on operations

Write `A S = Σ_{x ∈ S} 2^{A x}`. Every operation below is read off the binary expansion.

| set-theoretic | code-theoretic | declaration |
| --- | --- | --- |
| `S ⊔ T` (disjoint union) | `A S + A T` | `Von.enc_union` — verified |
| `S ∪ {x}` (`x ∉ S`) | `A S + 2 ^ A x` | `Von.enc_union_singleton` — verified |
| `S ∩ T` | `A S &&& A T` | `Von.enc_inter` — verified |
| `S \ T` | `A S − A (S ∩ T)` | `Von.enc_diff` — verified |
| `S △ T` | `A S ^^^ A T` | `Von.enc_symmDiff` — verified |
| `S ⊆ T` | `A S &&& A T = A S` | `Von.subset_iff_land_eq` — verified |
| `S = T` | `A S = A T` | `Von.enc_injective` — verified |

Three operations are **not** in this table, and the reason is a division of labour between two invariants.
Cardinality — the number of set bits of the code — is multiplicative and exponential, while the code is
additive:

| set-theoretic | code | cardinality |
| --- | --- | --- |
| disjoint union `S ⊔ T` | `A S + A T` (exact) | `\|S\| + \|T\|` |
| intersection `S ∩ T` | `A S &&& A T` (exact) | — |
| product `S × T` | no simple expression | `\|S\| · \|T\|` (`Von.card_elems_prod`) |
| function space `T ^ S` | no simple expression | `\|T\| ^ \|S\|` (`Von.card_elems_funs`) |

The empty cells are informative. `A (S × T)` *is* determined by `A S` and `A T` — the code is injective — but
it is not expressible through `+`, `&&&`, `−`, `^^^` applied to them, because a pair's code depends
nonlinearly on both factors. So the two invariants split the arithmetic: the code is the additive one,
cardinality the multiplicative and exponential one, and neither subsumes the other.

Two remarks on shape. Union is additive for **disjoint** sets, and in general satisfies

    A (S ∪ T) + A (S ∩ T) = A S + A T (`Von.enc_union_add_inter` — verified),

which is inclusion–exclusion. It is proved from a stronger statement, that *any* weight `w : ZFSet → ℕ` on
a hereditarily finite set satisfies `Σ_{S∪T} w + Σ_{S∩T} w = Σ_S w + Σ_T w`
(`Von.sum_elems_union_add_inter`), of which the code row is the instance `w y = 2 ^ A y`. The additive form
is deliberate: over `ℕ` the subtracted form silently truncates. And `S \ T` is expressed with `A(S ∩ T)` rather than `A T` because `A` is a sum of powers: the
"subtraction" is set subtraction of exponents, not of codes.

The row for `⊆` is the subject of §4.

## 4. Order: inclusion is bitwise, not numeric

It is tempting to conjecture that the numeric order on codes corresponds to inclusion: that
`A S ≤ A T` iff `S ⊆ T`. **Both directions of that conjecture are false in the form one expects**, and the
failure identifies the correct statement.

*Implied but not reflecting.* `S ⊆ T` does imply `A S ≤ A T`, because `A T` is a sum of positive powers
over a superset of the summands of `A S`. (`Von.enc_mono`; strict for proper inclusion,
`Von.enc_lt_enc_of_ssubset`, which follows from injectivity rather than from an estimate.) But the
converse fails: with `S = {∅}` and `T = {{∅}}`,

    A S = 2 ^ A ∅ = 2 ^ 0 = 1, A T = 2 ^ A {∅} = 2 ^ 1 = 2,

so `A S ≤ A T`, while `∅ ∈ S` but `∅ ∉ T`, so `S ⊄ T`. (`Von.enc_mono_not_reflect` — verified.)

*The correct statement.* Inclusion is not the numeric order; it is the **bitwise** order:

    S ⊆ T ↔ A S &&& A T = A S.
    (`Von.subset_iff_land_eq` — verified.)

The proof is immediate once `enc_inter` is available: subset means `S ∩ T = S`, and `A (S ∩ T) = A S &&& A T`.
The content is in the diagnosis of why `≤` was wrong: `A` is a sum of powers, so `≤` compares *magnitudes*
while `⊆` compares *sets of exponents* — and `&&&` compares sets of exponents. In the counterexample,
`1 &&& 2 = 0 ≠ 1`.

This distinction is not pedantry. It is the difference between a dictionary that is exact (bitwise) and
one that merely loses information in a controlled way (numeric). Every row of the table in §3 is exact;
the numeric order is the one relation that has no *unrestricted* set-theoretic meaning.

### 4.1 Where the numeric order does mean inclusion: chains, exactly

The numeric order is not meaningless everywhere. It reflects inclusion **exactly on the families totally
ordered by inclusion**:

    (∀ S, T ∈ F, A S ≤ A T → S ⊆ T) ↔ (∀ S, T ∈ F, S ⊆ T ∨ T ⊆ S)
    (`Von.reflects_iff_chain` — verified.)

*Proof.* `A` is monotone (`enc_mono`) and injective. On a chain, if `A S ≤ A T` and `S ⊄ T` then chain-hood
gives `T ⊂ S`, so `A T ≤ A S`; hence `A S = A T` and `S = T` by injectivity — a contradiction. Conversely an
incomparable pair fails in one direction, since `≤` is total. ∎

An earlier version of this report stated the correct domain as "ordinals, and nothing wider"
(`VON-C-000019`). That was **too narrow in its characterisation and too generous in its conclusion**:
ordinals reflect *because they are a chain*, not because they are ordinals, and every chain does — including
chains of non-ordinals such as `{∅} ⊂ {∅, {{∅}}}` (codes `1 < 5`). So the ordinal hypothesis was sufficient and
far from necessary, and the statement "on ordinals and on nothing wider" was simply wrong about the extent.

**Closure-indexed form, and what the chains are.** `Von.enc_reflects_iff_chain` restates the equivalence for vertices of a
transitive closure (`Von/SetTheory/EncInclusion.lean`); it is the same theorem as `Von.reflects_iff_chain` and claims no
novelty. Applying it to closures gives a measurement (`VON-E-037`, all 65,536 sets below rank 5, 0 violations): the only
closures that are `⊆`-chains are the von Neumann numerals — exactly one per width, codes `0, 1, 3, 11, 2059` for widths
1–5. So `enc` is an order embedding **precisely on the numerals**, and the reflection theorem's "every chain does" becomes
sharp once the chains are classified. One half of that classification is proved: a `⊆`-chain closure consists of transitive
sets (`Von.subset_of_mem_of_chain`, `Von.transitive_of_chain`), because `v ⊆ y` together with `y ∈ v` would make `y ∈ y`,
which rank forbids. The remaining step — a transitive vertex of a `⊆`-chain is an ordinal — is scoped against Mathlib's
`ZFSet.IsOrdinal` API (`subset_iff_eq_or_mem`, `mem_trichotomous`), which supplies the bridge from `⊆` to `∈` once
ordinality is known.

Correspondingly, the earlier refutations (`VON-C-000016` for all sets, `VON-C-000018` for transitive sets) are
now corollaries rather than surprises: neither family is a chain, so both must fail, and the specific
counterexamples were never needed to see why.

### 4.2 Which closures are chains: the numerals, exactly

§4.1 says the numeric order reflects inclusion exactly on chains. The natural question is which hereditarily
finite `x` have `tc x` totally ordered by inclusion. The answer is exact:

    (tc x is a ⊆-chain) ↔ (x = vNum n for some n)
    (`Von.exists_vNum_iff_subset_chain` — verified.)

Composing with §4.1:

    A reflects inclusion on tc x ↔ x is a von Neumann numeral
    (`Von.enc_reflects_iff_vNum` — verified.)

Both directions are nontrivial, and they fail for different reasons on general sets.

*Numerals are chains.* The closure of `vNum n` is the **interval of numerals** `{vNum 0, …, vNum n}`
(`Von.mem_tc_vNum`: `w ∈ tc (vNum n) ↔ ∃ i ≤ n, w = vNum i`), and the numerals are nested
(`Von.vNum_mono`: `i ≤ j → vNum i ⊆ vNum j`); hence any two members are comparable (`Von.subset_chain_vNum`).

*Chains are numerals.* This is the direction with content, and it is where `rank` does real work
(`Von.exists_vNum_of_chain`, `VON-C-000130`): on a chain closure every vertex is `(rank v).toZFSet`
(`Von.eq_rank_toZFSet_of_chain`), hence an ordinal (`Von.isOrdinal_of_chain`), hence comparable as *members*
(`Von.comparable_of_chain_ordinals`), which is the numeral condition.

The step that is easy to get wrong is "no holes". If `v` is a vertex and `b < rank v`, one wants `b.toZFSet ∈ v`;
the tempting argument — that `b.toZFSet ⊆ v` without membership is absurd — **does not close**: a proper subset of
a finite set is perfectly consistent with non-membership. What closes it is that `rank` is a *supremum*:
`ZFSet.lt_rank_iff` gives a member `w ∈ v` with `b ≤ rank w`; then `b = rank w` puts `b.toZFSet = w ∈ v`, while
`b < rank w` puts `b.toZFSet ∈ (rank w).toZFSet = w ⊆ v`. Two cases, and the characterisation follows.

*Hereditarily finite ordinals, without `vNum`.* The numeral in the statement is not essential: `vNum` can be replaced by
Mathlib's own predicate, giving

    A reflects inclusion on tc x ⟺ x is a hereditarily finite ordinal
    (`Von.enc_reflects_iff_isOrdinal` — verified.)

The bridge is that **the hereditarily finite ordinals are exactly the numerals**
(`Von.exists_vNum_iff_isOrdinal`), proved through `Von.isOrdinal_of_mem_tc` (members of the closure of an ordinal are
ordinals) and `Von.subset_chain_of_isOrdinal` (ordinals are totally ordered by `⊆`,
`ZFSet.IsOrdinal.subset_total`). With the ordinal form in hand, the counterexamples of
`VON-C-000018` (transitive sets) and the general-set failures are the same phenomenon: neither family consists of ordinals, so
neither can be a chain. We note that Mathlib already has `IsOrdinal.toZFSet_rank_eq`, `isOrdinal_iff_range` and
`Ordinal.toZFSetIso`; three of the four lemmas here are corollaries of those. What Mathlib does not have is `A`'s behaviour,
which is what this section is about.

*The hypothesis can be weakened.* "Closure is a `⊆`-chain" is a *pairwise* condition. An *elementwise* one suffices: every
vertex is a transitive set,

    (∀ v ∈ tc x, ∀ y ∈ v, y ⊆ v) ⟺ x is a von Neumann numeral
    (`Von.transitive_vertices_iff_vNum` — verified.)

No two vertices are compared, so nothing order-theoretic survives in the hypothesis. The proof is a rank induction: a member of
`v` has lower rank and is therefore already a numeral, transitivity of `v` makes the index set `{k : vNum k ∈ v}` downward closed,
and a downward-closed finite subset of `ℕ` is an initial segment. The three characterisations now read

    2E = width(width−1) ⟻ (closure is a chain) ⟻ (every vertex transitive)

with ⟻ meaning "implied by, and equivalent for hereditarily finite sets", each strictly weaker in shape than the last: quantitative,
then pairwise, then elementwise.

*What this is not.* Nothing here is new mathematics: it is the standard identification of hereditarily finite
ordinals with numerals, read through the encoding. What is new is that the reflection property of `A` is now
characterised by the project's own chain predicate with no hypothesis left over — the measurement of experiment
`VON-E-037` (all 65,536 sets below rank 5; codes `0, 1, 3, 11, 2059` at widths 1–5) is now a theorem.

## 5. Rank is the iterated logarithm of the code

Define the tower of twos

    T 0 = 0, T (r + 1) = 2 ^ (T r),

i.e. `0, 1, 2, 4, 16, 65536, …`. Then for a hereditarily finite `x` of rank `r`,

    T r ≤ A x < T (r + 1).
    (`Von.EncTower_le_enc_lt` — verified.)

*Lower bound.* By induction on the code. If `r ≥ 1`, the rank is the supremum of `rank y + 1` over
`y ∈ x`, so some `y ∈ x` has `rank y ≥ r − 1`; this is the contrapositive of the characterisation
`rank x ≤ o ↔ ∀ y ∈ x, rank y < o`. Induction gives `T (rank y) ≤ A y`, and `A y` is a set bit of `A x`,
so `2 ^ A y ≤ A x`, whence `T r = 2 ^ (T (r−1)) ≤ 2 ^ A y ≤ A x`.

*Upper bound.* The set bits of `A x` are exactly the codes of the elements of `x`; each element has rank
`< r`, so each code is `< T r` by induction, and a number whose set bits all lie below `N` is at most
`Σ_{i < N} 2 ^ i = 2 ^ N − 1`. Hence `A x < 2 ^ (T r) = T (r + 1)`.

*Consequence.* Since `T` is monotone, the two bounds say

    T s ≤ A x ↔ s ≤ rank x,
    (`Von.rank_eq_largest` — verified.)

so the rank is recovered from the code as the largest tower that fits beneath it, and also as the smallest
whose successor tower clears it. This is an equality of invariants, not an estimate.

*Sharpness.* The bound cannot be improved uniformly: the transitive chain `∅, {∅}, {{∅}}, …` has
`rank = r` and `A = T r` simultaneously at every height. (`Von.chain_rank`, `Von.chain_enc`,
`Von.EncTower_rank_tight` — verified.)

**Recording a near-miss.**Earlier in the programme this record existed in the weaker form
"`T (rank x) ≤ A x`, attained at every height", and an accompanying note claimed the stronger "`rank x` is
the largest `r` with `T r ≤ A x`" *before* the upper bound was proved. The claim was true but unjustified
at the time; the direction of writing was wrong, not the mathematics. It is worth stating because the
lower bound alone does **not** give the "largest `r`" reading — monotonicity of `T` means a lower bound
only shows the rank is at most the largest admissible `r`.

### 5.1 Counting: the tower is the size of a hierarchy level

The two-sided bound has a counting consequence that explains *why* the tower is sharp. The sets of rank
below `r` are exactly the codes below `T r`:

    rank x < r ↔ A x < T r (`Von.rank_lt_iff_enc_lt`)

so they form an initial segment of `ℕ`, and there are exactly `T r` of them:

    |{x : rank x < r}| = T r (`Von.card_hfRankLt`, via `Von.hfRankLtEquivFin`).

The tower is therefore a *cumulative* count and its increments are the level sizes:

    |{x : rank x = k}| = T (k+1) − T k (`Von.card_hfRankEq`)

i.e. `1, 1, 2, 12, 65520, …` for `k = 0,1,2,3,4`. The identification is made by matching sets of rank `k` with
the codes in `[T k, T (k+1))`; `VON-E-004` recomputes the same table from the codes alone as an independent
check.

Since the hereditarily finite sets of rank below `r` are precisely the members of the von Neumann level
`V_r`, this says

    |V_r| = T r.

The tower's recurrence `T (r+1) = 2 ^ (T r)` is therefore not an artifact of the encoding: it *is* the
cardinality recurrence of the cumulative hierarchy, `|V_{r+1}| = 2 ^ |V_r|`. The Ackermann bijection
`ℕ ≃ V_ω` respects the stratification exactly — the first `T r` numbers are the first `r` levels — which is a
structural statement about the encoding rather than an estimate.

Levels: `|V_1| = 1`, `|V_2| = 2`, `|V_3| = 4`, `|V_4| = 16`, `|V_5| = 65536`.

## 6. A computable presentation

The code above is `noncomputable`. A computable presentation exists in Mathlib: the inductive type
`Lists' α true` of extensional prelists, the setoid `Lists.Equiv`, and the quotient `Finsets α`. What
Mathlib does not contain is any map into `ZFSet`. We supply it.

Defining the interpretation structurally — `atom a ↦ f a`, `nil ↦ ∅`, `cons' a l ↦ insert (A a) (A l)` — is
immediate; making it descend to the quotient is not, because `Lists.Equiv` and `Lists'.Subset` are declared
in a `mutual` block, so `induction` is unavailable on either and after `cases` the constructor's implicit
arguments are inaccessible. The route through is to never destruct a derivation: the elementwise
characterisation

    Subset l₁ l₂ → ∀ a ∈ l₁.toList, ∃ a' ∈ l₂.toList, Equiv a a'
    (`Von.subset_mem` — verified)

is proved by `cases` using only the hypotheses, and both halves of the equivalence statement follow from
it (`Von.bridge`).

On the pure fragment — no atoms — the interpretation is a bijection:

    Finsets PEmpty ≃ {x : ZFSet // x is hereditarily finite}
    (`Von.finsetsEquivHF` — verified.)

Injectivity is `Von.inj_aux`; surjectivity is `Von.Finsets.toZFSet_surjective_on_hf`. The hypothesis
`PEmpty` is load-bearing and cannot be dropped: an `atom a` is `Equiv` only to itself, so if `f a`
coincides with a set buildable without atoms, an atom and a prelist are distinct quotient elements with
the same image. So the equivalence is a statement about *pure* sets, and the general statement is false
rather than unproved.

## 7. Significance

The dictionary makes the Ackermann code usable as a *reasoning instrument* rather than a curiosity:

* Set identities can be proved by bit arithmetic, and vice versa. The rows of §3 are exactly the
  rewriting rules needed to move a finite-set goal into `Nat` and back.
* Inclusion reduces to a bitwise test, so subset goals become `&&&` computations.
* Rank, a genuinely recursive invariant, is recovered from a number by iterated logarithm — the same
  function measuring the depth of a binary representation. This is the precise form of the intuition
  that the code "compresses the membership tree into bits at a log-cost per level".
* The code composes with the set/graph half of the library: the membership graph of `x` determines `A x`
  through the collapse, so graph invariants and codes can be compared.

## 8. Limits and novelty

**Novelty: none claimed.**The recursive code is Ackermann's (1937); that finite sets are in bijection
with `ℕ` via a hereditary encoding is textbook; the bitwise reading of the dictionary is the definition of
the code read correctly; the tower bound is folklore, as is the chain witnessing sharpness. Mathlib
contains the *flat* encoding (`Nat.bitIndices`, `Finset.equivBitIndices`) but not the recursive one, so
absence from Mathlib is not evidence of novelty and we do not treat it as such.

What this report does claim: the statements are verified against a pinned toolchain; the correct forms are
distinguished from plausible wrong ones (`A S ≤ A T ↔ S ⊆ T` is false in both directions as usually
stated); the wrong forms carry machine-checked counterexamples; and the obstruction in §6 is documented
rather than hidden behind a `sorry`.

**Limitations.**(i) The results are all about hereditarily finite sets; nothing extends to infinite sets.
(i′) The report's central claim had to be *refined* twice during development: "the code preserves structure"
became "the code preserves the additive structure, cardinality the multiplicative", and "the rank is the
iterated logarithm" became a two-sided bound whose upper half was initially asserted without proof. Both
corrections are in the body; a reader should treat the tables, not the prose, as the statement of record.
(ii) The `noncomputable` definition of `A` means the code cannot be evaluated without a computable
witness; §6 supplies one only on the pure fragment. (iii) We have not investigated the computational
complexity of decoding, which the iterated-logarithm bound suggests is relevant.

## 9. Open questions

Several questions from earlier revisions of this report are now settled and are recorded here rather than
deleted, because the way they were settled is instructive.

1. **Decoding cost.** `T (rank x) ≤ A x < T (rank x + 1)` brackets the code by towers, so the number of bits
   grows at least as a tower in the rank. The exact cost of computing `dec n` from `n` remains open.
2. ~~Where is the numeric order meaningful?~~**Answered, and the original answer was wrong.**It reflects
   inclusion exactly on the `⊆`-chains (`Von.reflects_iff_chain`, `VON-C-000046`), which is far wider than
   ordinals: ordinals are merely the best-known example of a chain. Unrestricted, `≤` never reflects except
   against a partner the set is comparable with. The correct *unconditional* code-side counterpart of inclusion
   is not `≤` but `&&&` (`VON-C-000017`).
3. ~~Are codes of transitive sets order-reflecting?~~**Refuted.**Exhaustively, 301 of 1296 transitive
   pairs disagree (`VON-E-002`); the repair is "ordinal", not "transitive".
4. ~~The code is tower-larger than the graph?~~**Refuted**(`VON-C-000023`). The corrected statement is a
   *chain* of three inequalities, and it matters which link does the work:

       T (rank x) ≤ A x < T (rank x + 1) ≤ T (|tc x|)

   Links 1–2 are the rank characterisation itself (`rank_lt_iff_enc_lt` is an iff, so it bounds the code from
   both sides at `r = rank x`). Link 3 is `rank_succ_le_card_tc` plus monotonicity. So the "sandwich"
   `T (rank x) ≤ A x < T (|tc x|)` is *not* independent information about the code: the upper side follows from
   link 2, and the width `|tc x|` never constrains the code beyond what the rank already does. This is a
   correction of an earlier draft, which presented the width form as a bound on the code — see
   `VON-C-000043`. What the width *does* add is an interpretation: the gap between `rank x + 1` and `|tc x|`
   measures how much wider than a chain the canonical graph is, and that width is itself sharply bounded
   (`|tc x| ≤ 1 + T (rank x)`, `VON-C-000042`).
5. **Relations and functions.** `funs S T` is now counted and the function-graph ↔ function equivalence is
   established (`Von.funsEquivFun`), but composition of relations is not formalized — Mathlib's `ZFSet` layer
   has `IsFunc`, `funs` and `map` but no relational composition, so that is new infrastructure.
6. **The graph-theoretic form of the counting theorem.**That exactly `T r` rooted extensional accessible
   acyclic graphs of height below `r` exist, up to rooted isomorphism, follows from §5.1 across the Mostowski
   bridge but is not separately formalized.

## 10. Reproduction

    lake build -- public library only (defaultTargets = ["Von"])
    python3 Scripts/gate.py -- build, import separation, no sorry, axiom audit
    lake exe von-enumerate -- the experimental tables of VON-E-001

The gate checks four properties: the public library builds without the research workspace; `Von/` imports
no `Research/` module; `Von/` contains no `sorry` or `admit`; and every audited declaration depends only on
`propext`, `Classical.choice`, `Quot.sound`.

## Appendix — declaration table

All declarations below are in the public library, are fully verified, and (where audited) depend only on
`propext, Classical.choice, Quot.sound`.

| declaration | statement (informal) |
| --- | --- |
| `Von.ackermannEquiv` | `ℕ ≃ {x // HF x}` |
| `Von.enc_injective` | `A S = A T → S = T` |
| `Von.enc_lt_enc_of_mem` | `y ∈ x → A y < A x` |
| `Von.enc_decAux` | `A (dec n) = n` |
| `Von.enc_surjective` | every `n` is a code |
| `Von.enc_eq_sum_codes` | `A x = Σ_{i ∈ codes x} 2 ^ i` |
| `Von.enc_union` | `A (S ⊔ T) = A S + A T` |
| `Von.enc_union_singleton` | `A (S ∪ {x}) = A S + 2 ^ A x` |
| `Von.enc_inter` | `A (S ∩ T) = A S &&& A T` |
| `Von.enc_diff` | `A (S \ T) = A S − A (S ∩ T)` |
| `Von.enc_symmDiff` | `A (S △ T) = A S ^^^ A T` |
| `Von.subset_iff_land_eq` | `S ⊆ T ↔ A S &&& A T = A S` |
| `Von.enc_mono` | `S ⊆ T → A S ≤ A T` |
| `Von.enc_lt_enc_of_ssubset` | `S ⊂ T → A S < A T` |
| `Von.enc_mono_not_reflect` | `∃ S T, A S ≤ A T ∧ ¬ S ⊆ T` |
| `Von.EncTower_le_enc` | `rank x = r → T r ≤ A x` |
| `Von.enc_lt_EncTower_succ_aux` | `rank x = r → A x < T (r + 1)` |
| `Von.EncTower_le_enc_lt` | both bounds together |
| `Von.rank_eq_largest` | `T s ≤ A x ↔ s ≤ rank x` |
| `Von.EncTower_rank_tight` | the bound is attained at every height |
| `Von.chain_rank`, `Von.chain_enc` | the chain has `rank = r`, `A = T r` |
| `Von.enc_nat_succ` | `A (V(n+1)) = A (V n) + 2 ^ A (V n)` |
| `Von.subset_mem` | elementwise characterisation of `Subset` |
| `Von.bridge` | `A` respects `Lists.Equiv` |
| `Von.Finsets.toZFSet` | the map `Finsets α → ZFSet` |
| `Von.finsetsEquivHF` | `Finsets PEmpty ≃ {x // HF x}` |

### Added after the first draft

| declaration | statement (informal) |
| --- | --- |
| `Von.subset_iff_land_eq` | `S ⊆ T ↔ A S &&& A T = A S` |
| `Von.enc_mono_not_reflect` | `≤` does not reflect inclusion |
| `Von.EncTower_le_enc_lt` | `T (rank x) ≤ A x < T (rank x + 1)` |
| `Von.rank_eq_largest` | `T s ≤ A x ↔ s ≤ rank x` |
| `Von.enc_lt_EncTower_succ_aux` | the upper bound, by induction through `codes` |
| `Von.card_hfRankLt` | `\|{x : rank x < r}\| = T r` |
| `Von.rank_decAux_lt_iff` | `rank (dec n) < r ↔ n < T r` |
| `Von.ordinal_subset_iff_code_le` | on ordinals, `⊆` and `≤` agree (an instance of the next row) |
| `Von.reflects_iff_chain` | **numeric order reflects inclusion exactly on the `⊆`-chains** |
| `Von.reflects_of_chain` | every chain reflects |
| `Von.Dec`, `Von.enc_Dec` | the set coded by `n`, and its code |
| `Von.reflects_iff_eq_empty` | one-sided reflection holds only for `∅` |
| `Von.card_eq_bitIndices_length` | cardinality is popcount |
| `Von.enc_union_add_inter` | `A (S ∪ T) + A (S ∩ T) = A S + A T` |
| `Von.sum_elems_union_add_inter` | inclusion–exclusion for any additive weight |
| `Von.card_union_add_card_inter` | `\|S ∪ T\| + \|S ∩ T\| = \|S\| + \|T\|` |
| `Von.card_elems_prod` | `\|S × T\| = \|S\| · \|T\|` |
| `Von.card_elems_funs` | `\|T ^ S\| = \|T\| ^ \|S\|` |
| `Von.funsEquivFun` | function graphs ≃ functions |
| `Von.enc_lt_EncTower_card_tc` | `A x < T (\|tc x\|)` |
| `Von.nilpotency_sandwich` | nilpotency index, tower height, graph size in one statement |
| `Von.currying_card` | `\|U^(S×T)\| = \|(U^T)^S\|` — different sets, equal cardinality |
| `Von.card_hfRankEq` | `\|{x : rank x = k}\| = T (k+1) − T k` — level sizes |
| `Von.enc_lt_EncTower_succ_rank` | `A x < T (rank x + 1)` — the code bound from rank alone |
| `Von.EncTower_succ_le_succ_tower` | `T (r+1) ≤ T (1 + T r)` — why width bounds cannot beat it |
| `Von.card_tc_le_succ_tower` | `\|tc x\| ≤ 1 + T (rank x)` — sharp width bound (graph result) |

The categorical development built on these rows — composition of function graphs, the isomorphism ↔ bijection
characterization, and the count `\|Aut S\| = \|S\|!` — is reported separately in `VON-P-004`. Its main
consequence for this paper is the table in §4.1: `A` distinguishes strictly more than isomorphism, and
`popcount` strictly less.

## References

* W. Ackermann, *Die Widerspruchsfreiheit der allgemeinen Mengenlehre*, Math. Annalen 114 (1937).
* Mathlib, `Mathlib/SetTheory/ZFC/` (`ZFSet`, rank, ordinals) and `Mathlib/SetTheory/Lists.lean`
  (prelists, `Lists.Equiv`, `Finsets`), pinned at `v4.36.0`.
* Project records: `VON-C-000002` (bijection), `VON-C-000006` (rank/tower), `VON-C-000012` (operations),
  `VON-C-000013` (computable presentation), `VON-C-000015`–`000017` (order, refutation, bitwise answer).