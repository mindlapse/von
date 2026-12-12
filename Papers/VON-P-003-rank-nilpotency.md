# Set rank is the nilpotency index of the membership matrix

**Von preprint VON-P-003** — formalization report
**Status:** draft, complete for the results it states
**Lean sources:** `Von/SetTheory/TransitiveClosure.lean`, `Von/SetTheory/CanonicalGraph.lean`,
`Von/LinearAlgebra/WalkMatrix.lean`, `Von/LinearAlgebra/MembershipMatrix.lean`
**Verification:**Lean `v4.36.0`, Mathlib `v4.36.0`; axiom audit in `Scripts/AxiomAudit.lean`

---

## Abstract

Three disciplines assign one number to a hereditarily finite set `x`. Set theory calls it the
**rank**; graph theory calls it the length of the **longest path** in the membership graph; linear
algebra calls it one less than the **nilpotency index** of the `0/1` membership matrix. We prove the
third identification, which completes the triangle: over a semiring of characteristic zero, the
nilpotency index of the membership matrix of `x` is exactly `rank x + 1`.

Two points are worth reporting beyond the identity itself. First, the statement is *false* for the
natural-looking version in which the matrix is indexed by an arbitrary witness of hereditarily
finiteness — the index is a supremum over vertices, so junk of large rank inflates it — and we give
the counterexample. The theorem must be stated on the **transitive closure**, whose witness
independence we also prove. Second, the lower bound needs no walk enumeration: a chain of length `k`
bounds a matrix entry below by its own monomial term, which is enough.

## 0. A caution about the word "rank" (added after `VON-P-013`)

This paper proves that the **nilpotency index** of the membership matrix of `x` equals `rank x + 1`. It does **not** say anything
about the **linear-algebraic rank** of that matrix, and the obvious inference from this paper's title is false: `VON-P-013` shows
`rank(A) ≤ |tc x| − 1`, with equality only when the rank profile is injective — 65,460 of the 65,536 sets below rank 5 fail the naive
`rank(A) = width − 1`, and the matrix rank is not determined by any counting invariant at all. Two invariants of one matrix, one
name, one theorem: readers should take the word "rank" in the title in its set-theoretic sense only.

## 1. Motivation

A representation is useful when a difficult invariant of one kind becomes an easy invariant of
another. Rank is the standard measure of the complexity of a set: it is the height of the set in the
cumulative hierarchy, the least ordinal above the ranks of the elements, and the length of the
longest membership chain. The last description is already graph-theoretic. This paper pushes it one
step further, to a matrix invariant, which is the representation in which rank becomes *computable*
by linear algebra (one matrix power and a zero test).

The identification is not a curiosity: it says that the set-theoretic universe of hereditarily
finite sets embeds into matrix algebra in a way that preserves this measure, which is the
precondition for transporting matrix theorems (nilpotency criteria, spectral radius bounds, index of
nilpotency estimates) back to set theory, and for using set-theoretic reasoning to construct test
cases for matrix algorithms.

## 2. Prior work

That the nilpotency index of the adjacency matrix of a finite acyclic digraph equals the length of
the longest path is standard in combinatorial matrix theory; the relevant framework is the
combinatorial structure of reducible nonnegative matrices (Brualdi–Ryser [2]); the same fact appears
in the classification of nilpotent matrices by their "index of nilpotency". What is not standard, and
what this note formalizes, is the *specialization to membership*, where the longest path is
computable from the set's ordinal rank, and the exact hypotheses under which the identification
holds.

For the set-theoretic side: Mostowski's collapse [4] identifies hereditarily finite sets with finite
extensional acyclic rooted graphs; see also Jech [3]. The rank is the standard `ZFSet.rank`, the
ordinal recursion `rank x = sup {rank y + 1 | y ∈ x}`. For the graph side, `Von.LinearAlgebra.WalkMatrix`
proves the directed walk-counting theorem that Mathlib has only for `SimpleGraph`
(`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`).

Nothing here is claimed as new mathematics. The nilpotency-index-equals-height statement is
classical; the contribution is a formalization plus the identification of the exact hypothesis
(canonicity of the vertex set) that the informal statement silently assumes.

## 3. Definitions

**Vertices.** `Reach x y` is the reflexive-transitive closure of `z ∈ y` reversed: `y` is obtained
from `x` by a finite descending chain `x = a₀ ∋ a₁ ∋ ⋯ ∋ aₙ = y`. The **transitive closure** is
`tc x = {y | Reach x y}`, a finset because `x` belongs to some finite `∈`-closed set.

**Graph.** `G x` has vertex type `{v // v ∈ tc x}`, an edge `a → b` iff `a ∈ b`, and root `x`. It is
finite, acyclic (membership is well founded), and extensional.

**Matrix.** `A x` is the `0/1` adjacency matrix of `G x` over a semiring `R`, with rows and columns
indexed by `tc x`.

**Height.** `height v = sup {height c + 1 | c → v}`, the longest chain ending at `v`. Since the
predecessor set is finite, this supremum is attained (or `v` is a leaf).

## 4. The theorem

**Theorem 4.1 (walk counting).**For a finite type `α`, a relation `E`, a semiring `R`, and all
`n, i, j`: `(A ^ n) i j = walkCount E n i j`, where
`walkCount E 0 i j = [i = j]` and `walkCount E (n+1) i j = ∑_k walkCount E n i k · [E k j]`.

*Proof.* Induction on `n`. The step uses `A ^ (n+1) = A ^ n · A` and `Matrix.mul_apply`; the
last-step recurrence matches the last-step product. `∎`

**Theorem 4.2 (vanishing above the height).**If `height j < n` then `walkCount E n i j = 0`.

*Proof.* Induction on `n`. Each term of the sum at `k` with `E k j` has `height k < height j ≤ n`, so
the induction hypothesis applies. `∎`

**Theorem 4.3 (height is attained).**For every vertex `v`, `MemChain v (height v)` holds, where
`MemChain v n` means `∃ y ∈ v, MemChain y (n-1)` (and `MemChain v 0` holds).

*Proof.* If the predecessor set is empty then `height v = 0`. Otherwise the finite supremum is
attained at some `c → v`, so `height v = height c + 1`, and the induction hypothesis gives a chain at
`c` which extends by one step. `∎`

**Theorem 4.4 (height is bounded by rank).** `(height v : Ordinal) ≤ rank v`.

*Proof.* By Theorem 4.3 and `memChain_iff` (`MemChain x n ↔ ↑n ≤ rank x`). `∎`

**Theorem 4.5 (upper bound).**If `rank x ≤ k` then `A ^ (k+1) = 0`.

*Proof.* For `v ∈ tc x`, `rank v ≤ rank x` by transitivity of the closure along membership, so
`height v ≤ k` by Theorem 4.4; the maximum height is therefore at most `k`, and Theorem 4.2 with
Theorem 4.1 gives every entry of `A ^ k` zero, hence `A ^ (k+1) = 0`. `∎`

**Theorem 4.6 (lower bound).**If `x` has a membership chain of length `k`, then some entry of
`A ^ k` is at least `1`, hence `A ^ k ≠ 0` over any semiring of characteristic zero.

*Proof.* Induct on the chain. For `k = 0` the identity entry is `1`. For the step, let `z ∈ y` be the
next element of the chain. By induction there is `v` with `(A ^ k)_{v,z} ≥ 1`. The entry
`(A ^ (k+1))_{v,y} = ∑_c (A ^ k)_{v,c} · A_{c,y}` is a sum of natural numbers containing the term
`c = z`, where `A_{z,y} = 1` because `z ∈ y`; hence it is at least `1`. Transporting along
`Nat.cast` finishes, using that a positive natural number is nonzero in characteristic zero. `∎`

**Theorem 4.7 (the identification).**If `rank x ≤ k` and `x` has a membership chain of length `k`,
then `A ^ (k+1) = 0` and `A ^ m ≠ 0` for every `m ≤ k`.

*Proof.* The first half is Theorem 4.5. For the second, `m ≤ k` truncates the chain (`MemChain.mono`),
so Theorem 4.6 applies. `∎`

**Corollary 4.8.**The nilpotency index of `A x` is `rank x + 1`.

*Proof.* `MemChain x k ↔ ↑k ≤ rank x`, so the two hypotheses of Theorem 4.7 hold simultaneously
exactly when `↑k = rank x`. ∎

Nothing above needed the *number* of vertices, only the height. The vertex count enters through a
purely combinatorial fact about chains, which is the second half of the set/graph transfer: set rank
bounds the height, and the height in turn is bounded by the number of vertices.

**The transfer is exact, in both directions.**Theorem 4.4 was stated as an inequality `height v ≤ rank v`;
the reverse direction is also true (`Von.rank_le_height`, and hence `Von.height_eq_rank`):

    (height v : Ordinal) = rank v for every vertex v of the canonical membership graph,

and consequently `Von.height_tcRoot : height root = rank x`. So "set rank" and "graph height" are not merely
related by bounds — they are *the same number*, and the nilpotency index is as much a graph-theoretic quantity
as a set-theoretic one. With `Von.sup_height_eq_tcRoot` the graph-wide maximum is also exactly `rank x`, which
supersedes the one-sided `sup_height_le` used in Theorem 4.5's proof.

This upgrades the set ↔ graph half of the chain in the abstract to a two-way identification, matching what the
graph ↔ matrix half already had.

**Theorem 4.9 (chains are injective).**Let `E` be irreflexive and transitive on a finite type `α`,
and let `g : ℕ → α` satisfy `E (g i) (g (i+1))` for all `i < n`. Then `i ↦ g i` is injective on
`{0, …, n}`, and consequently `n + 1 ≤ Fintype.card α`.

*Proof.* Transitivity along the chain gives `E (g i) (g j)` for `i < j` (induction on `j`, splitting
off the last step). If `g i = g j` with `i ≠ j` then one of `E (g i) (g j)`, `E (g j) (g i)` holds,
and substituting gives `E (g i) (g i)`, contradicting irreflexivity. Injectivity of `Fin (n+1) → α`
then gives the cardinality bound. ∎

**Theorem 4.10 (the height is realised).**For a well-founded `E` on a finite type and any `v` there
is `g : ℕ → α` with `E (g i) (g (i+1))` for `i < height v` and `g (height v) = v`. Hence
`height v < Fintype.card α`.

*Proof.* Well-founded induction on `v`. If `v` has no predecessors, `height v = 0`. Otherwise the
supremum defining `height v` is attained at some predecessor `c` with `height c + 1 = height v`; the
chain for `c` given by the induction hypothesis is extended by
`i ↦ if i ≤ height c then g i else v`. The cardinality bound is Theorem 4.9. ∎

Theorem 4.10 is where the argument could go wrong by weakening the induction hypothesis: it is not
enough to know `height c < card α`, one must *possess* a chain for Theorem 4.9 to apply to.
Attainment is what turns the numerical bound into a combinatorial object.

**Theorem 4.11 (`card`-form of nilpotency).**Let `E` be a strict order on a finite type with
`1 ≤ Fintype.card α`, and `R` any semiring. Then `(adjMatrix E R) ^ Fintype.card α = 0`.

*Proof.* By Theorem 4.10 every height is `< card α`, so `sup height + 1 ≤ card α`; write
`card α = (sup height + 1) + d`. Theorem 4.5 in its general form (`pow_adjMatrix_eq_zero`) gives
`A ^ (sup height + 1) = 0`, hence `A ^ card α = A ^ (sup height + 1) · A ^ d = 0`. ∎

The hypothesis `1 ≤ card α` cannot be dropped: on the empty type `A` is the `0 × 0` matrix, whose
zeroth power is the empty identity, not `0`. This is a defect of the `card`-exponent convention
rather than of the mathematics — and exactly the kind of boundary condition that survives informal
reasoning and fails in a formalization.

## 5. Sharpness: why the vertex set must be canonical

`ZFSet.HF x` is an existential: `x` belongs to *some* finite set closed under elements. Taking that
witness as the vertex set makes the theorem false.

**Proposition 5.1.**Let `x = ∅` and let `V = {∅, {∅}, {{∅}}}`. Then `V` is a witness of `HF ∅`, the
membership graph on `V` is the chain `∅ → {∅} → {{∅}}`, and its nilpotency index is `3`, while
`rank ∅ + 1 = 1`.

*Proof.* `V` is finite, contains `∅`, and is closed under elements. The graph is a chain of two
edges, so `A² ≠ 0` (the `({{∅}}, ∅)` entry counts the unique walk of length two) and `A³ = 0`. ∎

The transitive closure repairs this because it is the *least* witness and is independent of the
chosen one (`tc_congr`): every `v ∈ tc x` has `rank v ≤ rank x`, which is exactly what Theorem 4.5
needs. The lesson is not formalization-specific: a quantity defined as a supremum over vertices is
only canonical when the vertex set is.

## 6. Examples

**Example 6.1.** `x = ∅`: `tc x = {∅}`, the matrix is `1 × 1` and zero, index `1 = rank + 1`. The
diagonal vanishes and `A ^ 1 = 0`.

**Example 6.2.** `x = {∅}` (rank 1): vertices `{∅, {∅}}`, one edge, `A² = 0`, index `2`.

**Example 6.3.** `x = {∅, {∅}}` (rank 2): vertices `∅, {∅}, {∅,{∅}}`, chain of length two,
`A³ = 0`, index `3`.

**Example 6.4 (why characteristic zero).**Over `𝔽₂` the entry counting a chain can cast to zero, so
the lower bound can fail; the upper bound is unaffected.

## 7. Generalization

The proof of Theorem 4.6 uses nothing about membership except that edges are membership steps, and
Theorem 4.2 uses nothing at all. Consequently, for any finite acyclic relation `E` with a "rank"
function `ρ` satisfying `E a b → ρ a < ρ b`, the matrix `A E` is nilpotent with exponent
`(max ρ) + 1`. Membership is the case `ρ = rank`. This is the form in which a combinatorialist
would use the result, and it is the form in which the library should state it next.

## 8. Limitations

* ~~The theorem is stated with the hypothesis `rank x ≤ k` rather than `A ^ (rank x + 1) = 0`, because the
  library did not know that the rank of a hereditarily finite set is *exactly* a natural number.~~
  **Resolved**: `ZFSet.HF.rank_lt_omega` together with `Ordinal.lt_omega0` gives `rank x = n` for an explicit
  `n`, so the `k`-formulation is syntactically replaceable. Kept as a `k`-statement because it is more general.
* Characteristic zero is required for the lower bound. Over a ring of positive characteristic the
  nilpotency index can be smaller.
* Only finite sets are treated; the infinite case needs a rank-valued height and smallness
  hypotheses on the fibres.
* `ZFC` is assumed only through Mathlib's `PSet`-based model; no choice beyond `Classical.choice`.

## 9. Open questions

1. ~~The `card`-form of nilpotency~~— **now proved**(`VON-C-000008`, Theorem 4.11 below): for a
   strict order on a finite type with `1 ≤ Fintype.card α`, `(adjMatrix E R) ^ Fintype.card α = 0`.
   The hypothesis is not removable: on the empty type `A` is `0 × 0` and `A ^ 0 = 1`. The route is
   worth recording because it is the one place where the *height* has to be realised rather than
   bounded: `Von.exists_chain_height` produces an actual chain of length `height v`, distinctness
   (`Von.injOn_of_chain`) then gives `height v < card α`, and extra powers vanish.
2. Does the identification survive for *weighted* membership matrices, where `a ∈ b` contributes a
   weight `w a b`? The index is unchanged in an integral domain, but cancellation can shrink it in
   general.
3. ~~Does the width of the graph bound the code?~~**No, and the earlier framing was wrong.**The
   upper side of the "sandwich" `A x < T (|tc x|)` follows from `A x < T (rank x + 1)` together with
   `rank_succ_le_card_tc`, so it is a consequence of the rank identification, not an independent bound; see
   `VON-C-000043`. The width itself is sharply bounded — `|tc x| ≤ 1 + T (rank x)`, attained at every rank
   (`VON-C-000042`, `VON-E-006`) — which is a statement about the *graph*, not about the code.
4. ~~Is there a spectral version: is the characteristic polynomial of the membership matrix always
   `X ^ (n)` times a polynomial with nonzero constant term, with `n` the height?~~**Answered in both parts —
   see §10**, which was added after the question was settled by `VON-C-000044`, `VON-C-000051`, `VON-C-000054`,
   `VON-C-000059`, `VON-C-000060` and `VON-C-000061`. Short version: no residual factor, the exponent is the
   *width*, and the minimal polynomial carries the *depth*.

## 10. The spectrum of the membership matrix

This section was added after §9's spectral question was answered, twice: the first answer
(`VON-C-000044`, `VON-C-000054`) settled the characteristic polynomial, and the second (`VON-C-000059`,
`VON-C-000060`) settled the minimal polynomial once a lemma missing from Mathlib was proved. `VON-C-000061`
then measured how much the pair actually knows.

### 10.1 Both polynomials, exactly

    Von.memMatrixTC_charpoly_eq_X_pow : charpoly = X ^ |tc x|
    Von.minpoly_eq_X_pow_of_memChain : MemChain x k → rank x ≤ k → minpoly ℚ = X ^ (k + 1)

Neither has a residual factor. The characteristic exponent is the **width** `|tc x|`; the minimal exponent is the
**depth** `rank x + 1`. §9's original guess — "`X^n` times a polynomial with nonzero constant term, `n` the height"
— was wrong twice over, and both errors are instructive: the residual factor does not exist (any nilpotent matrix
over a field has characteristic polynomial exactly `X ^ (card n)`), and the exponent is not the height.

The minimal-polynomial half required a lemma that Mathlib lacks:

    Von.eq_X_pow_of_monic_dvd_X_pow : p.Monic → p ∣ X ^ n → p = X ^ p.natDegree

proved here by coefficient-based strong induction (`VON-C-000060`), and recorded as a candidate upstream
contribution: it contains no `ZFSet`, and it is the step that turns `minpoly ∣ X ^ (k+1)` into an equality.

### 10.2 On the transitive family the two exponents separate size from depth

    Von.charpoly_eq_X_pow_succ_card_of_transitive : x transitive → charpoly = X ^ (|x| + 1)
    Von.rank_le_card_of_transitive : x transitive → rank x ≤ |x|

so for transitive `x` the characteristic exponent is `|x| + 1` — the set's **size** — while the minimal exponent
is `rank x + 1` — its **depth**. The gap between them is `|x| − rank x`, which is zero exactly on chains. For a
general set the characteristic exponent `|tc x|` mixes both, and transitivity is precisely the hypothesis that
separates them (`VON-P-007` §6).

### 10.3 What the pair knows, and what it cannot know

The pair of polynomials *is* the pair `(width, rank)` — nothing more. `VON-E-015` groups every code in the
enumeration window by that pair:

| measure | value |
| --- | --- |
| sets examined | 200 000 |
| distinct spectra `(rank, width)` | 31 |
| spectra carrying more than one cardinality | 29 |
| smallest witness | code `3`, pair `(2,3)`, sizes `{2,3}` |
| worst witness | pair `(5,8)`, sizes `{2,3,4,5,6,7}` |

**Seven sets of seven different cardinalities share the same characteristic and minimal polynomial.**The spectrum
does not determine the cardinality — and therefore cannot decide transitivity, which is the comparison
`|tc x| = |x| + 1` between width and *cardinality* (`VON-C-000051`). The invariant that decides transitivity is
strictly finer than the one the matrix carries.

The bridge is real, exact, and lossy: `set → membership matrix → spectrum` loses the cardinality at the last step
and transitivity with it. Stated plainly, the hope in §9 that the spectrum would be *the* informative invariant for
these graphs was misplaced in the direction of the loss.

### 10.4 Open

* No inverse direction: given a pair of polynomials, how much of the graph is recoverable? Nothing beyond
  `(width, rank)`, by §10.3 — but whether *finer* linear-algebraic data (the matrix, not its spectrum; the lattice
  of invariant subspaces; the kernel filtration) recovers the graph is open.
* The weighted case of §9 item 2 interacts here: over a ring with zero divisors the spectrum can shrink further.

## Bibliography

[1] R. A. Brualdi and H. J. Ryser. *Combinatorial Matrix Theory*. Cambridge University Press, 1991.

[2] T. Jech. *Set Theory*, 3rd millennium edition. Springer, 2003.

[3] A. Mostowski. An undecidable arithmetical statement. *Fundamenta Mathematicae* 36 (1949),
143–164.

## Appendix: theorem-to-declaration table

| Statement | Declaration | Module |
| --- | --- | --- |
| `Reach`, `tc` | `ZFSet.Reach`, `ZFSet.tc` | `Von/SetTheory/TransitiveClosure.lean` |
| `tc` is witness-independent | `ZFSet.tc_congr` | same |
| `tc` closed; rank bound | `ZFSet.tc_closed`, `ZFSet.rank_le_of_mem_tc` | same |
| `MemChain` truncation | `ZFSet.MemChain.mono` | `Von/SetTheory/HF.lean` |
| vertex type, graph, root | `Von.tcVerts`, `Von.tcGraph`, `Von.tcRoot` | `Von/SetTheory/CanonicalGraph.lean` |
| Theorem 4.1 | `Von.pow_adjMatrix_eq_walkCount` | `Von/LinearAlgebra/WalkMatrix.lean` |
| Theorem 4.2 | `Von.walkCount_eq_zero_of_height_lt` | same |
| Theorem 4.3 | `Von.memChain_height` | `Von/SetTheory/CanonicalGraph.lean` |
| Theorem 4.4 | `Von.height_le_rank` | same |
| reverse of 4.4 (equality) | `Von.rank_le_height`, `Von.height_eq_rank` | same |
| height of the root | `Von.height_tcRoot`, `Von.height_tcRoot_eq` | same |
| graph-wide height | `Von.sup_height_eq_tcRoot` | same |
| width of the graph | `Von.card_tc_le_succ_tower` (`\|tc x\| ≤ 1 + T (rank x)`, sharp) | `Von/SetTheory/RankTower.lean` |
| Theorem 4.5 | `Von.memMatrixTC_pow_eq_zero` | `Von/LinearAlgebra/MembershipMatrix.lean` |
| Theorem 4.6 | `Von.exists_one_le_pow`, `Von.memMatrixTC_pow_ne_zero` | same |
| Theorem 4.7 | `Von.memMatrixTC_nilpotency_index` | same |
| Theorem 4.8 | `Von.memMatrixTC_nilpotency_index` (`rank x + 1` form) | same |
| Theorem 4.9 | `Von.edge_of_lt`, `Von.injOn_of_chain`, `Von.chain_length_le_card` | `Von/GraphTheory/Chain.lean` |
| Theorem 4.10 | `Von.exists_chain_height`, `Von.height_lt_card` | same |
| Theorem 4.11 | `Von.pow_adjMatrix_eq_zero_of_card` | `Von/LinearAlgebra/WalkMatrix.lean` |

## Reproduction

```bash
lake build # Lean v4.36.0 / Mathlib v4.36.0
lake env lean Scripts/AxiomAudit.lean # all audited declarations: propext, Classical.choice, Quot.sound
```

No declaration in the table contains `sorry` or depends on an axiom outside that list.