# VON-P-021 — Two arcs, one object: the reciprocal layer of the chain criterion

*Formalization report. Every statement marked **proved** names a declaration of `Von`, audited in `Scripts/AxiomAudit.lean`; every
statement marked **measured** comes from an experiment in `Research/Experiments/` with a sibling `.json` artefact. §7 records four
negative results, because each of them cost an iteration and each is the informative part.*

## 1. The question

Two parts of this programme grew without reference to each other.

The **criterion arc** studies the chain ladder `L r h = e_r(w_0,…,w_{h−1})` through reciprocal sums of the weights: `recipSum`,
`recipSq`, `recipPair`. Its central object is the comparison `τ ≤ σ`, where `σ_n = Σ_{j<n} 1/w_j` is the reciprocal sum and `τ_n` the
reciprocal pair sum, and its central result is that the top rung of a family does not rise exactly when `τ ≤ σ`.

The **Newton arc** studies elementary symmetric functions directly: `esymmSub`, its recursion, its value at the top, and the
inequality of Newton at both ends of the index range. It never mentions `recipSum`.

This report asks what the two arcs are to each other. §2 gives the bridge; §3 shows it makes the criterion's quantities elementary
symmetric ratios; §4 quantifies the criterion; §5 proves that everything measured about its failure follows from one named
inequality; §6 separates a lemma that is needed from two that are not; §7 records four negative results.

## 2. The bridge

**Proved** (`prod_erase_cast_rat`): over `ℚ`, for `i < n` and `w i ≠ 0`,

    ↑( Π_{k ∈ (range n).erase i} w k )  =  ↑( Π_{k<n} w k ) / ↑(w i) .

Over `ℕ` this is cancellation; over `ℚ` it is one line from `Finset.prod_erase_mul`. **The hypothesis `w i ≠ 0` is not removable**:
in `ℚ` division by zero returns zero, so at `w i = 0` the right side vanishes while the left is a product over the remaining weights.

This is the whole division layer the criterion arc needed. Composing it with the cofactor identity gives

**Proved** (`esymmSub_pred_eq_prod_mul_recip_sum`):  `e_{h+1}(w) = e_{h+2}(w) · Σ_{i<h+2} 1/w_i`,

and hence the identification the arc had only ever measured:

**Proved** (`recipSum_eq_esymmSub_pred_div`):  `recipSum w n  =  e_{n−1}(w) / e_n(w)`.

**`recipSum` is not an independent object.** Every lemma in the criterion arc — `recipSum_succ`, `recip_margin_identity`,
`ladder_recipSum_ge_one` — is a statement about that ratio of elementary symmetric functions. Two theorems in particular turned out to
be one proposition: `ladder_recipSum_ge_one` and `ladder_top_rung_le` had been proved, in different iterations by different
arguments, as the same statement in different notation (**proved** equivalence,
`ladder_recipSum_ge_one_iff_top_rung_ladder`).

The asymmetry is worth recording: the library had **already** bridged `recipPair` — `esymmComp2_mul_eq` gives `e_h = recipPair · P`,
predating the Newton arc — and had not bridged `recipSum`. That is why the criterion's central comparison needed a special argument:
with both halves it divides, with one it does not.

## 3. The defect, and its relative form

The defect of Newton's inequality at the top index was known as a sum of squared cofactor differences. **Proved**
(`esymmSub_newton_pred_defect_eq_variance`): it is the **variance of the cofactor family**,

    (h+1)·e_{h+1}² − 2(h+2)·e_h·e_{h+2}  =  (h+2)·Σ d_i²  −  (Σ d_i)² ,

obtained by composing a pairwise squared-difference identity with an identity relating `e_2` to the weights. Two lines, neither
component adjusted.

**Proved** (`esymmSub_newton_pred_defect_rat`), in reciprocal form:

    defect  =  e_{h+2}² · [ (h+2)·Σ (1/w_i)²  −  (Σ 1/w_i)² ] ,

and **proved** (`esymmSub_newton_pred_relative_defect_rat`), dividing by the scale:

    defect / ((h+1)·e_{h+1}²)  =  [ (h+2)·recipSq − recipSum² ] / [ (h+1)·recipSum² ] .

The relative defect is a function of the reciprocals alone, because `e_{h+2}²` cancels — a structural fact that had previously been
visible only as a numerical pattern on the ladder.

## 4. Quantifying the criterion

The criterion reports a **sign**. It can report a **magnitude**. **Proved**
(`esymmSub_top_rise_eq_esymmSub_mul_gap`):

    e_{h+1}(w) − e_h(w)  =  e_{h+2}(w) · ( recipSum − recipPair ) .

The rise margin at the top **is** the `σ − τ` gap, scaled by the product. Verified exactly on the ladder, where the margins are `1`,
`9`, `589642` against gaps `1/2`, `3/16`, `294821/786240`.

**Proved** (`recipSum_eq_one_iff_esymmSub_top_plateau`): the top rung *plateaus* exactly when the reciprocal sum equals one — and the
case occurs: `w = (2,2)` has `σ = 1` and row `[1,4,4]`. So one quantity decides three behaviours at the top: `σ > 1` strict drop
(the ladder, `σ_5 ≈ 2.583`), `σ = 1` plateau, `σ < 1` rise.

**Proved** (`one_le_recipSum_iff_esymmSub_self_le_pred`): the condition `1 ≤ recipSum w n` is equivalent to the top rung not rising,
**for every family of nonzero weights** — the ladder hypothesis that had accompanied it for many records does no work.

## 5. What the criterion's failure is

The criterion was tested outside its top-rung setting. **Measured** (`von-e-251`): over 9,324 families, the top-rung form holds in
all 44,784 checks, while the interior form fails in 15,711 of 35,460 — 44.31 %, rising from 16.67 % at height 2 to 45.70 % at height
5. **Proved** (`esymmSub_drop_criterion_interior_counterexample`): the smallest instance fails, so the general reading is refuted
rather than approximate.

The failures are **one-directional**. **Measured** (`von-e-251`, direction split): whenever a rung genuinely does not rise, the
reciprocal sum does reach one — 15,711 failures in the other direction, **zero** here. Behind this is a ratio bound, **measured** (`von-e-254`: 800,660 checks, no violations, and no interior equality — the
137,249 equality cases are all at the top rung):

    e_{r+1}(h) / e_{r+2}(h)  ≤  Σ_{j≤r+1} 1/w_j ,

with equality exactly at the top, which is §2's identity. The bound, the one-directionality, and the measured failure rate are all
consequences of one inequality:

**Proved** (`esymmSub_ratio_le_recipSum_of_newton`): given Newton's inequality at **every** height,
`e_{r+1}(h)/e_{r+2}(h) ≤ recipSum w (r+2)` for `h ≥ r+2`.
**Proved** (`one_le_recipSum_of_esymmSub_ge`): given the same, `e_{r+2}(h) ≤ e_{r+1}(h)` implies `1 ≤ recipSum w (r+2)`.

**These are conditional**, and their hypothesis is exactly the interior Newton inequality. The programme cannot yet prove it, and has
proved that everything it measured about the criterion's failure follows from it. **A reduction to one named obstruction is progress
even when the obstruction stands**: it converts "a 44.31 % failure with no explanation" into "a 44.31 % failure, it is Newton, and
here is the proof that it is".

## 6. Two lemmas that are needed and two that are not

**Proved and needed**: `esymmSub_ratio_antitone_of_newton` — Newton at one index makes the ratio antitone in height, one step:
`e_{r+1}(h+1)/e_{r+2}(h+1) ≤ e_{r+1}(h)/e_{r+2}(h)`. This is the algebraic content of §5.

**Proved and not needed**: `exists_derivative_zero_between_roots` (Rolle for polynomials: a critical point lies strictly between two
roots) and `derivative_rootMultiplicity_of_isRoot_real` (at a real root the derivative's multiplicity is one less). Both are correct,
both are general-purpose, the first is a plausible upstream contribution — and §7 shows the route they serve cannot work.

## 7. Four negative results

**(a) The derivative route is circular.** For `f = Σ e_k x^{n−k}` with real roots, `f'` has coefficients `(n−k)e_k`, and
`C(n−1,k) = C(n,k)(n−k)/n`. Hence `(n−k)e_k/C(n−1,k) = n·e_k/C(n,k)`: **`f'`'s normalised coefficient sequence is exactly `n` times
`f`'s**, so Newton for `f'` at index `k` *is* Newton for `f` at `k`. An induction on degree through the derivative assumes its own
conclusion. Interlacing cannot help, because the inequality is invariant under differentiating.

**(b) Newton's lemma is false without positivity.** **Measured** (`von-e-253`): stated of arbitrary sequences satisfying the quadratic
condition, the induction step fails in 712 of 7,162 cases; with `a_k ≥ 1` it holds in 2,688 of 2,688. Counterexample:
`a = (3,2,0,0,3,0)` satisfies the condition at `m = 5` and `b_k = a_k + a_{k−1}` fails it at `m = 6`. The earlier measurement
(`von-e-252`, 44,280 family checks, no failures) sampled a population in which the hypothesis is never exercised.

**(c) A blocker that was never there.** For several iterations the recorded obstruction to the interior inequality was "a Rolle lemma
for polynomials is absent from Mathlib and would have to be built". It is in `Analysis/Calculus/LocalExtr/Rolle.lean`, with the
polynomial derivative bridge and MVT-for-polynomials beside it. The claim came from a two-directory search recorded as a fact about
the whole library. **An obstruction record must name the paths searched**: "not in `RingTheory/`" is falsifiable, "absent from
Mathlib" is not.

**(d) A paraphrase that lost a quantifier.** The drop criterion was carried in working notes as "`e_k ≥ e_{k+1}` iff
`1 ≤ Σ_{j≤k} 1/w_j`". The theorem is about the top rung of a `(k+1)`-weight **prefix**. Read generally it is false, and testing it
against a three-weight row produced an apparent contradiction with a proved result that was in fact a comparison across two
different families.

## 8. Status

`##`-level results of §§2–6 are proved and audited, with axioms `propext, Classical.choice, Quot.sound`. The conditional results of
§5 are proved with the interior Newton inequality as an explicit hypothesis.

**Revised (`VON-C-000578`).** Since this report's first version the **first interior Newton case `(4,2)` has been proved**
(`newton_four_two`, from the discriminant step `newton_four_two_disc`) — by the algebraic induction of §7, not by real-rootedness.
So the interior is demonstrably reachable by the route §5 identifies, and the Rolle/multiplicity infrastructure of §6 is confirmed
unnecessary rather than merely unused. The general case is unchanged.

What remains is that inequality alone: after §7(a) and
§7(b) it is equivalent to **Newton's lemma** — for `a_0..a_m > 0` satisfying the quadratic condition and `x > 0`, the sequence
`b_k = a_k + x·a_{k−1}` satisfies the same at `m+1`. In ratio form (`r_k = A_k/A_{k−1}` decreasing) it is a specific transformation
of a decreasing sequence staying decreasing: the point where Newton's inequality is actually proved, and a programme rather than an
iteration.

| claim | status | source |
| --- | --- | --- |
| cofactor is `P/w_i`; `recipSum = e_{n−1}/e_n` | proved | `prod_erase_cast_rat`, `recipSum_eq_esymmSub_pred_div` |
| defect is cofactor variance; reciprocal and relative forms | proved | `esymmSub_newton_pred_defect_eq_variance`, `…_defect_rat`, `…_relative_defect_rat` |
| rise margin `= e_{h+2}(σ − τ)`; plateau iff `σ = 1` | proved | `esymmSub_top_rise_eq_esymmSub_mul_gap`, `recipSum_eq_one_iff_esymmSub_top_plateau` |
| criterion is top-rung-only; failure one-directional | proved + measured | `esymmSub_drop_criterion_interior_counterexample`, `von-e-251` |
| measured failure follows from Newton at every height | proved, conditional | `esymmSub_ratio_le_recipSum_of_newton`, `one_le_recipSum_of_esymmSub_ge` |
| derivative route circular; step needs positivity | established | §7(a) identity, `von-e-253` |
| first interior Newton case `(4,2)` | proved after v1 | `newton_four_two`, `newton_four_two_disc` |
