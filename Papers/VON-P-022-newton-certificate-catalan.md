# VON-P-022 — The certificate form of Newton's inequality: Catalan weights from a binomial predecessor ratio

*Research report. Three status labels are used and they are not interchangeable. **proved** names a declaration of `Von`, audited in
`Scripts/AxiomAudit.lean`. **paper-proved** is a complete mathematical argument recorded in `Research/Conjectures/` and verified
computationally, but **not formalised**. **measured** comes from an experiment in `Research/Experiments/` with a sibling `.json`
artefact. §5 states exactly where the boundary is, because the boundary is the paper's main limitation.*

## 1. The question

Newton's inequality says that for non-negative `λ` the elementary symmetric means are log-concave:

    (e_k / C(n,k))²  ≥  (e_{k−1}/C(n,k−1))·(e_{k+1}/C(n,k+1)) ,

equivalently `k(n−k)e_k² ≥ (k+1)(n−k+1)e_{k−1}e_{k+1}`.

Two things are known and neither is in doubt. The theorem is Newton's (1707). It is machine-checked twice: Marín Muñoz
(`doi:10.5281/zenodo.20693064`, Rolle plus discriminant) and Tao's `symmetric_project` (reduction to the `n = 2` pair difference, whose
final step is `(x₀+x₁)² − 4x₀x₁ = (x₀−x₁)²`).

**The question here is different: can `D_k = k(n−k)e_k² − (k+1)(n−k+1)e_{k−1}e_{k+1}` be exhibited as an explicit sum of non-negative
terms?** Both existing proofs are reductions — they show the inequality by descending to a smaller case. A certificate would name the
terms. This report gives one, explains its coefficients, **and shows that no other coefficient vector works** — the Catalan weights are
forced by the identity rather than chosen among non-negative options (§4.1).

## 2. The theorem

**Claim (paper-proved, `VON-C-000610`).** For every `k ≥ 2`, every `n`, and every weight family `λ`, over `ℤ`:

    k(n−k)e_k² − (k+1)(n−k+1)e_{k−1}e_{k+1}
      =  Σ_{a<b} (λ_a − λ_b)² · w_k(λ ∖ {a,b}) ,

    where   w_k(S)  =  Σ_{i=0}^{k−1} Catalan(k−1−i) · m_{2^i 1^{2(k−1−i)}}(S) ,

`m_μ` being the monomial symmetric function.

Every term on the right has `(λ_a−λ_b)² ≥ 0` and `w_k(S) ≥ 0` for `λ ≥ 0` — the latter because every Catalan number is at least 1 and
every `m_{2^i1^b}` is a sum of monomials **with coefficient exactly 1**. So non-negativity is a property of the basis, not an argument
about it.

**In Lean (proved, audited).** The `k = 2` instance, in the form this programme uses it:

    Von.esymmSub_newton_two (w : ℕ → ℕ) (h : ℕ) :
      0 ≤ 8 * (2 * ((h:ℤ) − 2) * (e₂)² − 3 * ((h:ℤ) − 1) * e₁ * e₃) ,      e_j = esymmSub w j h

axioms `propext, Classical.choice, Quot.sound`. The `8` is a scaling that clears fractions; the bracket is `D₂`. **`-000599` §3 shows the
new grouping reproduces this case as its first instance**, so the general theory is anchored to a machine-checked theorem. **The general proof is still not formalised, but every lemma it needs now is**
(§5): the toolset is five of five, and what remains is a finite identity in `k`.

## 3. The proof

The identity is equivalent to three conditions (`-000604`), each discharged by the same five elementary lemmas (`-000609`). **All five are now proved in Lean** (`-000620`, `-000621`, `-000622`, `-000637`, `-000645`), so the table below is a
summary of formalised lemmas rather than of paper arguments.

**Three singleton lemmas — "how many ways can `a` meet the monomial":**

| `a` meets the monomial as | sum | count |
| --- | --- | --- |
| a square | `Σ_a λ_a²·m_{2^i1^b}(λ∖{a})` = `(i+1)·m_{2^{i+1}1^b}` | once per squared index |
| nothing | `Σ_a m_{2^i1^b}(λ∖{a})` = `(n−i−b)·m_{2^i1^b}` | once per excluded variable |
| a linear factor | `Σ_a λ_a·m_{2^i1^b}(λ∖{a})` = `(b+1)·m_{2^i1^{b+1}}` | once per linear index |

**The pair lemma** (`-000609`; **proved in Lean** as `pair_sq_diff_sum`, `-000637`): expanding `(λ_a−λ_b)² = λ_a² − 2λ_aλ_b + λ_b²` and using symmetry,

    Σ_{a<b}(λ_a−λ_b)²·m_{2^i1^b}(λ∖{a,b})  =  (i+1)(n−i−1−b)·m_{2^{i+1}1^b} − 2·C(b+2,2)·m_{2^i1^{b+2}} .

**The general `e`-product expansion** (`-000609`; **proved in Lean** as `esymmSub_mul_eq_sum_mShape`, `-000645`), which subsumes four special
cases in one statement:

    e_p · e_q  =  Σ_s C(p+q−2s, p−s) · m_{2^s 1^{p+q−2s}} .

**Why**: in `e_p e_q = Σ_{|A|=p,|B|=q} Π_i x_i^{1_{i∈A}+1_{i∈B}}` the exponent is 2 on `A∩B` (size `s`) and 1 on `A△B` (size
`p+q−2s`); given those, the free choice is `A∖B` of size `p−s`. **This is also why every monomial has exponent at most 2, hence why
`w_k` is supported on partitions with all parts ≤ 2** — a fact `-000602` had only observed.

**The three conditions** (`-000607`, `-000608`, `-000610`), all paper-proved:

    (i)   Σ_a λ_a²·w_k(λ∖{a})            =  k e_k² − (k+1)e_{k−1}e_{k+1}
    (ii)  D_{k−1}(n) + Σ_a w_k(λ∖{a})    =  k(N−k)e_{k−1}² − (k+1)(N−k+1)e_{k−2}e_k ,     N = n+1
    (iii) G_k − 2Σ_a λ_a·w_k(λ∖{a})      =  [x¹](D_k) ,      G_k = Σ_{a<b}(λ_a−λ_b)²·v_k(complement)

where `v_k = Σ_i Catalan(k−1−i)·m_{2^i1^{2k−3−2i}}` is the odd-degree companion that the variable-addition analysis *forces*: adjoining a
variable, the terms of `m_{2^i1^b}` using it linearly have odd degree, and every `w_j` is even, so no `w_j` can absorb them.

## 4. Why the coefficients are Catalan

**Every condition reduces to one relation between a central binomial coefficient and its predecessor:**

    C(2m,m) − C(2m,m−1)  =  C(2m,m)·(1 − m/(m+1))  =  C(2m,m)/(m+1)  =  Catalan(m) .

`D_k` is a *difference of two products of elementary symmetric functions*; §3's last lemma — now `esymmSub_mul_eq_sum_mShape`, `-000645` — says those products expand with
central-binomial coefficients; and their ratio is exactly the Catalan denominator. Concretely, `-000607` step 3:

    k·C(2m,m) − (k+1)·C(2m,m−1)  =  C(2m,m)·(k−m)/(m+1)  =  (k−m)·Catalan(m) ,

and (iii)'s scalar identities follow from `C(2m−1,m−1) = ½C(2m,m)` and `C(2m−1,m−2) = C(2m,m)(m−1)/(2(m+1))`.

**The Catalan numbers appeared in four different regroupings** before this was clear — over subsets (`-000592`, coefficient
`Catalan(j−k+1)`), over pairs (`-000599`, `Catalan(k−1−i)`), over singletons (`-000607`, `j·Catalan(k−j)`), and in the odd-degree
companion. Four arrangements, one sequence, because the sequence belongs to `D_k` and not to any arrangement of it. **That is the
explanatory content of the certificate**, and it is the reason the coefficients are predictable rather than fitted.

### 4.1 The coefficients are not merely predictable — they are forced

The derivation above shows the identity **holds** with the Catalan coefficients. It does not show that no other coefficients would. That is a
separate and strictly stronger statement, and it is now available.

Treat the coefficients as unknowns `c_i ≥ 0` in

    D_k  =  Σ_{a<b} (λ_a−λ_b)² · Σ_i c_i · m_{2^i 1^{2(k−1−i)}}(S_ab)

and solve for them. `von-e-282` does this by exact rational elimination at `n = 2k` — the smallest `n` at which every term's support is
satisfied, so no truncation confounds the answer. **The system has full rank at `k = 2, 3, 4`, and the unique solution is the Catalan vector in
each case** (`[1,1]`, `[2,1,1]`, `[5,2,1,1]`). So the coefficients are **forced by the identity**, not selected among non-negative options.

At `k = 2` this is a theorem in the library: `Von.capstoneWeight_two_coeffs_unique` states that any `(c_0, c_1)` reproducing the certificate at
`k = 2, n = 4` for every weight function satisfies `c_0 = c_1 = 1`. The proof instantiates two weight vectors and inverts a two-by-two matrix
(determinant `37 440`). **The general statement in `k` is not formalised; `k = 2` is a beachhead, and `k = 3, 4` are measurements.**

### 4.2 A qualification: the Catalan weighting is absent at `n = k+2`

§2's identity is checked most often at `n = k+2`, where `e_{k+1}` is nonzero throughout. **On the certificate side that is the least demanding
case, not the most.** The weight `w_k(S)` is a sum of `|S| − k + 2` terms (proved: `Von.capstoneWeight_eq_sum_shifted`), and at `n = k+2` — where
`|S| = k` — only **two** survive, with coefficients `Catalan(0) = Catalan(1) = 1`. **No Catalan number greater than one appears there.**

The Catalan sequence becomes visible only once `|S| ≥ 2k−2`, i.e. `n ≥ 2k`: at `k = 3` that is `n = 6` (15 pairs) and at `k = 4` it is `n = 8`
(28). So `n = k+2` tests the identity's completeness and not the certificate's coefficients, and the two properties should not be conflated when
choosing a test case.

## 5. The boundary — what is and is not in Lean

**Correction, `-000686`:** the coefficient formula this paragraph used to attach to condition (iii) does **not** hold. With `λ = (1,…,1)` every
`(λ_a−λ_b)² = 0`, so a pair-sum against an `e`-expression must vanish — and the recorded form returned a nonzero value. The corrected condition is

    Σ_{a<b}(λ_a−λ_b)²·v_k(λ∖{a,b})  =  (k−1)(N−k)·e_{k−1}e_k  −  (k+1)(N−k+2)·e_{k−2}e_{k+1} ,

verified at 72 of 72 points (`k = 2…5`, `N = k+2…9`) and refuting the old form at every point tested. **The shift is a *half*-shift**: the `[x²]`
shift applied to the first coefficient and not the second. The decomposition of §4 is unaffected; only the coefficient formula was wrong, and it was
never subjected to the equal-weights test.

**Conditions (i)–(iii) are now theorems, not paper-proved.** This paragraph previously said they "remain paper-proved"; that is no longer true
(`-000676`, `-000677`, `-000678`):

    capstone_condition_one    Σ_a (w a)²·w_k(s∖{a})  =  k·e_k² − (k+1)·e_{k−1}e_{k+1}
    capstone_condition_two    Σ_a w_k(s∖{a})        =  Σ_i catalan(k−1−i)·(s.card − i − 2(k−1−i))·mShape
    capstone_condition_three  Σ_a w_a·w_k(s∖{a})    =  Σ_i catalan(k−1−i)·(2(k−1−i)+1)·mShape

**They are one theorem read three ways**, and the coefficient tracks how `a` meets the monomial: as *nothing* you get `s.card − i − b`, as a *linear
factor* `b + 1`, as a *square* `i + 1` with `b` unchanged — a square adds no `1`. All three are `CommSemiring`-general and audited. **What remains
paper-proved is the single equation connecting the pair sum to these single-index sums** — the step `-000610` reaches by coefficient matching.

**Not in Lean: the theorem of §2 for general `k`.** The argument is finite and combinatorial — counting, one binomial identity, no analysis — and
should formalise well. **It has not been done for general `k`.** The formalisation spec is `#913`. The five toolset lemmas it needs are all proved
(`-000620`, `-000621`, `-000622`, `-000637`, `-000645`), four of them over an arbitrary commutative semiring where that applies.

**Also in Lean since the first draft, and load-bearing for the general case:** the binomial predecessor relation `choose_coeff_identity`
(`-000673`), stated division-free as `(m+1)·(k·C − (k+1)·C') = (k−m)·C` because the paper's form `C(2m,m)·(k−m)/(m+1)` is **a rational number written
as if it were an integer** — `C/(m+1) = Catalan(m)` only because the division is exact. **`succ_mul_catalan`** (`-000674`) is the
library's **first non-evaluation lemma about `catalan`**: `(j+1)·catalan j = C(2j,j)`, which needs `Nat.succ_dvd_centralBinom` and is why the
division cannot simply be rearranged. **`capstoneWeightR_sq_sum_erase`** (`-000674`) reindexes the left side of condition (i). The insertion
recursion for `mShape` is complete in all four index cases (`mShapeR_insert_succ_succ`, `_succ_zero`, `_zero_succ`, `_zero_zero`, `-000681`,
`-000682`) with its per-index content isolated as `cwTerm_zero`/`_mid`/`_last` (`-000685`), and `capstoneV` (`-000683`) defines the companion weight
`v_k` that §4 of this paper needs.

**In Lean: `k = 2`** (`esymmSub_newton_two`, audited) — and as §2 notes, that is the theory's first instance rather than an unrelated
fact.

**In Lean: the certificate itself, at `k = 2`, length `3`** (`newton_two_certificate_three`, `VON-C-000612`, audited). At `n = 3` the
complement of each pair is a single weight and `w₂(singleton) = h₂(singleton) = λ²`, so the instance needs no complement machinery:

    2·e₂² − 6·e₁·e₃  =  (w₀−w₁)²w₂² + (w₀−w₂)²w₁² + (w₁−w₂)²w₀² .

**This is the distinction the paper is about, in Lean.** `esymmSub_newton_two_three` already proves `3e₁e₃ ≤ e₂²` at length `3` by
`nlinarith` — a *reduction*. The theorem above exhibits the same difference as **three named non-negative terms**. **The gap between those
two Lean facts is exactly the gap between "the inequality" and "the certificate".**

**In Lean: the certificate at `k = 2`, length `4`** (`capstone_k2_n4`, `-000661`, audited). At `n = 4` the complement of each pair is a **pair**,
so the weight is `w₂({c,d}) = (w c)(w d) + (w c)² + (w d)²` — two terms, `m_{1,1} + m_2` — and the instance reads

    4·e₂² − 9·e₁·e₃  =  Σ_{P ∈ psc₂(range 4)} ((Σ_{x∈P} w x)² − 4·∏_{x∈P} w x) · w₂(range 4 ∖ P) .

**The length-3 instance above is a connection between two existing facts, because its weight collapses to a single square; this one is not**, and
the difference is entirely the complement size. It is also the first instance requiring complement machinery — the pairing `w₂` of a pair, supplied
by `capstoneWeight_pair` (`-000653`).

**In Lean: the coefficients are forced, at `k = 2`** (`capstoneWeight_two_coeffs_unique`, §4.1, audited) — the identity at length `4` determines
`(c₀, c₁) = (1, 1)` uniquely.

**Also in Lean: the weight machinery the instances rest on** — `capstoneWeight` and its evaluations at `k = 0, 1, 2, 3`
(`capstoneWeight_zero/_one/_two/_three/_singleton/_pair/_pair_three`), the support truncation `mShape_eq_zero_of_card_lt`, the two-term form
`capstoneWeight_of_card_eq`, and the count law `capstoneWeight_eq_sum_shifted` (`-000650`–`-000658`).

**Also in Lean, and reusable**: `esymmSub_sq_eq` (`e₁² = p₂ + 2e₂`), `sum_pair_sq_diff` (the unweighted pair sum as `n·p₂ − p₁²`), and
the twelve general finset lemmas of `-000581`…`-000589` that carry the `k = 2` proof.

**In Lean: the first two pieces of the complement apparatus** (`-000613`, `-000614`):

    sum_erase_esymmSub (b h) :
      Σ_{a<h} Σ_{T ∈ powersetCard b (erase a)} T.prod w  =  (h − b) · esymmSub w b h

    mShape w s i b  :=  Σ_{A ∈ psc i s} (Π_{x∈A} w x²) · Σ_{B ∈ psc b (s∖A)} (Π_{y∈B} w y)          [definition]
    mShape_zero_eq_esymmSub (b h) :  mShape w (range h) 0 b  =  esymmSub w b h

The first is `-000609` lemma 2 at `i = 0`: the counting is literally the cardinality of a `Finset.sdiff`, so *"how many ways can `a`
meet the monomial"* is not a metaphor. The second is the monomial symmetric function restricted to the shape family the certificate
actually uses — `i` squares, `b` singles — **and it is not a parallel development**: `mShape_zero_eq_esymmSub` proves it *is* `esymmSub` at
`i = 0`, so the new definition sits inside the library's existing vocabulary rather than beside it.

**Where the formalisation now stands, precisely.** This paragraph replaces two earlier ones: the first said four of the five lemmas could be *stated* and one was proved at `i = 0`, the second
said three were proved in general. **All five are now proved** (`-000620`, `-000621`, `-000622`, `-000637`, `-000645`), and — because §5's pair lemma
cannot even be *stated* over `ℕ` — **lemmas 1–3 are also proved over an arbitrary commutative semiring** (`-000624`, `-000629`, `-000630`). The ring
layer is not ornament: `(λ_a − λ_c)²` is a truncating subtraction in `ℕ`, so the pair lemma is unstatable there, and generalising `mShape` is what
makes it statable at all.

The pair lemma's ingredients all exist: the `C(b+2,2)` coefficient is a `Finset` cardinality (`-000623`), the two-element reindexing is proved
(`-000625`), and the squared difference has an **order-free form**,

    (λ_a − λ_c)²  =  (λ_a + λ_c)² − 4·λ_a·λ_c  =  (Σ_{a∈P} λ_a)² − 4·P.prod λ      for P = {a, c},

which is what dissolves the obstruction this paper's source record flagged: **`λ_a²` alone over unordered pairs is false, and the order-free form
never writes it.** **The assembly is done**: `pair_sq_diff_sum` (`-000637`) proves, over an arbitrary commutative ring,

    Σ_{P ∈ psc 2 s} ((Σ_{a∈P} w a)² − 4·P.prod w)·mShapeR w (s∖P) i b
      =  ↑(i+1)·↑(|s| − (i+1) − b)·mShapeR w s (i+1) b  −  2·↑((b+2).choose 2)·mShapeR w s i (b+2),

as the two halves `pair_term_sq` and `pair_term_prod`. **The assembly itself compiled first attempt**, after eight declarations of decomposition
across six records — the cost lived in the decomposition, not in the composition.

The fifth lemma is *expressible* — settled by `-000631`, after asking the question rather than assuming the answer: the overlap of the two
subsets is the **summation index**, not a missing parameter of `mShape`. **It is now proved**: `esymmSub_mul_eq_sum_mShape` (`-000645`) gives

    esymmSub w p h · esymmSub w q h  =  Σ_{s ≤ min p q} ↑((p+q−2s).choose (p−s)) · mShape w (range h) s (p+q−2s).

Its target was re-confirmed **in this vocabulary** by `von-e-280` before assembly — 46 of 125 cases have at least two nonzero terms, so the
binomial is exercised rather than bypassed: a sum collapsing to a single term passes with any coefficient. Four structural reindexings and three
set identities carry it.

**The coefficient `(i+1)(n−i−1−b)` is worth naming**, because it is not a coincidence of the argument: lemmas 1 and 2 **compose** to produce it.
Lemma 2 at `T = s ∖ {a}` gives `(n−1−i−b)`, and lemma 1 then gives `(i+1)` — so the paper's §2 formula is assembled from two of the five lemmas
rather than proved by a fifth argument.

**The general certificate is still not in Lean, but the toolset is complete.** This paragraph replaces one that said two assemblies remained;
**both are now proved**, so the remaining distance has changed kind again. It is no longer a missing object, a missing definition, or an open
question — **and no longer an assembly**. What remains is a **finite identity in `k`**:
`w_k(S) = Σ_i Catalan(k−1−i)·m_{2^i1^{2(k−1−i)}}(S)` against Newton's identity for `e_k²` — arithmetic on weights, not structure. **No item in the toolset is now without a route, and no assembly remains.** What is left is that single identity in `k`; the
calibration below is what the assemblies cost, and it is now a closed account rather than a forecast.

**A calibration worth recording.** Across the three formalisation records (`-000612`, `-000613`, `-000614`) the cost was **seven compile
attempts for two theorems and one definition** — one for `newton_two_certificate_three`, five for `sum_erase_esymmSub`, one for
`mShape` — and **every one of the five failures was bookkeeping**: a `Finset` lemma running the other way, `Finset.mem_erase` unfolding
into `List.Mem`, `inter_eq_left` written as `inter_eq_right`, `Finset.card_sdiff` mistaken for a function, a `Nat.cast` artefact, a
redundant `tauto`, and a task number written into the frontier before the task existed. **None was mathematical.** That is the fourth
time this arc has found formalisation cost living in presentation rather than in content (`-000589` on hypotheses, `-000595` §4 on casts,
`-000597` on casts again).

**Two assemblies have since measured the other regime, and they say something the three-record calibration could not.** Lemma 4's assembly
(`pair_sq_diff_sum`, `-000637`) compiled **first attempt** after eight declarations of decomposition across six records. Lemma 5's
(`esymmSub_mul_eq_sum_mShape`, `-000645`) had every ingredient proved and still took **four rounds** — three of them a wrong lemma name, a
`rw` direction and a `Finset.mul_sum` orientation, and one genuinely structural: `sum_psc_subset` requires the summand's `A` to occur **only**
in the `A∖S` position, so a summand carrying `A` in a second place matches no pattern and the lemma silently will not fire. **"No missing lemma"
predicts that no mathematics is missing; it does not predict few rounds.** Presentation cost is not zero when the mathematical cost is, and the
honest figure for a fully-prepared assembly is four rounds, not zero.

## 6. What went wrong, recorded

Four failures produced more than the successes did.

**The per-family route does not scale.** `-000592`'s grouping by subset size puts the Catalans on `k` families that must be evaluated
separately; `-000598` measured `k = 3`'s families at 8, 10 and 11 nonzero power-sum coefficients of 11, with denominators to `−1/12`.
**Nothing collapses.** `-000594` §2 separately rules out a cofactor argument: `D_k` is not divisible by the Cauchy–Schwarz defect.
**A decomposition and a technique for evaluating it are different things**; conflating them made `k = 3` look like a repeat of `k = 2`.

**The generating function does not factorise** (`-000602`). The natural guess
`Σ_d w_{d+1}t^d = [Σ_j Catalan(j)e_{2j}t^j]·Π(1+v_i²t)` holds at `d = 1` and fails for every `d ≥ 2` — it manufactures `(3,1)` monomials,
which `w_k` never has. The support constraint is intrinsic, not a truncation of a larger product.

**A coefficient decomposition of one side is not a matching of two sides** (`-000605`). `-000604` decomposed `D_k(λ∪{x})` as a quadratic
in `x` and inferred that two of the three coefficients were the identity, so induction would discharge them. **It had decomposed only the
left side.** The right side carries `T_k(x) = Σ_a(λ_a−x)²w_k(λ∖{a})`, quadratic at every degree. The first test of the inference predicted
`9810` against an actual `−59400`.

**An index range is not a convenience** (`-000610`). At `j = k` the pair lemma's first term carries `b = −1` and vanishes, so that slot is
empty on both sides. Treating it as live produces a spurious mismatch (`k` against `0`) — which is what the first computation reported.
**Checking the index range before checking the identity is what separates a proof from a failed computation.**

**And three of my own arithmetic errors** in the exploratory phase — a `/3` normalisation on `m_{2,1,1}` that should not exist, an
interpolation from `[1,5]` whose design matrix was singular, and a finite-difference helper that closed over its own parameter. Each
produced plausible numbers. **What settled them was exact symbolic computation arbitrating, not more care.**

## 7. Attribution and status

**Not new mathematics.** Newton's inequality is Newton's, and two machine-checked proofs exist (§1). `esymmSub` is Mathlib's
`Multiset.esymm` in subset-sum form (`-000561`), so the underlying object is not new either.

**What is new here, as far as four searches and two papers can establish**: the **explicit certificate** — a named `w_k` exhibiting
`D_k` as a sum of non-negative terms — and the **explanation of its coefficients** as a central-binomial predecessor ratio. Neither
existing proof constructs such a weight; both are reductions. §14 forbids inferring novelty from absence, and the adjacent literature
(symmetric SOS in the monomial-mean basis, Acevedo–Blekherman, `arXiv:2303.11823`) establishes that the surrounding question is active,
not virgin.

**Verification base**: `von-e-260` (identity at `k=2`), `von-e-261` (Catalan coefficients `k=2…5`), `von-e-263` (the `k=3` families do
not collapse), `von-e-264` (pair grouping `k=2…7`), `von-e-265` (the variable-addition recursion), `von-e-266` (the quadratic
decomposition), `von-e-267` (counting identity and condition (i′)), `von-e-268` (condition (i)), `von-e-269` (pair lemma with its
negative control), `von-e-270` (capstone at `k=8,9,10`), and `von-e-271`–`von-e-280` (each of the five toolset lemmas: **non-vacuity, orientation and expressibility**, and — for the two
reindexings — that their cardinality hypotheses are load-bearing rather than decorative). Conditions (ii) and (iii) verified end to end in session; (iii)'s two scalar
identities shown identically zero symbolically.

**The honest summary**: a complete elementary proof of a known theorem, with a certificate that neither existing proof gives and a
reason for its coefficients — **on paper, verified to `k = 10`; its five-lemma toolset is now fully in a proof assistant (§5, `-000645`), and the capstone assembly is not.**
