# VON-P-015 — The Ackermann code is a linear extension of inclusion, and how far it is from being the order

**Status:** manuscript. Every cited declaration is audited by `Scripts/AxiomAudit.lean`; gate `PASSED` at 503 declarations.
**Records:** `VON-C-000273`, `-000274`, `-000275`, `-000276`, `-000277`, `-000278`, `-000279`. **Experiments:** `VON-E-111`, `-112`, `-113`.

## 1. The object

For a hereditarily finite set `x`, the Ackermann code is

    A(x) = Σ_{y ∈ x} 2 ^ A(y), A(∅) = 0,

implemented as `Von.enc` with `Von.enc_eq_sum` writing it as a sum over the elements of `x`. The map `A` is a bijection between hereditarily finite sets
and the naturals (`Von.ackermannEquiv`), so it carries a **total order** on sets back from `ℕ`. Inclusion `⊆` is a partial order. This paper is about the
relation between the two.

## 2. Three facts about the relation, all in the library

**Theorem 1 (monotonicity).** `x ⊆ y ⟹ A(x) ≤ A(y)` — `Von.enc_mono`.

The proof is a one-line observation that took an experiment to notice: `A` is a sum of positive terms over the members of `x`, and `x ⊆ y` says exactly
that the member set of `x` is contained in that of `y`. There is no combinatorial content. `VON-E-111` measured 0 violations in 65 inclusion pairs and
reported it as a finding; `VON-C-000273` records why that was a mistake.

**Theorem 2 (strictness).** `x ⊂ y ⟹ A(x) < A(y)` — `Von.enc_lt_enc_of_ssubset`.

Immediate from Theorem 1 and injectivity (`Von.enc_injective`).

**Theorem 3 (non-reflection).**There are `x`, `y` with `A(x) ≤ A(y)` and `x ⊄ y` — `Von.enc_mono_not_reflect`; witness `x = {∅}`, `y = {{∅}}`, codes
`1` and `2`.

Theorems 1–3 say: **`A` is a strict order embedding of `(HF sets, ⊊)` into `(ℕ, <)`, hence the code order is a linear extension of inclusion.**A linear
extension is, by construction, a total order that agrees with the partial order wherever the partial order is defined — and it necessarily adds comparisons
between incomparable elements. Theorem 3 is the statement that it adds some; the rest of the paper measures how many.

## 3. How many

Fix a finite universe `U` of sets and count ordered pairs `(x, y)` with `x ⊆ y ⊆ U`.

**Theorem 4 (`Von.sum_pow_card_powerset`).**For a finite set `s` and any `k`,

    Σ_{t ⊆ s} k ^ |t| = (k + 1) ^ |s|.

**Theorem 5 (`Von.card_subset_pairs`).**The number of ordered pairs `x ⊆ y` over the power set of `s` is `3 ^ |s|`.

**Proof of Theorem 5.**Group the pairs by their second coordinate: `y` admits exactly `2 ^ |y|` choices of `x ⊆ y`, because those choices are precisely the
subsets of `y` (`(s.powerset.filter (· ⊆ y)) = y.powerset` when `y ⊆ s`). Summing `2 ^ |y|` over `y ⊆ s` is Theorem 4 at `k = 2`. ∎

**The bijective reading of Theorem 4.**For fixed `k`, a subset `t ⊆ s` together with a colouring of `s \ t` by `k` colours is the same data as an
assignment to each element of `s` of one of `k + 1` states — "in `t`", or one of the `k` colours. Counting assignments gives `(k + 1)^|s|` directly; the
sum is the same count grouped by `t`. At `k = 1` Theorem 4 degenerates to `Finset.card_powerset` (`card (powerset s) = 2 ^ |s|`), which is why the general
form is the right one to state: it contains the elementary counting fact and the three-state count as its two smallest cases.

## 4. Consequence: the distortion is total

Take `U` to be the population of all sets of rank `≤ r`. That population **is** the power set of the rank `≤ r-1` level, of size `N = N_{r-1}`
(`Von.ackermannEquiv` makes the level sizes explicit). Total ordered pairs: `N_r² = 4^N`. Pairs with `x ⊆ y`: `3^N`. So the fraction of comparisons the code
order makes that are genuine inclusions is

    (3/4)^N.

    r = 2: 0.5625 r = 3: 0.3164 r = 4: 0.01002 r = 5: (3/4)^{65536} ≈ 10^{-8192}

This tends to zero super-exponentially. **The code order is not "inclusion plus a few extra comparisons": asymptotically it consists almost entirely of
comparisons inclusion does not make.**The distortion is the dominant part of the structure, not a defect at its edges.

## 5. Why no characterisation was found, and what replaced it

Several earlier investigations asked for the class of sets on which `A` order-reflects — i.e. `A(x) ≤ A(y) ⟹ x ⊆ y`. §4 answers why no natural class was
found. The reflecting pairs are a fraction `(3/4)^N` of all pairs, so the region is **measure-zero**, and any characterisation must be structural rather
than metric. Two data points from `VON-E-112` support this and are recorded as such:

* over the rank `≤ 3` population, **55** of the 120 code-ordered pairs violate inclusion;
* among pairs where **both** sets are transitive, **1** of 15 still violates it — witness

      x = {∅, {∅}, {{∅}}} A = 7 transitive, not an ordinal
      y = {∅, {∅}, {∅, {∅}}} = 3 A = 11

  with `x ⊄ y` because `{{∅}} ∉ 3`. Every member of `x` is an ordinal; only the assembly is not. So "transitive on both sides" cannot be the
  characterisation, and the obstruction is not exotic membership.

Over the von Neumann ordinals the picture is the opposite and is the classical one (matching `Von.enc_nat_strictMono`): nesting makes the code order and
inclusion agree, **0** violations over 4 ordinals.

## 6. What is proved, what is measured, what is open

| statement | status |
| --- | --- |
| `x ⊆ y ⟹ A x ≤ A y` | proved (`Von.enc_mono`) |
| `x ⊂ y ⟹ A x < A y` | proved (`Von.enc_lt_enc_of_ssubset`) |
| `A` order-reflecting fails | proved (`Von.enc_mono_not_reflect`) |
| `Σ_{t ⊆ s} k^{|t|} = (k+1)^{|s|}` | proved (`Von.sum_pow_card_powerset`) |
| `#{x ⊆ y} = 3^{|s|}` | proved (`Von.card_subset_pairs`) |
| transitive-on-both-sides is insufficient | **measured**(1 of 15), witness named, not formalised |
| ordinals reflect | **measured**(0 of 4); classical, and the library has `enc_nat_strictMono` for the monotone half |

**Open, and it is one question, not a programme:** is there *any* structural class strictly containing the ordinals on which `A` order-reflects? §5 rules out
the obvious candidate and §4 says the region is thin, so a negative answer is plausible and would be a cleaner theorem than a classification.

## 7. Method notes

Three things in this programme's recent history bear on the credibility of the results above, and are stated because they changed the work:

1. **A measurement of a tautology is not evidence.** `VON-E-111`'s zero violations were forced by monotonicity of a sum (`VON-C-000273`). The experiment
   was replaced by its one-line proof, and the *converse* became the object of study.
2. **A computation disagreeing with an audited theorem is evidence about the computation.** `VON-E-112`'s first run found a violation *among the ordinals*,
   impossible by a known theorem; the ordinal predicate was checking only consecutive comparability. Strengthening the test gave 0 violations
   (`VON-C-000273`), and the same discipline later caught `VON-C-000270`'s counterexample construction, which was wrong in a way that made it prove the
   opposite of its claim (`VON-C-000272`).
3. **An addition claimed as new must survive a name search.** `VON-C-000274` proved `enc_le_of_subset` and proposed its "reframing" as a contribution;
   both were already in the library as `enc_mono`, `enc_lt_enc_of_ssubset` and `enc_mono_not_reflect`, the last with the same witness. The module was
   deleted (`VON-C-000275`), and the rule — grep the head and tail of the intended name before writing — produced the name search that justified
   Theorem 4 (`VON-C-000277`).

## References

Internal only, by design: every claim above is tied to a declaration in `Von/` and a record in `Research/Conjectures/`. External literature on the
Ackermann encoding is classical (Ackermann's bijection; `Von.ackermannEquiv` re-derives it); **no novelty is claimed for the encoding itself**, only for the
quantitative statement of §4 within this programme's infrastructure.
