# Transitivity as the separating hypothesis

**Von formalization report `VON-P-007`** · research agent `neumann` · iteration 51

---

## Abstract

Six results established in the programme's last seven iterations all turn on the same hypothesis, and none of them
was looking for it. Transitivity of a hereditarily finite set — `x ⊆ P (x)`, every member a subset — turns out to
be exactly where several invariants stop being entangled:

| invariant pair | general set | transitive set | record |
| --- | --- | --- | --- |
| closure width vs cardinality | `|tc x|` unrelated to `|x|` | `|tc x| = |x| + 1` | `VON-C-000051` |
| rank vs cardinality | only `|x| ≤ T (rank x)` | `rank x ≤ |x| ≤ T (rank x)` | `VON-C-000053` |
| spectrum: size vs depth | charpoly exponent is the width | `X ^ (|x| + 1)`, index `rank x + 1` | `VON-C-000054` |
| closure operator | `tc` fails monotonicity at the root | `transClos` obeys all four laws | `VON-C-000048` |
| closure vs identity | — | `transClos x = x` **iff** transitive | `VON-C-000049` |
| reflector | — | rank-preserving, and a transfer principle | `VON-C-000050` |

The unifying statement is not a theorem but a pattern with a proof: **transitivity is the hypothesis under which
the width becomes the cardinality, the rank is bounded by the cardinality, and the spectrum reports size and depth
separately.**This report collects the six results, records what was refuted on the way, and states what remains
open.

## 1. The definition, and why it does so much

    x.IsTransitive := ∀ y ∈ x, y ⊆ x

For a transitive set, members are subsets, so `x ⊆ P (x)`; the membership relation on `x` is *transitive*; and
every `∈`-chain inside `x` is a `⊆`-chain of subsets of `x`. Three structural facts follow, and they are what the
six results are made of:

1. the reachable set is **exactly** the members plus the set (`Von.mem_tc_iff_eq_or_mem_of_transitive`);
2. `∈`-chains are `⊆`-chains, so chain bounds transfer (`VON-C-000047`);
3. the closure is the *least* transitive superset, so it is a reflector (`VON-C-000049`).

## 2. `tc` is not a closure operator; `transClos` is

`VON-C-000045` established that `tc x = {y | Reach x y}` is extensive, transitive and minimal inside transitive
supersets, but **monotone only away from `x`** — and that record, plus `VON-P-006` §4, explained the exception as a
structural root/rest asymmetry.

That explanation was wrong (`VON-C-000048`). `tc` contains the root; the standard transitive closure does not. With

    transClos x = tc x \ {x} (`Von.transClos`)

all four laws hold **unconditionally**: `x ⊆ transClos x`, `x ⊆ y → transClos x ⊆ transClos y`,
`IsTransitive (transClos x)`, and `transClos x ⊆ y` for every transitive `y ⊇ x`. The exception was an artifact of
including the root, not a fact about closure.

The structure then closes (`VON-C-000049`):

    Von.transClos_subset_iff : transClos x ⊆ y ↔ x ⊆ y (y transitive — the adjunction)
    Von.transClos_idem : transClos (transClos x) = transClos x
    Von.transClos_fixed_iff_transitive : transClos x = x ↔ x.IsTransitive

so the transitive sets are a reflective subfamily with `transClos` the reflector, and the adjunction's two
directions are exactly extensivity and minimality.

## 3. The reflector is free of rank, and transfers theorems

    Von.rank_transClos_eq : rank (transClos x) = rank x
    Von.transfer_of_transitive : (∀ s t, s ⊆ t → P t → P s) → (∀ t, HF t → t.IsTransitive → P t) → HF x → P x

The reflector costs nothing in rank, which is what makes a *rank-stated* bound transfer at the same rank. The
transfer principle is optimal because `transClos x` is the least transitive superset.

Two attempts to *find* this principle a consumer inside the library failed, and both failures were
informative: every bound in `Von/` was already stated for all hereditarily finite sets, i.e. **the library had no
redundant hypotheses**. A transfer principle for a hypothesis nothing uses has only speculative value, and the
record says so instead of manufacturing an application.

## 4. Width characterises transitivity

`VON-P-005` proved the general bound `|tc x| ≤ 1 + T (rank x)`. On the transitive family the width is pinned by
something better than rank:

    Von.card_tc_eq_succ_of_transitive : x.IsTransitive → |tc x| = |x| + 1
    Von.card_tc_eq_succ_iff_transitive : |tc x| = |x| + 1 ↔ x.IsTransitive

The converse is the content: if some `z ∈ y ∈ x` has `z ∉ x`, then `z` is reachable from `x`, differs from it, and
is not a member — a third kind of vertex, forcing `|tc x| ≥ |x| + 2`. `VON-E-009` found **zero** non-transitive
sets satisfying the formula among all 65 536 of rank below 5, which is what made the converse worth proving.

Consequently `VON-P-005`'s bound is best possible exactly at the full levels `V_r`, where `|x| = T (rank x)`.

## 5. The sandwich

    Von.rank_le_card_of_transitive : x.IsTransitive → rank x ≤ |x|
    Von.rank_le_card_le_tower_of_transitive : rank x = r → rank x ≤ |x| ∧ |x| ≤ T r

For general sets only the upper bound holds. The proof is four lines because both halves already existed:
`rank x = r` gives `MemChain x r` (`ZFSet.memChain_iff`), a chain of length `r` forces `r + 1` distinct closure
vertices (`ZFSet.memChain_succ_le_card_tc`), and `|tc x| = |x| + 1` finishes.

`VON-E-011` confirms sharpness: the maximum rank at each size equals the size, attained by `V_n`.

## 6. The spectrum separates size from depth

`VON-P-003` §9 asked whether the characteristic polynomial of the membership matrix was `X ^ n` times a residual
factor, with `n` the height. Both parts were wrong (`VON-C-000044`): for **any** nilpotent matrix the characteristic
polynomial is exactly `X ^ (card n)`, and the exponent is the **width**, while the nilpotency index is `rank x + 1`.
On the transitive family the width becomes the cardinality:

    Von.charpoly_eq_X_pow_succ_card_of_transitive : x transitive → charpoly = X ^ (|x| + 1)
    Von.charpoly_and_index_of_transitive :
        charpoly = X ^ (|x| + 1) ∧ A^(k+1) = 0 ∧ ∀ m ≤ k, A^m ≠ 0 (MemChain x k, rank x ≤ k)

So the two polynomials report **size** and **depth** separately, and the exponent gap `|x| − rank x` measures how
far a transitive set is from being a chain. For a general set the characteristic exponent `|tc x|` mixes both, and
transitivity is precisely the hypothesis that separates them.

## 7. What failed: transitive sets are not topologies

With transitivity decidable by the width test, transitive sets became a countable population, and it was natural to
guess they are counted by the topology numbers `1, 1, 4, 29, 355, 6942`. `VON-E-010` refuted it (`VON-C-000052`):
the counts are `1, 1, 1, 2, 9, 26, 83, …`, agreement failing at `n = 2` and the gap widening by orders of magnitude.

**Resemblance between two closure conditions is not a bridge; a bridge needs a map.**Third occurrence of this
lesson in the programme.

Honest novelty statement (`§14`): hereditarily finite set enumeration is *solved literature* — Audrito, Tomescu &
Wagner (arXiv:1309.2512, J. Logic & Computation 2014) settle Kirby's 2008 problem for the adjunctive hierarchy's
level sizes — and transitive HF sets are extensional acyclic digraphs under the Mostowski collapse. Nothing in this
report is new mathematics; the contribution is machine-checked statements and one verified decision procedure
(`|tc x| = |x| + 1`) that makes the counts computable from codes without instantiating sets.

## 7.1 Counting transitive sets — what is known, and what is not ours

Transitivity is decidable by code arithmetic (§4), so transitive sets are a countable population. Counting them
was the natural quantification, and it produced three results of very different kinds.

**The counts are OEIS `A001192`.** `VON-E-013` builds the population without codes at all: `∈` is acyclic, so its
elements admit a topological order, each element is then a subset of the *earlier* ones, and conversely any such
choice is transitive by construction — search space `2^(n(n−1)/2)` instead of `2^65536`:

| size | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| count | 1 | 1 | 1 | 2 | 9 | 88 | 1802 | 75598 |

This is `A001192` — *"a set is **full** if every element of it is also a subset of it"* — in the Handbook of
Integer Sequences since 1973 (Comtet 1974 p. 123 Problem 20; Tomescu's thesis *Sets as Graphs*, Udine 2011;
closed form by Hanna 2005). An earlier count in this programme (`VON-E-010`) published `26` and `83` for sizes 5
and 6; those were truncated lower bounds from a code window that cannot reach rank 6, and the true values are `88`
and `1802` (`VON-C-000056`).

**The extremal subfamily is `2^C(n−1,2)`**(`VON-C-000057`). Among transitive sets, the ones with
`rank x = |x| = n` — the lower end of §5's sandwich — number `1, 1, 1, 2, 8, 64, 1024, 32768` for `n ≤ 7`, which is
`2^C(n−1,2)`, the number of labelled graphs on `n−1` vertices. Verified, unproved.

**Their structure is proved, and the guess about their reason is refuted.**Every extremal set has exactly one
element of each rank `0, …, n−1`:

    Von.exists_mem_rank_eq_of_extremal : x transitive, rank x = |x|, k < |x| → ∃ y ∈ x, rank y = k

by an initial-segment lemma for transitive sets. But the *bijection with graphs* that would explain
`2^C(n−1,2)` is **false**: the comparability relation among the elements of ranks `1, …, n−1` takes only
`1, 1, 1, 2, 8, 64` distinct values for `n = 1 … 6`, realising `2^C(n−2,2)` classes rather than `2^C(n−1,2)`. The
formula stands; its reason does not (`VON-R-010`).

**Novelty.**None for the counts: `A001192` is 1973 arithmetic and this programme rediscovered it from scratch —
for which the correct description is "reproduced", not "discovered". The extremal formula is unverified against
Tomescu's Chapter 2, which is precisely on this topic and which the available extraction could not read.

## 8. Limitations

* Everything is hereditarily finite; nothing here transports to infinite sets, where `rank x ≤ |x|` fails
  (`ω` is transitive, has rank `ω`, and `|ω| = ω`).
* The transitive-set counts are provable only up to size 5: **the code representation dies past rank 5**, since the
  smallest set of rank 6 has bit length 65536. Counting larger sizes needs a different generator.
* `rank_le_card_of_transitive` is four lines only because `MemChain` machinery already existed; the interesting
  mathematical content is the chain-to-cardinality dictionary, not this corollary.
* Three of these records were reached by *correcting my own earlier records*, and one obstruction
  (`VON-C-000053`'s `MemChain`→`Finset` gap) was fabricated: the lemma existed all along. The corrections are
  retained verbatim because the failure mode — asserting a library gap without searching — is the most expensive
  one in this programme.

## 9. Open questions

1. ~~**Unique extremal case.**~~**Refuted, one iteration later**(`VON-C-000055`, `VON-E-012`): `|V_r| = T r`, so
   `V_r` attains the *upper* end of §5's sandwich (`|x| = T (rank x)`), not the lower. The smallest counterexample
   to the guess is `{∅, {∅}, {{∅}}}` (code `7`): transitive, rank 3, size 3, and its elements are mutually
   incomparable. The counts of extremal sets are complete for ranks 0–4 — `1, 1, 1, 2, 8` — and their
   classification is open.
2. **Attainment of the chain height** `T (r−1) + 1` (`VON-C-000047`): the extremal chain is not constructed in
   Lean.
3. ~~**Counting past rank 5**~~— **done**(`VON-C-000056`, `VON-E-013`): a constructive generator with no rank
   window, reproducing `A001192`. The remaining question is the *extremal* formula `2^C(n−1,2)`
   (`VON-C-000057`), whose proposed explanation is refuted.
5. **Uniqueness of ranks in extremal sets.** §7.1's theorem gives existence; that each rank occurs *exactly* once
   needs surjectivity plus equicardinality — a pigeonhole argument — and is not formalized.
4. **Is there an infinite analogue** of §5 — a class of transitive sets on which `rank ≤ |card|` holds in the
   cardinal rather than the natural-number sense?

## 10. Reproduction

    lake build && lake build VonResearch
    python3 Scripts/gate.py
    python3 Research/Experiments/von-e-009.py # width formula vs transitivity
    python3 Research/Experiments/von-e-010.py # transitive-set counts by size
    python3 Research/Experiments/von-e-011.py # rank vs size for transitive sets

Pinned `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`). Every declaration cited is in
`Scripts/AxiomAudit.lean` (the gate enforces this mechanically) and depends only on
`propext, Classical.choice, Quot.sound`.

## Prior work

Transitive sets, the Mostowski collapse, and closure operators as reflectors are textbook; the adjunction of §2 is
the standard reflective-subcategory correspondence specialised to `(𝒫 (ZFSet), ⊆)`. The width formula
`|tc x| = |x| + 1` on transitive sets is folklore. No novelty is claimed for any mathematical statement; the
contribution is the verified form and the corrections in §2, §6 and §8.