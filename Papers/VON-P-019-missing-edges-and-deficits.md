# VON-P-019 — What a family is missing: the deficit, its missing edges, and what determines a rung

*Formalization report. Every statement below is a proved theorem of `Von` unless its row or sentence says **measured**; the declaration name is given in each case.
Three claims made during this programme were wrong and are corrected here rather than dropped — §7 and §8 exist because of them. No novelty is claimed for any
individual identity; see §9.*

## 1. What this is about

Fix a level function `lvl` on `ℕ` and a family `F` graded by it: `u ∈ F.kids v` implies `lvl u < lvl v`. The programme's earlier papers studied when `F` attains
the **level maximum**, the family `levelFull lvl v = {u < v | lvl u < lvl v}` (that is `VON-C-000411` and `Von/GraphTheory/LevelChain.lean`). This report asks the
quantitative question that follows: *when `F` is below the maximum, by how much, and in what units?*

The answer turns out to be combinatorial rather than arithmetic: the shortfall — the **deficit**

    D(r) = (levelFull lvl).total r n − F.total r n

— is a count of chains. Everything below is either that identity, a consequence of it, or a statement about which further invariants determine the *distribution* of
how badly each chain misses.

## 2. The deficit is a count of chains (`VON-C-000417`)

`total` is a sum of `chainCount`s, and a chain count is the cardinality of a chain set (`chainCount_eq_card_chains`). Since `F.chains ⊆ levelFull.chains` pointwise
(`chains_mono`), each term subtracts cardinally and `Finset.sum_tsub_distrib` lifts that to the totals:

    Von.LevelFamily.total_sub_total_eq_card_sdiff :
      (levelFull lvl).total r n − F.total r n = Σ_{v ≤ n} #(chains_full r v \ chains_F r v)

What is in the difference is decided by the one conjunct of `mem_chains_iff` that is not shared by a subfamily. `mem_chains_iff` has four: cardinal, top, chain
condition, height bound. For a subfamily the first, second and fourth are identical, so

    Von.LevelFamily.not_mem_chains_iff :
      s ∈ (levelFull lvl).chains r h → (s ∉ F.chains r h ↔ F.HasMissingEdge s)

where `HasMissingEdge F s` says `s` has a consecutive pair `x < y` — nothing of `s` strictly between — with `x ∉ F.kids y`. This is exactly `¬ F.IsChainOn s`, named
because the deficit is written with it:

    Von.LevelFamily.total_sub_total_eq_card_missing :
      D(r) = Σ_{v ≤ n} #(missing chains topped at v)

So the deficit counts full chains carrying at least one missing edge, for every rung and with no hypothesis beyond the grading. This was measured on 3,072 family-rung
cases before it was proved (`VON-E-211`, `VON-C-000412`); the proof is three lines of consequence and the measurement is now redundant.

## 3. The plateau in chain form, and why it is the version that transfers (`VON-C-000417`)

A corollary of the same counting is the sharpest equality statement the programme has:

    Von.LevelFamily.total_eq_iff_forall_not_hasMissingEdge :
      F.total r n = (levelFull lvl).total r n ↔ ∀ v ≤ n, ∀ s ∈ (levelFull lvl).chains r v, ¬ F.HasMissingEdge s

Compare it with the *gap* characterisation of `VON-C-000411`, `total_eq_levelFull_iff`, which says the totals agree exactly when every omitted pair spans a level gap
of at least `n − r + 2`. That statement is checkable from the omissions alone, and it needs three hypotheses on the level profile: label-monotonicity
(`u < v → lvl u ≤ lvl v`), the height bound `lvl a ≤ a`, and the occupation of every level inside `{0, …, n}`. The third fails on the code layer above level 4
(`VON-C-000413`: the smallest code of height `k` is a tower). The chain form above needs **only** the grading. So the version that transfers to codes is the chain
form; the version that computes is the gap form. They are not competitors, and the literature of this programme got their relative standing wrong for one iteration
before measuring it.

## 4. Deficit plus excess is the missing-edge total (`VON-C-000418`)

Write `k(s)` for the number of missing consecutive pairs a chain `s` carries — `(missingPairs F s).card`, with `ConsecutivePair` the "nothing between" relation.
Two elementary facts about `k`:

* `snd_injOn_missingPairs` — the **upper member of a missing pair determines the pair**: if `(x,y)` and `(x',y)` are both consecutive in `s` then `x = x'`, since
  otherwise one lies strictly between the other and `y`;
* `card_missingPairs_le` — a chain of `k` nodes carries **at most `k − 1`** missing edges, because the upper members are distinct and the least node of `s` is
  never one of them.

Then, per chain, `[k ≥ 1] + (k − 1) = k`, so

    Von.LevelFamily.deficit_add_excess_eq_missingEdgeTotal :  D(r) + excess = missingEdgeTotal

with `excess = Σ over chains of (k − 1)` and `missingEdgeTotal = Σ over chains of k`. The point of the construction is methodological: an earlier version of this
identity (`VON-C-000412`) defined the correction as `P − D` and was therefore a tautology, and had to be retracted. Here the correction is computed from the chains,
and the identity is a theorem.

Its immediate corollary is the linearity criterion:

    Von.LevelFamily.deficit_eq_missingEdgeTotal_iff :
      D(r) = missingEdgeTotal  ↔  every full chain carries at most one missing edge

## 5. Rung 2: the elbow condition (`VON-C-000416`, `VON-C-000418`)

At rung 2 a chain has three nodes and therefore two edges, so "at most one missing edge" is "not both missing". A chain with both edges missing is a two-step path
`x → y → z` in the omission set, so the criterion becomes structural: call `y` an **elbow** when it is both the top of one omitted pair and the bottom of another.
Then

    at rung 2,  D = P  ⟺  no elbow exists,

measured on **768 of 768** families of the `(1,1,2,1,1)` profile with no exception (`VON-E-213`). The rungs that disagree are informative: at rungs 1 and 4 the
deficit is always linear while 432 families have elbows, because an elbow only breaks linearity when its two edges fit inside a chain of `r+1` nodes — a rung-1 chain
has a single edge and a rung-4 chain on this profile uses every level. So "linear iff no elbow" is a **rung-2** statement, and the general criterion of §4 is the one
that holds everywhere.

## 6. What determines the distribution (`VON-C-000419`)

Let `n_k` be the number of full chains with exactly `k` missing edges. Then `D = Σ_{k≥1} n_k` and `P = Σ_{k≥1} k·n_k` — two moments of an `r`-parameter family. Two
measurements decide how much of the distribution is recoverable.

**`(D, P)` fails at rung 3, constructively.** On `(1,1,2,2,1)` at rung 3 the pair `(D, P) = (12, 17)` is realised by two families with distributions
`(4, 7, 5, 0)` and `(4, 8, 3, 1)`; 18 of the 54 distinct pairs at that rung are ambiguous. On the smallest fibre `(1,1,2,1,1)` there is no ambiguity at any rung — a
census confined there would have concluded the opposite.

**One further invariant suffices.** With `Z = Σ_{k≥2} n_k`, the tail count, `(D, P, Z)` has zero ambiguity on all 15 profile-rung cells. The same holds for the pair
count `M = Σ_k C(k,2)`: `(D, P, M)` shows zero ambiguity on all 15 cells, including the ambiguous rung-3 cell above. The linear system
`D = n₁+n₂+n₃`, `P = n₁+2n₂+3n₃`, `M = n₂+3n₃` has determinant 1, so the distribution is recovered exactly — and, unlike the tail count, `M` has a closed form
(§7). So the rung-3 distribution is not merely *determined* but *computable*.

## 7. When two omitted edges share a chain (`VON-C-000420`, `VON-C-000423`)

For `M` one needs to count, for each pair of omitted edges, how many chains realise both.

**Geometry is necessary.** Two *distinct* consecutive pairs `(a,b)`, `(c,d)` of one chain satisfy `lvl b ≤ lvl c` or `lvl d ≤ lvl a` — level intervals cannot overlap in
their interiors. This is `Von.LevelFamily.edge_levels_disjoint`, proved from `chains_lvl_lt` alone (levels rise along a chain with the node order). Measured on
29,408 families: of **135,376** realised co-occurring omitted pairs, **no** violation. Distinctness is a real hypothesis — the lemma is false for a single pair,
which is trivially both `(a,b)` and `(c,d)` — and the census could not have found that, since it compared distinct edges only.

**Geometry is not sufficient, and capacity is not a binomial.** Of the geometrically permitted pairs, 450,368 — 77% — are realised by no chain. Counting the rest is
a filling problem: a chain of `r+1` nodes realising both edges is determined by its **level set** together with a choice of one node at each chosen level, the four
edge nodes being forced. So the count is the **elementary symmetric function**

    Σ over s-element subsets L of the free levels of  Π_{h ∈ L} mult(h),    s = r + 1 − 4  (or r + 1 − 3 when the edges share a node),

of the free-level multiplicities. `VON-E-217` confirms it on 1,742 pair-checks across five profiles including `(2,2,2)`: zero mismatches. It reduces to the binomial
`C(#free levels, s)` exactly when every free level carries one node — the chain profile, and not the repeated-level case this programme exists for.

**This is a correction, and the reason it was needed is the interesting part.** `VON-C-000421` claimed the binomial in general and checked it on 2,561,056 pairs of
*omitted* edges with no mismatch. The claim is nevertheless false: profile `(1,1,2,1,1)` at rung 4 with edges `(0→1)` and `(3→4)` has a single free level holding two
nodes, so the true count is 2 and the formula gives `C(1,1) = 1`. The census could not see it because in those fibre families a node's kids form a *nonempty* subset of
the previous level, so an edge out of a singleton level is **forced** and can never be omitted — the tested pairs never left a multi-node level free. The census was
correct on its domain; the claim was wider than the domain, and the widening was never tested.

## 8. Three retractions, and what they cost

This programme produced three wrong claims, each retracted in place and each retracted for a different reason. They are listed because the pattern is the result.

1. **A tautology mistaken for an identity** (`VON-C-000412`). The correction term was defined as `P − D`, so `D + Q = P` held by construction and confirmed nothing.
   Repaired in §4 by defining the correction from the chains.
2. **A universal claim tested only on the cases the application produces** (§7). The formula was evaluated only on omitted pairs, because the deficit only consumes
   those; the distinguishing cases were non-omitted pairs, structurally impossible in the fibre families. The repair is to evaluate candidate formulas on all pairs.
3. **A hypothesis omitted from a lemma** (`VON-C-000420`). `edge_levels_disjoint` is false without distinctness, and no distinct-pairs census can refute a statement
   quantified over all pairs.

The common shape: **an experiment that ranges over the objects the application needs cannot test a statement about all objects.** Every one of the three was caught by
asking what the measurement's domain was, not by looking for errors in the proof.

## 9. What is not claimed

* §7's elementary-symmetric-function count is **measured**, not proved. The structural reading (a chain is a level set plus one node per level) is what the
  measurement rests on and is elementary; the counting identity over multiplicities has been checked on 1,742 pairs, not formalised. The one arithmetic step of the
  binomial special case *is* formalised: `Von.add_choose_eq_three`, Vandermonde for three blocks.
* §6's determinacy claims are determinations over the distributions *realised on the censused profiles*. A profile whose level multiplicities are large may realise
  distributions not seen here; the `(D, P, M)` claim was tested on profiles with multiplicities up to 3.
* §5's elbow wording is a consequence of §4 at rung 2, but the phrase "a node that is both the top of one omitted pair and the bottom of another" also requires the
  observation that a three-element set's consecutive pairs are exactly its two adjacent ones; that lemma is not yet formalised.
* No claim is made that any of the identities here is new. `Σ over chains C(k,2) = Σ over pairs of edges #(chains through both)` is a double count; Vandermonde is
  classical; "the deficit is a chain count" is a subtraction of sums. What is specific to this report is the assembly, the identification of `M` as both sufficient
  and closed-form, and the three corrections of §8.

## Appendix — declarations cited

`Von.LevelFamily.total_sub_total_eq_card_sdiff`, `total_sub_total_eq_card_missing`, `not_mem_chains_iff`, `HasMissingEdge`, `missingPairs`,
`ConsecutivePair`, `missingChains`, `mem_missingChains`, `total_eq_iff_forall_not_hasMissingEdge`, `deficit_add_excess_eq_missingEdgeTotal`, `excess`,
`missingEdgeTotal`, `deficit_eq_missingEdgeTotal_iff`, `card_missingPairs_le`, `card_missingPairs_le_two`, `snd_injOn_missingPairs`,
`hasMissingEdge_iff_missingPairs_nonempty`, `edge_levels_disjoint`, `total_eq_levelFull_iff`, `far_of_maximal`,
`total_lt_levelFull_of_near_omission`, `add_choose_eq_three`, `chains_lvl_lt`, `mem_chains_iff`, `chainCount_eq_card_chains`.
All are audited (`Scripts/AxiomAudit.lean`) and none depends on more than `propext`, `Classical.choice`, `Quot.sound`.

Experiments cited, all deterministic with sibling `.json` artefacts: `VON-E-211` (deficit model), `-213` (elbow census), `-214` (distribution determinacy),
`-215` (co-occurrence geometry), `-216` (the binomial, and its hidden domain), `-217` (the elementary symmetric function, and the correction).
