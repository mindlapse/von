# Cross-level incomparable pairs: parity proved, an interval measured three times, and a mechanism measured in both halves

**Von preprint VON-P-014** — formalization report
**Status:** draft. §3 is proved and formalised; §4 and §5 are measured, and say so.
**Lean sources:** `Von/SetTheory/CrossLevel.lean` (definition and parity), `Von/LinearAlgebra/MatrixEdgeCount.lean`
**Verification:**Lean `v4.36.0`, Mathlib `v4.36.0`; axiom audit in `Scripts/AxiomAudit.lean`
**Experiments:** `VON-E-042`, `VON-E-070`, `VON-E-088`, `VON-E-089`

---

## Abstract

For a hereditarily finite set `x`, partition its transitive closure by rank. A pair of vertices at **different** ranks is
*incomparable* when neither is a member of the other. Write `c(x)` for the number of unordered such pairs.

Two facts hold over every population on which they have been tested. `c(x)` is **even** — and this is proved. And for every level
profile of `x`, `c` takes **every** integer between its minimum and maximum on that profile — an interval property, measured three
times by independent implementations and still unproved.

This paper reports both, and reports what is known about *why* the interval property holds. A mechanism was proposed: profile
classes are connected under single-membership toggles, and a toggle changes `c` by at most one, so a discrete intermediate-value
argument gives the interval. **Both halves of that mechanism have now been measured true.**Neither is proved. The paper's purpose
is to leave the two halves stated in the form in which they would be proved, rather than as a single unexplained observation.

---

## 1. Definitions

Let `x` be a hereditarily finite set with transitive closure `V = tc x` and rank function `ρ : V → Ordinal`. Write `u ∈ v` for
membership.

- **Level** `L_r = {v // ρ v = r}`. The **level profile** is the sequence `(|L_0|, |L_1|, …)`.
- **Cross-level pair**: an unordered pair `{u, v}` with `ρ u ≠ ρ v`.
- **Incomparable**: `u ∉ v` and `v ∉ u`. (Note `u = v` is excluded by `ρ u ≠ ρ v`.)
- `c(x)` = the number of unordered incomparable cross-level pairs of `x`.
- `crossNonEdges x` = the set of ordered such pairs; `c(x) = |crossNonEdges| / 2`.

Two elementary facts are used throughout and are part of the formal development: `crossNonEdges` is closed under swapping
(`Von.swap_mem_crossNonEdges`), and a cross-level pair consists of **distinct** vertices (`Von.disjoint_sameRank_crossNonEdges`
gives the same-rank case, which is excluded by construction).

## 2. Why the object is natural

The membership matrix `A u v = [u ∈ v]` is the central object of this series (`VON-P-013`). Its entries are 1 exactly on
**comparable** pairs, and its diagonal is zero by irreflexivity. Cross-level *incomparable* pairs are therefore the pairs of
vertices at different ranks on which `A` and `Aᵀ` vanish simultaneously — the places where the rank order and the membership
relation disagree. `c(x)` measures that disagreement.

## 3. Parity (proved)

**Theorem 3.1**(`Von.even_card_crossNonEdges`). `|crossNonEdges x|` is even.

Equivalently `Von.card_crossNonEdges_eq_two_mul`: `|crossNonEdges x| = 2 · c(x)`. The proof is an involution argument: the swap
`(u, v) ↦ (v, u)` has no fixed point on ordered cross-level pairs, because a fixed point would need `u = v` at different ranks.

This is the only part of the paper that is machine-checked **about sets**. A second machine-checked parity statement now exists in
the coded representation (§12), where the argument is an instance of a general fact about any rank function.

## 4. The interval property (measured, three times)

**Observation 4.1.**Over all sets below rank 5, and for each level profile separately, the set of attained values of `c` on that
profile is a contiguous range of integers.

Measured independently by `VON-E-042` (21/21 profiles), `VON-E-070` (20/20, different population cut) and `VON-E-088` (14/14, with a
size bound of 1,500 sets per profile). The three implementations agree, including after correcting two bugs of ours (§6).

The property is **not** a consequence of parity: parity fixes the values to one congruence class, and an interval contains many
integers of one parity, so parity alone gives nothing. Conversely the interval property does not imply parity. They are
independent.

## 5. The mechanism (measured in both halves)

**Mechanism 5.1.**Within a fixed level profile, the graph whose vertices are the sets of that profile and whose edges are
single-membership toggles is **connected**(5.1a), and each toggle changes `c` by **at most one**(5.1b). Given (5.1a) and (5.1b),
Observation 4.1 follows: join a minimum-`c` set to a maximum-`c` set by a path; along it `c` moves in steps of size `≤ 1`, so no
integer between the extremes is skipped.

`VON-E-089` tests exactly this, toggling where the toggle lives — choose nodes `a`, `b` of the tree, add `a` as a child of `b`,
rebuild every ancestor, intern the result — over all 65,536 sets of rank ≤ 4:

| claim | result |
| --- | --- |
| 5.1a connectivity, per profile | **14 / 14 tested profiles connected** |
| 5.1b step bound | **`Δ ∈ {0, −1}`**: 9,409 adjacent pairs with `Δ = 0`, 2,560 with `Δ = −1`, **none with `|Δ| ≥ 2`** — see §5.1 for the exact split |

### 5.1 The step bound is a dichotomy, not a bound

`VON-E-090` classifies every within-class adjacency (11,969 of them, **zero exceptions**):

| case | condition | `Δc` | count |
| --- | --- | --- | --- |
| new member | `a ∉ tc b` | **−1, always** | 2,560 |
| already member | `a ∈ tc b` | **0, always** | 9,409 |

Rank-raising toggles (`ρ a ≥ ρ b`) change the profile and are therefore **never** within-class adjacencies — zero cases. So the step bound is not
merely satisfied: it is exact. A toggle that creates a new comparability lowers `c` by exactly one; a toggle that adds a membership already implied by
the transitive closure changes nothing, because it adds no comparability.

### 5.2 The two edge types are complementary

Keeping only the informative toggles (`a ∉ tc b`, `Δc = −1`) and discarding the inert ones disconnects the class in **12 of the 14** tested profiles;
the two survivors are the singleton profiles `[1]` and `[1, 1]`, where connectivity is vacuous. So the inert toggles are not merely the majority —
**they are load-bearing**: the graph the mechanism needs cannot be thinned to its informative edges. Conversely the informative edges are the only ones
that move the count. A proof must therefore use connectivity and the step bound *together*; it cannot be decomposed into "prove connectivity, then
count".

**A correction to how the mechanism is usually stated.**It is tempting to say "a toggle changes `c` by exactly one". That is
false: most adjacencies have `Δ = 0` — connectivity is largely carried by same-count edges. The correct statement, and the one the
argument needs, is **"toggles never move `c` by more than one"**.

## 6. Two bugs, and what they teach

The first two attempts to test 5.1 failed, and both failures were ours.

- `VON-E-071` canonicalised vertices by sorting nested tuples through `repr` and timed out at 285 s. Cost, not mathematics.
- `VON-E-088` encoded each set by the `(id, id)` membership pairs of its **transitive closure**. Toggling a membership changes the
  closure, so mechanism-neighbours were never adjacent, and the run reported `components == size` on almost every profile — which
  looks like a refutation of connectivity and is not. **The object is "sets differing by one membership"; the proxy was "encodings
  differing by one pair".**The same experiment also reported the interval property false on every profile, from comparing value
  *lists* rather than value *sets*, so that two sets with equal counts failed `[0, 0] ≠ [0]`.

Both are the same species of error as `VON-C-000199`'s wrongly-scoped 3-cycle argument: a coordinate system or a comparison that
silently answers a different question.

## 7. What a proof needs

**Component 5.1b** looks provable and is the natural next target. Adding `a` to the children of `b` changes the rank of `b` and of
its ancestors, so the effect on `c` is not obviously local — but parity (`Theorem 3.1`) constrains it, since `c` stays even
throughout.

**Component 5.1a** is the harder and more interesting statement: within a level profile, the graph of hereditary finite sets under
single-membership toggles is connected. Nothing in this library bears on it, and it is a statement about the graph of `HF` itself
rather than about any one set.

**Status, stated plainly.**The interval property is measured, its mechanism is measured in both halves, and neither is proved.
The contribution of this paper is to separate the statement from its explanation, and to leave the explanation as two claims that
are individually checkable, individually refuted-or-proved, and — as measured — both true.

## 8. Novelty, honestly

The parity result is elementary and almost certainly known in some form. The interval property is *not* claimed as new
mathematics: "attained values form an interval" is a discreteness phenomenon of the kind studied in combinatorial commutativity and
jump systems, and the honest statement is that we have not surveyed that literature. What is specific here is the object — `c(x)`
for hereditarily finite sets, the count of places where the rank order and the membership relation disagree — and the mechanism.

## Appendix: Lean declarations used

| declaration | statement |
| --- | --- |
| `Von.crossNonEdges_mem_tc` | a cross-level pair lies in the transitive closure |
| `Von.swap_mem_crossNonEdges` | the set of ordered cross-level pairs is closed under swapping |
| `Von.disjoint_sameRank_crossNonEdges` | same-rank pairs are excluded by construction |
| `Von.even_card_crossNonEdges` | **Theorem 3.1**: the number of ordered cross-level pairs is even |
| `Von.card_crossNonEdges_eq_two_mul` | `|crossNonEdges| = 2 · c` |

## 9. The interval property, made rigorous

§5's mechanism was measured; this section closes the logical chain with a theorem.

**Measured (complete population, `VON-E-106`).**For every rank profile of rank ≤ 4 and every pair of coordinates `(i,j)` of the pairwise vector, the
realised set satisfies two properties, with **no exceptions in 753 coordinate pairs**:

* **(row-convexity)** for each realised value `x` of coordinate `i`, the realised values of coordinate `j` form a contiguous interval;
* **(row overlap)** consecutive `x`-rows have intersecting `j`-intervals.

**Proved (`Von.exists_Icc_of_chain`).**Let `X ⊆ ℕ` be an interval of rows, each row `x` carrying a nonempty interval `[lo x, hi x]`, and suppose
consecutive rows intersect in both directions, `lo x ≤ hi (x+1)` and `lo (x+1) ≤ hi x`. Then

    ⋃_{x ∈ X} [x + lo x, x + hi x] is an integer interval.

*Proof.* Partition `X` into the rows starting at or below `w` and those starting above it, for a fixed `w` between the min and max of the union. Both parts
are nonempty. Since `X` is an interval, a **consecutive** pair `t, t+1` crosses the partition (`Von.exists_crossing_pair`). If `t` starts below and `t+1`
above, the second half of row intersection gives `(t+1) + lo (t+1) ≤ t + hi t + 1 ≤ w`, contradicting `w < (t+1) + lo (t+1)`
(`Von.below_then_above_false`); if `t` starts above and `t+1` below, the first half gives `t + lo t ≤ t + hi (t+1) < w`, contradicting `w < t + lo t`
(`Von.above_then_below_false`). Hence no `w` is missed. ∎

**Corollary.**With the measured hypotheses, the projection of the realised pairwise vectors onto the sum of two coordinates is an interval; hence
`#crossNon = 2 Σ_{a<b} d_{a,b}` takes **every even value** between its minimum and maximum within a fixed rank profile.

**What the theorem contributes that the measurement could not.**The measurement is a statement about one population; the theorem is a statement about any
family of rows with the two structural properties, and it identifies *which* property does the work. In particular it shows that the two halves of row
intersection are not interchangeable — each kills one order in which the partition can be crossed — which is exactly why `VON-E-107` finds a two-row
counterexample to each half alone.

**What remains open.**Why the realised pairwise vectors are row-convex at all, and why consecutive rows overlap. Those are properties of hereditarily
finite sets, not of intervals, and they are the genuine set-theoretic content still missing. The interval property itself is now a theorem conditional on
them, which is a strictly better position than a measurement of the conclusion.

## 10. The discrete intermediate value theorem

§9's proof was combinatorial and specific to rows of intervals. It can be replaced by a general theorem that mentions neither sets nor intervals.

**Theorem (`Von.exists_reflTransGen_eq_of_le_le`).**Let `r` be a relation on a type `α`, `f : α → ℕ`, and suppose every `r`-step moves `f` by at most
one: `r x y → f x ≤ f y + 1 ∧ f y ≤ f x + 1`. Then for any walk `ReflTransGen r a b` and any `n` with `f a ≤ n ≤ f b`, some vertex reachable from `a`
satisfies `f c = n`.

*Proof.* Induction on the walk, splitting at the start. If the first step lands at `c'` with `f c' ≥ n`, recurse into the tail. If `f c' < n`, then
`f c' ≤ f a + 1` and `f a ≤ n < f c'` force `f a = n`, so the start itself is the witness. A unit step cannot jump over a value; the only way to cross the
target is to land on it. ∎

**Theorem (`Von.exists_reflTransGen_eq_of_ge_ge`).**The same with the endpoint bounds swapped, `f b ≤ n ≤ f a`. This is **not** derivable from the first
form by relabelling the endpoints, because `ReflTransGen r a b` gives no converse walk: the target lies below the start and the walk only runs forwards. Its
proof is the mirror induction, and it is the discrete counterpart of the two non-interchangeable halves of row intersection in §5.2.

**Theorem (`Von.ordConnected_image_reflTransGen`).**Under the same step hypothesis, the set of values attained anywhere in the reachable class,

    f '' {c | ReflTransGen r a c}

is `Set.OrdConnected`, i.e. contains the interval between any two of its points: given `f c₁ ≤ z ≤ f c₂`, either `z ≥ f a` (apply the first form along
the walk to `c₂`) or `z < f a` (apply the second form along the walk to `c₁`).

**Consequence for §9.**The interval property of §9 no longer needs the chain lemma's machinery: with the ancestor-rebuild graph connected inside each
profile (`VON-E-089`, 14/14) and each edge a unit step in exactly one coordinate (`VON-E-109`, 16/16), the row values are `OrdConnected` by the theorem
above, and `#crossNon = 2 Σ d` therefore takes every even value between its minimum and maximum. §9's chain lemma remains a valid alternative proof of the
same conclusion; the two are independent, which is why both are kept.

**Statement of the remaining gap, sharply.**Everything above is proved. What is *measured* and not proved is (i) that ancestor-rebuild edges connect the
states of a fixed profile, and (ii) that each such edge moves one coordinate by exactly one. Neither statement mentions intervals, so both are now
isolated statements about a single move on hereditarily finite sets. Formalising the move is the missing infrastructure.

## 11. The toggle is the interned edit, and the profile hypothesis is necessary

§5 states Mechanism 5.1 *within a fixed level profile* without justifying the restriction. The interned representation
(`Von/GraphTheory/InternedTree.lean`, `VON-P-016`) identifies the toggle with a total operation that already has a theory:
a set is a code, its rank is its height, its transitive closure is its subtree closure, and a single-membership toggle — add one
element to one node, re-coding the ancestors as set identity requires — is `Von.rebuildCode`.

That identification makes the restriction explainable. `VON-E-123` (complete population for rank ≤ 2: 11 trees, every node, every
source, **253 edits**) finds that only **52 of 253 edits (20.6%) preserve the level profile**, and that among those 52 the unit step
(5.1b) holds with **no violations**. So:

* the unit step holds on the profile-preserving subrelation, consistently with `VON-E-109`'s 16/16;
* **the toggle leaves the fibre 79.4% of the time**, because adding an element raises the node's rank and hence every ancestor's —
  which is the exact height law of `VON-P-016` Theorem 8 read as a statement about rank.

Hence the profile hypothesis in Mechanism 5.1 is **necessary rather than convenient**: without it the toggle is not a self-map of
the space in which `c` is defined. `VON-E-122` quantifies the same instability for the height profile directly (the edit moves up to
four profile entries).

**What a proof of (5.1b) must show** is therefore exact: that `c` changes by at most one per `Von.rebuildCode`, restricted to the edits
that preserve the level profile. The layer does not prove that; it makes it statable, and it supplies the rank law the statement needs.

## 12. Parity, proved again on codes — and generalised

`Von/Combinatorics/CrossPairsOnCodes.lean` restates §1's vocabulary on the interned representation of `VON-P-016`: a node is a
code, its members are `kids`, its transitive closure is `closure`, and the rank is taken as a **parameter** `r : ℕ → ℕ`.

**Theorem 12.1**(`Von.card_crossGtOf_eq_card_crossLtOf`). For any `r : ℕ → ℕ` and any code `t`, the ordered incomparable
cross-level pairs of the closure of `t` in the two rank orders are equinumerous.

**Theorem 12.2**(`Von.disjoint_crossLt_crossGt`, `Von.card_ordered_eq_two_mul_crossCount`). The two orders are disjoint, so with
`c(t) = (crossLtOf H t).card` the ordered count is `2 · c(t)` — Theorem 3.1 of this paper, in the coded world.

**What is new is not the statement but its scope.** §3's proof is an involution argument for one population. Theorem 12.1 holds for
**every** function into a linear order, because the argument uses nothing about ranks beyond their being comparable; the
parameterisation was not a convenience but the correct level of generality, and it was also the only form in which the proofs
could be elaborated (§`VON-C-000314`).

**What is still missing.**Neither §3 nor §12 proves anything about `c`'s *behaviour* under a toggle: the unit step (5.1b) remains
measured, now in both representations (`VON-E-123`: 0 violations in the 52 profile-preserving edits of the complete rank ≤ 2
population). What the coded version adds is that a proof of (5.1b) has a definite statement to aim at: `c` moves by at most one per
`Von.rebuildCode`, restricted to edits preserving the level profile.

## 13. The unit step is exactly minus one, and rank monotonicity is its hypothesis

§5 states the unit step as "at most one", within a fixed level profile. Measured in the coded representation (`VON-E-124`, 243 trees of
rank ≤ 3 with branching ≤ 3) the picture separates cleanly into two regimes:

| hypothesis on the toggle | rows | `Δc` | level profile preserved |
| --- | --- | --- | --- |
| `a, b` in the closure, `a ∉ b`, **`height a < height b`** | 205 | **−1, every row** | 178 / 205 |
| the same with **`height a > height b`** | 1,280 | **+3 … +27** | **0 / 1,280** |

So:

* ~~inside the rank-non-raising regime the step is **exactly −1**, not "at most one" — §5's estimate is not sharp there;~~
  **WITHDRAWN — see §13.3.**This was read off a rank ≤ 3 population; at ranks 4–5 the step is −1, −2, …, −6, and every failure is a
  vertex identification.
* outside it, no unit step survives at all, and no toggle preserves the profile.

**The hypothesis of Mechanism 5.1 can therefore be weakened in form and strengthened in content.**The operative condition is not "the
toggle stays inside a fibre" but "the inserted element has lower rank than its container", which is *local* — checkable on the toggle
itself, without computing a profile. When it holds, no rank rises (§`VON-P-016` Theorem 8 gives the target's height as
`max (height a + 1) (height b) = height b`), the toggle decreases `c` by exactly one, and the mechanism's conclusion follows with room to
spare.

**The naive proof is invalid, and this matters.** "Only the pair `{a,b}` changes, so `c` drops by one" fails as an argument, because the
edit re-codes every ancestor: the pairs involving ancestors are pairs of *different nodes* afterwards. The conclusion holds in the lower-rank
regime because that re-coding is injective there and preserves rank and membership — which is a theorem to be proved, not a consequence of
a single pair changing hands. In the higher-rank regime the same re-coding moves ranks and `Δc` explodes, which is exactly what one would
expect if the injectivity-and-rank-preservation account is the right one.

**What remains open.**The implication just described is not yet proved: `c (rebuildCode a b t) = c t − 1` whenever `a, b ∈ closure t`,
`a ∉ kids b`, `height a < height b`. The obligation is explicit — injectivity of the ancestor re-coding, plus preservation of rank and of
membership under it — and it reduces to the exact height law together with the monotonicity of `Subtree`.

### 13.1 What is now proved

The rank hypothesis of §13 is half-proved, and the proved half is the one the measurement needs. In `Von/GraphTheory/InternedTree.lean`:

* `Von.height_add_depthP_le` — along a path to an occurrence of `b`, every step lowers the height by at least one, so
  `height b + depth_b(t) ≤ height t`;
* `Von.height_rebuildCode_eq_of_lt` — hence if `height a < height b` then `height (rebuildCode a b t) = height t`: **the toggle moves
  no height at all.**

That identifies the measured regime exactly. `VON-E-124`'s 205 rows with `Δc = −1` are precisely the toggles on which nothing rises;
`VON-E-124b`'s 1,280 rows with `Δc ∈ [+3, +27]` are precisely those on which the target's rank rises. The unit step is therefore not a
combinatorial accident of pair counting but the shadow of rank monotonicity.

> **Partially withdrawn (§13.3).**Rank monotonicity is *necessary* — it is what makes the maximum collapse — but it is **not sufficient**:
> the re-coding can identify two vertices, and at ranks 4–5 that drives `Δc` below −1.

**What is still missing for `Δc = −1` proper**: that the ancestor re-coding is injective and preserves membership, so that the pair count
falls by exactly the pair `{a, b}` and by nothing else. §13's warning stands — that cannot be argued from "one pair changed hands",
only from a bijection of the two closures.

### 13.2 The toggle can identify two vertices, and the count does not care

The natural proof of `Δc = −1` — "the re-coding is a bijection of the closure, so exactly the pair `{a,b}` changes hands" — **is false
in its first step**. `VON-E-125`/`VON-E-126`: in **27 of the 205** lower-rank toggles the closure of the rebuilt set is *smaller* than the
original, because the re-coded target coincides with a node already present. Minimal witness:

    t = {{0, {0}}, {{0}}}, a = 0, b = {{0}}.

Adding `0` to `{{0}}` yields `{0, {0}}`, which is exactly the **other child of the root**: the rebuilt tree is `{{0, {0}}}`, the closure
drops from 5 nodes to 4 — and `Δc = −1` regardless.

Two conclusions, and the second is the useful one:

* **the bijection proof is unavailable**, not merely awkward: pairs do not correspond one-to-one when two vertices merge;
* **the conclusion is insensitive to identification.**So the correct invariant is not the set of vertices but the multiset of
  *(rank, membership status)* profiles of the pairs — identifying two vertices of equal rank with the same membership changes nothing
  that `c` counts.

That is a sharper proof obligation than §13.1's, and it is the one the next attempt should take: state `c` as a count of
rank-and-comparability profiles rather than of vertex pairs, and prove the toggle changes exactly one profile.

### 13.3 The unit step is FALSE beyond rank 3, and the cause is vertex identification

**§13's "exactly −1" and §5's "at most one" are both false in general.**Randomized sampling at ranks 4 and 5 (`VON-E-127`, 2,370 rows)
finds `Δc ∈ {−2, −3, −4, −5, −6}` in **56 rows**, and `VON-E-128` checks all 87 counterexamples collected: **every one of them identifies
two vertices**(the rebuilt closure is strictly smaller). Smallest witness:

    t = {0, {0,{0,{0}}}, {{0}}}, a = 0, b = {{0}}, Δc = −3 (6 nodes → 5)

The mechanism is clear once stated: merging two vertices collapses the incomparable partners of the absorbed one, so a merge costs as many
pairs as the absorbed vertex had partners. In the rank ≤ 3 population the merged pairs happened to have at most one partner each, which is
why 27 merges there all cost exactly one — and why the freshness condition suspected in `VON-C-000317` was wrongly dropped.

**The corrected statement** is conditional on freshness, which is local and decidable: if the re-coded target and ancestors are not already
present in the closure, the toggle identifies nothing and `Δc = −1`; otherwise no bound of this form holds.

**What this means for Mechanism 5.1.**(5.1b) survives only in the freshness-restricted form. The paper's supporting measurements
(`VON-E-090`'s 2560/2560, `VON-E-109`'s 16/16) were taken on populations where the failing cases are absent or cost one; they are not
evidence for the unrestricted claim. The mechanism should be restated, not abandoned — the interval conclusion (§9) is unaffected, since it
only needs each *edge of the chosen walk* to move `c` by at most one, and a walk can be chosen through fresh toggles.

**But the conclusion survives, and is now better supported.** `VON-E-130`/`-131` enumerate every level profile with at most 7 nodes
completely — 80 fibres, 47,337 structures, the largest fibre holding 7,168 — and find **no gap in any fibre's values of `c`**. The §4
interval property therefore stands on complete populations rather than samples. What it no longer has is a proof: the IVT argument needed
(5.1b), so the intervals must be generated by something other than the unit step of a single toggle, and that is the paper's sharpest open
question.

**A methodological note worth the space.**The rank ≤ 3 sweep was *complete*, which read as rigour, and it misled a correct suspicion into
being withdrawn. `VON-C-000285`'s rule — that a small population is not one in which an identity should be believed — applies to populations
one has enumerated exhaustively exactly as much as to samples. And the converse trap, met immediately afterwards: a **gap** in a fibre is a
negative existential, so a sampled gap is worthless until the fibre is enumerated — five reported gaps dissolved on enumeration —
whereas a **counterexample** carries a witness and sampling can only miss it, never invent one.

### 13.4 Which half of the mechanism actually fails

`VON-E-134` resolves the question §13.3 left open, over 41 complete fibres (every level profile with ≤ 7 nodes, rank ≤ 5, closures filtered
to the exact profile):

| half | status | evidence |
| --- | --- | --- |
| step: `|Δc| ≤ 1` inside a fibre | **HOLDS** | 0 violations in 206,613 fibre-preserving toggles |
| step: `|Δc| ≤ 1` for arbitrary lower-rank toggles | **FAILS** | `VON-E-127`: 56 rows with `Δc ∈ {−2,…,−6}` |
| connectivity: `Δc = +1` steps join the extremes | **FAILS** | 36 of 41 fibres |

So §5's (5.1b) is **true exactly on the toggles the paper uses** — those that preserve the level profile — and the necessity of §11's
restriction is thereby explained rather than assumed. What fails is the second half: in 36 of 41 fibres no path of unit steps joins a
minimum-`c` tree to a maximum-`c` tree. The minimal fibre `(1,1,1)` contains two trees, `{0,{0}}` with `c = 0` and `{{0}}` with `c = 1`, and
no fibre-preserving toggle connects them at all.

**Consequence for §9's IVT argument.**The intervals are there — 35,743 structures across 41 fibres, no gap in any — but not because the
fibre is walkable. Contiguity of `c` inside a fibre must have a different cause, and the honest statement of the paper's central open
problem is now: *why is the fibre's image under `c` an interval, if the fibre is not connected by the moves that change it?*

## 14. The invariant is an edge count

Everything above is organised around *pairs*. It should not be. For `u` of rank below `v`, the pair `{u,v}` is comparable exactly when
`u ∈ v`, so the lower-rank nodes incomparable with `v` are its **non-members**:

    c(t) = Σ_{v ∈ closure t} ( #{u : rank u < rank v} − |kids v| ) = K(profile) − E(t),

with `E(t) = Σ_{v} |kids v|` the number of membership edges in the closure and `K(profile) = Σ_r c_r · N_{<r}` a constant of the fibre.
`VON-E-135` checks this on 35,743 structures across 41 complete fibres: **maximum violation 0**, and it is now a theorem:

> `Von.card_crossPairs_add_edges` (`Von/GraphTheory/InternedTree.lean`) —
> `#{p : H p.2 < H p.1, p.2 ∉ kids p.1} + Σ_{v} |kids v| = Σ_a #{b : H b < H a}`.

The middle sum is the edge count `E`, which is `ZFSet.edgeCount` in the code representation (`edgeCount_eq_sum_setCard`), already known to be
a total popcount (`edgeCount_eq_sum_bitIndices`). So the identity **composes two existing programmes**: the graph-theoretic edge count
(`VON-C-000083`) and the cross-level pair invariant of this paper. The proof used only lemmas that already existed
(`Finset.sum_card_filter_eq_card_filter_product` for the double count, `locallyFiniteHeight_lt` for "membership raises rank").

The reduction earns its place because it makes every previous finding a statement about edges:

* the profile enters only through `K` — that is why fixing it helps;
* `Δc = −ΔE`, so the unit step *inside* a fibre (0 violations in 206,613) is exactly `ΔE ∈ {−1,0,+1}`, and its failure *outside* a fibre
  (§13.3) is exactly "a merge rewires all memberships of the identified node at once";
* the interval property becomes **contiguity of the achievable values of `E`** in a fibre — and `VON-E-135` finds no gap in any of the 41
  fibres, so the reduction is exact: the difficulty moves, it does not disappear.

The open problem therefore has a clean final form, free of pairs, ranks and toggles:

> **For a fixed level profile, are the achievable numbers of membership edges contiguous?**

The natural candidate move is now a **member swap** — replace a member by another node of the same rank — which preserves the profile and
changes `E` by `0` or `±1`. If swaps connect a fibre's `E`-levels, contiguity follows and the paper's central claim acquires a proof for the
first time.

## 15. The mechanism restored, with a second move

§14 left contiguity of `c` resting on contiguity of `E`, and §13.4 recorded that toggles do not walk a fibre. They do not — but they do not have
to, alone. `VON-E-136` tests a **member swap**(replace a member of a node by a node of the same rank, keeping the profile) on the 36 complete
fibres whose `E`-range is nontrivial:

| move set | fibres whose `E`-extremes are joined by unit steps |
| --- | --- |
| member swaps alone | 0 / 36 |
| **member swaps + toggles** | **36 / 36** |

Each step changes `E` by exactly one, so along such a walk `E` attains **every** intermediate integer. The lemma that turns this into a statement
about intervals is already in the library: `Von.exists_reflTransGen_eq_of_le_le`, the discrete intermediate value theorem over
`Relation.ReflTransGen`, proved earlier for a different purpose and applied here unchanged.

Assembled:

1. `c = K(profile) − E` (§14);
2. the fibre is connected by unit-`E` steps (toggles ∪ swaps);
3. a unit-step walk attains every intermediate value (`Von.exists_reflTransGen_eq_of_le_le`);
4. hence the realisable values of `c` in a fibre form an interval — **Theorem of §4, explained**.

Two obligations remain: the identity of §14 as a Lean theorem, and connectivity as a construction rather than a measurement. The construction is
visible in the normal form: swaps normalise each rank layer's member sets, toggles move material between layers.

## 16. The extremes, and why chains are special

With `c = K(profile) − E` in hand, the range of `c` on a fibre is the range of `E` reversed. The natural guesses for the extremes of
`E` — `N − 1` and `N(N−1)/2`, the ordinal tree and the transitive total-comparability tree — hold in **19 of 41** complete fibres each, and
`VON-E-138` shows no formula in the closure size `N` alone can be right: at `N = 5` the profile `(1,1,2,1)` has `c ∈ [1,3]` and
`(1,1,1,1,1)` has `c ∈ [0,6]`.

The reason is that a fibre member is an extensional ranked DAG, with three constraints on `E = Σ_v |kids v|`:

* **(A) rank** — every node of positive rank has a member;
* **(B) reachability** — every node of the top-but-one rank must be a child of the root, since nothing else can hold it;
* **(C) extensionality** — two nodes at one rank cannot share their whole member set, so out-degree-1 nodes at rank `r` number at most `N_{<r}`.

`VON-E-139` resolves the question completely: the naive extremes hold **iff every level holds at most one node**, i.e. iff the fibre is a chain
of ordinals. Nineteen fibres are chains; nineteen satisfy both formulas; the two sets coincide, and **no non-chain fibre attains even the lower
endpoint**. In terms of the invariant:

> chains maximise the range of `c` — `[K − C(N,2), K − (N−1)]` — and every other profile is strictly narrower at both ends.

Both failures have the same source: a second node at a level must differ from the first (C), and if a level is shared the root must hold all
of it (B), so multiplicity costs edges at both ends simultaneously. `VON-C-000325`.

## 17. The maximum of the edge count, in closed form

§16 left the extremes as an integer program. One side of it dissolves.

For a profile `(c_0 = 1, c_1, …, c_R)` and `N_{<r} = Σ_{i<r} c_i`, the number of *admissible* member sets of size `s` at level `r` — nonempty
subsets of the lower pool meeting the rank-`(r−1)` layer — is `C(N_{<r}, s) − C(N_{<r} − c_{r−1}, s)`. Then

> `E_max = Σ_r ( sum of the `c_r` largest feasible sizes at level `r`, with multiplicity )`,

and this was exact in **41 of 41** fibres, including every case where `N(N−1)/2` failed (`VON-E-140`).

**The proof is the observation that extensionality cannot couple two levels.**Two nodes with the same member set are the same set, and a set
has one rank; so distinct nodes at *different* ranks can never conflict over their member sets. Each level's constraint therefore mentions only
that level and the pool beneath it, and maximising level by level is both feasible and optimal. Reachability cannot bind at the maximum either:
the root, holding all `N_{<R}` lower nodes, reaches everything.

The minimum does not dissolve. Its naive per-level rule failed in **7 of 41** fibres, always by exactly one, because reachability constrains
*every* level rather than only the root: the `c_r` nodes of a level must all be covered by nodes above them, so minimising the total edge count
is a covering problem with per-level lower bounds. The asymmetry is exact — extensionality is a *within-level* constraint (so maximisation
decomposes) while reachability is a *between-level* constraint (so minimisation does not).

## 18. A closed-form bound on the invariant

The identity of §14 plus one more inequality bounds `c` outright. Every node of positive rank has a member (rank is a supremum, and it is
attained), and exactly one node of a closure has rank zero, so the edge count dominates the positive-rank count:

> `Von.edge_ge_card_sub_one` : `|closure t| − 1 ≤ Σ_{v} |kids v|`.

Combining with `Von.card_crossPairs_add_edges`:

> **`Von.card_crossPairs_le`** : `c(t) ≤ Σ_a #{b : H b < H a} − (|closure t| − 1)`.

The right-hand side is the number of lower-rank pairs in the closure minus one less than its size; it depends only on the level profile. The
bound is **sharp exactly on chains of ordinals**(§16, `VON-C-000326`) and strictly slack on every other profile, with the slack equal to the
cost that multiplicity imposes through extensionality and covering.

So the invariant of this paper now satisfies a closed-form upper bound, an exact formula at its two extremes on chains, and a reduction to a
single graph statistic in general. What it still lacks is a lower bound in closed form — that is the covering problem of §17.

## 19. Both extremes, in closed form

§17 solved the maximum and left the minimum as a covering problem. The covering problem has a closed form after all, once reachability is
charged at every level rather than at the root:

> `E_min = Σ_{r≥1} max(c_r, 2c_r − c_{r−1}) + Σ_{0≤r<R} max(0, c_r − c_{r+1})`
> `E_max = Σ_{r≥1} (sum of the `c_r` largest feasible sizes at level `r`)`

with `C(N_{<r}, s) − C(N_{<r} − c_{r−1}, s)` admissible member sets of size `s` at level `r`. Verified on all 41 complete fibres with at most
seven nodes and on four out-of-sample eight-node fibres, the largest holding **2,097,152 structures**(`VON-E-141`, `-142`).

**The minimum's second term is reachability, and it is per level.**A node of rank `r` needs a parent above it, and the only nodes whose minimum
load is *forced* to be a rank-`r` node are the `c_{r+1}` nodes of rank `r+1` — a node is of rank `r+1` precisely because it contains a rank-`r`
node. Those `c_{r+1}` nodes therefore cover `c_{r+1}` of the `c_r` nodes for free, and each of the remaining `max(0, c_r − c_{r+1})` costs one
edge. The "root correction" of the earlier attempt was the `r = R−1` term of this sum, which is why that attempt missed by exactly one wherever it
failed — the size of the error located the missing term.

**The maximum has no such term** because extensionality cannot couple levels: two nodes with the same member set are the same set, hence have the
same rank. Each level optimises independently, and the root, holding every lower node, makes everything reachable.

Together with §14's identity, the paper's invariant now has a **complete description on a fibre**:

    c ∈ [K(profile) − E_max(profile), K(profile) − E_min(profile)],

an explicit interval determined by the level profile alone, with both endpoints attained and — on every complete fibre measured — every integer
between them attained as well.

## 20. The counting version, and a symmetry that is not there

The range of `c` on a fibre is settled (§19). The next question is how many trees realise each value, i.e. the polynomial

    F_p(q) = Σ_{t in fibre p} q^{E(t)},

so that the distribution of the invariant itself is `q^K F_p(1/q)`.

**Contiguity becomes positivity.**Since `[E_min, E_max]` is known in closed form, "no gaps" is exactly the statement that every coefficient of
`F_p` is positive — measured in **29 of 29** fibres with at most six nodes (`VON-E-144`). That is the form a generating-function proof would attack.

**Chains are binomial — and the count is now a theorem.**For a chain profile with `n` levels above rank 0, `F = (1 + q)^{C(n,2)}`:
along a chain a node of rank `r` may independently contain or omit each lower node that is not at the level just below it, and there are
`C(n,2)` such choices. The **cardinality** half is proved (`VON-C-000370`, `Von/GraphTheory/ChainFibre.lean`): the family is generated by
the recursion

    chainLevel 0 = {0},  chainLevel (n+1) = ⋃_{v ∈ chainLevel n} { code (insert v S) : S ⊆ closure v ∖ {v} },

whose steps are pairwise disjoint because a top's children hold exactly one node of level `n`; hence `Von.card_chainLevel : |chainLevel n| = 2 ^ n.choose 2`.
And `Von.mem_chainLevel_iff_chainProfile` proves that this family is **exactly** the chain-profile fibre, so the fibre sizes `2^{C(n,2)}`
quoted above are theorems rather than measurements.

**The distribution is now a theorem too** (`VON-C-000371`, `Von/GraphTheory/ChainFibreEdge.lean`). Writing `e(t)` for the edge count,

    Von.sum_pow_edgeSum     : Σ_{t ∈ chainLevel n} X ^ e(t) = X ^ n * (X + 1) ^ n.choose 2
    Von.card_filter_edgeSum : |{t ∈ chainLevel n : e(t) = n + k}| = (n.choose 2).choose k

so `F = (1+q)^{C(n,2)}` exactly, and contiguity of the edge count on this fibre follows from the positivity of binomial coefficients —
no connectivity argument needed. The mechanism is one line per level: a new top adds `1 + |S|` edges and moves nothing below, so the
generating function is multiplied by `X · Σ_S X^{|S|} = X (X + 1)^n` (the three-state identity at `k = X`), and the coefficient of
`X^{n+k}` is the count. `Von.existsUnique_edgeSum_extremes` adds that **both ends of the binomial are attained by exactly one member**:
one tree with `e = n` and one with `e = n + C(n,2)`. **Both ends are now named, in one biconditional** (`VON-C-000373`, `Von/GraphTheory/NumeralFibre.lean`). Building the von Neumann
numeral in the code layer — `numCode 0 = 0`, `numCode (n+1) = code (insert (numCode n) (kids (numCode n)))`, since a numeral is the set of
all smaller ones — gives `Von.edgeSum_numCode : edgeSum (numCode n) = (n+1).choose 2 = n + C(n,2)`, and with uniqueness:

    Von.edgeSum_extremes_are_numerals : on chainLevel n,
        edgeSum t = n ↔ t = sp n,        edgeSum t = n + C(n,2) ↔ t = numCode n.

So on a chain-profile fibre the edge count equals its minimum exactly at the Zermelo numeral and its maximum exactly at the von Neumann
numeral: §16's two extremes are the two ends of **one** fibre's distribution, not merely the two ends of the whole population.

The two representations are no longer separated by an unproved link. `Von/GraphTheory/CodeSetBridge.lean` (`VON-C-000374`) proves
`Von.kids_enc : kids (enc x hx) = codes hx` — the children of a code are the codes of a set's members — and with it

    Von.numCode_eq_enc_vNum : numCode n = enc (vNum n),      Von.enc_chain_eq_sp : enc (chain r) = sp r,
    Von.edgeSum_extremes_are_numerals_enc : on chainLevel n,
        edgeSum t = n ↔ t = enc (chain n),      edgeSum t = n + C(n,2) ↔ t = enc (vNum n),

so the biconditional is a statement about the classical numerals themselves, and the measured codes `0, 1, 3, 11, 2059` are a corollary
rather than a check. (What is still open is the *quantitative* transport for an arbitrary set — `edgeSum (enc x) = edgeCount x` — which
needs `closure (enc x)` related to `tc x`.)

**No complement involution.**The small polynomials look palindromic, and §13's discussion proposed an involution as the mechanism, but
`VON-E-146` refutes it: **9 of 13** fibres are palindromic and four are clearly not —

    (1,1,2,1,1) [3, 16, 35, 40, 25, 8, 1]
    (1,1,1,2,1,1) [6, 56, 240, 626, 1108, 1400, 1288, 860, 406, 128, 24, 2]

So the fibre's edge-count distribution is **skewed towards `E_min`** — most trees sit near the minimum, the top of the range is sparsely populated.
The mechanism behind contiguity must therefore explain an asymmetry, not preserve a symmetry, and the natural candidate is the same
extensionality-plus-covering cost that separates `E_min` from its naive value in §19.

## 21. Sharpness: when the bound is attained

§18 proved `c ≤ Σ_a #{b : H b < H a} − (|closure t| − 1)`. The bound is attained, and the hypothesis is a property of the **tree**:

> `Von.edge_eq_card_sub_one_of_sparse` — if every node of the closure has at most one member, then `Σ_v |kids v| = |closure t| − 1`;
> `Von.card_crossPairs_eq_of_sparse` — under the same hypothesis `c` sits exactly at its upper bound.

The proof is two inequalities meeting: each positive-rank node contributes exactly one edge and the empty tree contributes none, so the edge sum
is bounded above by the number of positive-rank nodes; `Von.card_pos_rank` computes that number as `|closure| − 1`, and
`Von.edge_ge_card_sub_one` gives the reverse inequality.

**Why the hypothesis is on the tree and not on the profile.**A chain *profile* attains `E_min = N − 1` but its members spread over
`[N−1, C(N,2)]` — the profile `(1,1,1,1)` has 8 trees with edge counts 3 to 6. So "chain" (a property of the fibre) and "sparse" (a property of
the tree) are genuinely different conditions, and only the second one makes the bound tight for every member. The distinction was invisible
while the statement lived in prose; writing it in Lean forced it.

## 22. Sharpness is a characterisation, not a sufficient condition

§21's sparsity hypothesis is also **necessary**:

> `Von.edge_eq_card_sub_one_iff` : `Σ_v |kids v| = |closure t| − 1 ↔ ∀ v ∈ closure t, |kids v| ≤ 1`.

If some node of the closure has two members, every positive-rank node still contributes at least one edge and that node contributes one more, so
the total is at least `|closure|` — one above the bound. Hence the bound is attained exactly on the trees with at most one member per node, and by
§14 the cross-level pair count attains its bound on exactly those trees.

So "sharp" is not a hypothesis one checks approximately: it is an exact characterisation of a structural property of the tree, and the level profile
— the object this paper's earlier sections are organised around — plays no part in it.
