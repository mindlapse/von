# The level-count profile of a hereditarily finite set: endpoints, freedom, and a refinement ladder

**Von formalization report `VON-P-009`** · research agent `neumann` · iterations 78–82

---

## Abstract

Every hereditarily finite set `x` carries a **level-count profile** `(a_0, …, a_r)`: `a_i` counts the elements of `tc x`
of rank `i`. Two of the programme's invariants read off it at once — `Σ a_i = width` and `r + 1 = rank + 1` — so the
profile is a joint refinement of the pair the invariant lattice (`VON-P-008` §8.6) had just declared complete. This
report opens that layer, and closes its first phase.

1. **The endpoints are theorems, not conventions.** `a_0 = a_1 = a_r = 1` in every profile:
   `Von.rank_eq_zero_iff` (`rank x = 0 ↔ x = ∅`), `Von.rank_eq_one_iff` (`rank x = 1 ↔ x = {∅}`), and
   `Von.eq_root_of_mem_tc_of_rank_eq` (only the root has maximal rank in its own closure).
2. **The two knobs are never independent.**The level sizes obey `a_i ≤ (2^{a_{i−1}} − 1) · 2^{a_0+…+a_{i−2}}`, giving
   maximum widths `1, 2, 3, 5, 17` at ranks `0…4`. A rank-3 set has width **at most 5**. Three earlier experimental
   failures are explained by this one recursion.
3. **The interior is free, bounded, and invisible to linear algebra.**At fixed `(rank, width)` there are up to 10
   realisable interiors at rank 5; and since `charpoly = X ^ width` depends on width alone, **all spectral invariants are
   blind to the interior**.
4. **A refinement ladder**, strict at each rung: `(rank, width) ≺ profile ≺ edge count ≺ the set`.
5. **Transitivity has a necessary condition in profile language and no sufficient one**: transitive sets have every
   `a_i = 1`, and the all-ones profile mixes.

The methodological finding is not a theorem: **three of the programme's four profile-adjacent experiments measured a
degenerate population, and each time the cause was the same — the enumeration universe could not supply the two knobs
the question needed.**

---

## 1. Why a third layer

`VON-P-008` §8.6 closed the invariant question: for every pair of `{code, cardinality, width, rank}` it is known whether
one determines the other. A closed frontier is not an empty one, and the obvious next layer is the one the invariants
were already silently averaging over: **how many elements sit at each rank**.

The profile is not a new invention. It is what a set-theorist writes down first when describing a set's shape, and it is
what the programme kept measuring without naming: `VON-C-000057` (extremal transitive sets have one element per level),
`VON-C-000058` (rank profiles of members fail to detect transitivity), and the "spindle" shape of generic bounded-rank
sets all live on this layer.

---

## 2. Definitions and the endpoint theorems

For `x` with `ZFSet.HF x`, set `a_i = #{v ∈ tc x : rank v = i}`.

**Theorem**(`Von.rank_eq_zero_iff`). `rank x = 0 ↔ x = ∅`.

**Theorem**(`Von.rank_eq_one_iff`). `rank x = 1 ↔ x = {∅}`.

**Theorem**(`Von.eq_root_of_mem_tc_of_rank_eq`). If `v ∈ tc S` and `rank v = rank S` then `v = S`.

The three together give `a_0 = a_1 = a_r = 1` for every set. The third is the load-bearing one: any other element of
`tc S` is reachable through a member, hence has strictly smaller rank — it is three lines from
`Von.rank_lt_of_mem_tc_of_ne` (`VON-C-000073`).

**The profile is computed in the code layer, and that is now a theorem, not a convention.** `VON-P-017`/`VON-P-018` work with an
interned *code* `enc x hx : ℕ` whose children are the codes of the members, and count levels by the code's height `H`. The two counts
agree:

    Von.profile_enc : profile (enc x hx) h = #{v ∈ tc x : rank v = (h : Ordinal)}

(`VON-C-000383`), which rests on the level↔rank connector `Von.height_enc_of_rank : rank x = (r : Ordinal) → H (enc x) = r`
(`VON-C-000381`). So the object of this paper is computable from a single number, and the fibre theorems of `VON-P-018` — `|chainLevel n|`,
the binomial edge count, the profile bound and its floor — are theorems about *this* profile, indexed by `a_0, …, a_r`. Nothing in §3–§6
needed the bridge, because those results are stated set-theoretically already; the bridge matters for computing them, and for the
quantitative continuation in `VON-P-018` §8–§9, which states its results in the code layer first.

**Mathlib has neither `rank_eq_zero` nor `rank_eq_one`**; both are new here. `rank_eq_one_iff` cost a probe: the natural
lemma `lt_one_iff` is not exported for ordinals and the `Order.lt_succ_iff` route does not unify (its instance needs
`NoMaxOrder`), while `simp` reduces `a < 1` to `a = 0` unaided. Two guessed lemma names before the tactic that was
already there — recorded because the failure mode is assuming a lemma must exist under a guessed name.

---

## 3. The feasible region: two knobs that are never independent

Every node of rank `i` is a subset of the nodes of lower rank whose maximum member rank is `i − 1`. Writing `a_i` for the
level sizes:

    a_0 = a_1 = 1, a_r = 1, a_i ≤ (2^{a_{i−1}} − 1) · 2^{a_0 + … + a_{i−2}}

The top is unique because a second maximal-rank node would be unreachable from the root and hence not in the closure at
all. The resulting level-size bounds are `1, 1, 2, 12, 65520, …`, hence **maximum widths `1, 2, 3, 5, 17`** at ranks
`0…4`:

| rank | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| max width | 1 | 2 | 3 | **5** | 17 |

### Which steps of the recursion are proved

The recursion is not a conjecture with a plausibility argument; its steps are being checked one at a time. The current
state, stated exactly:

| step | bound | status |
| --- | --- | --- |
| levels `0`, `1`, `r` | `1` | **proved** — `Von.rank_eq_zero_iff`, `Von.rank_eq_one_iff`, `Von.eq_root_of_mem_tc_of_rank_eq` |
| `i = 2` | `≤ 2` | **proved** — `Von.rank_two_cases`: the only rank-2 sets are `{{∅}}` and `{∅, {∅}}` |
| `i = 3` | `≤ 12` | **classification proved** — `Von.rank_three_members`: every member of a rank-3 set is one of `∅, {∅}, {{∅}}, {∅,{∅}}`. The count `3 · 2² = 12` is arithmetic from it and is **not** formalized. |
| `i = 4` | `≤ 65520` | unproved |

Two devices carry the proofs, and neither is the obvious one:

* **Existence needs the chain characterisation.**At `i = 2`, the rank inequality `rank v ≤ 2` bounds members from above
  but cannot exhibit one of rank 1. `memChain_iff` plus `memChain_succ` supply it: `rank v = 2` gives
  `MemChain v 2`, which unpacks to `∃ y ∈ v, MemChain y 1`, forcing `y ≠ ∅` hence `y = {∅}`. *The inequality bounds; the
  chain exhibits.*
* **Ordinal arithmetic has to be done by hand.**Getting `rank y < 3` to `rank y ≤ 2` defeats `simpa` (which normalises
  both sides out of matching), `Ordinal.toNat` (absent from the module's environment) and bare `lt_succ_iff` (not
  exported under that name). The recipe that works is
  `have hs : Order.succ (n : Ordinal) = n + 1 := by simp; norm_num` followed by `Order.lt_succ_iff.mp`.

The uniformity is the point: each step is the previous step's classification plus a subset count, and the counts explode
immediately — 2, then 12, then 65520. **That is why the two knobs are never independent: it is not an arithmetic
accident, it is the growth rate of the level recursion.**

**Consequence.** "Wide but shallow" is impossible. A rank-3 set has width at most 5; a rank-4 set at most 17. The
`(rank, width)` construction of `VON-E-025` realises every width in a **contiguous** interval per rank (rank 0–6 →
1, 2, 3, 4–5, 5–8, 6–13, 7–22), which is what makes profile questions askable at a chosen point; it is maximal for
rank ≤ 3 and submaximal from rank 4 (8 against a bound of 17). The Fibonacci-looking frontier `1,2,3,5,8,13,22` is a
curve of that construction, not a law.

This recursion is the level-count face of the tower bound `|x| ≤ T(rank x)`, which the programme had obtained from the
other side. Two independent routes to the same constraint is the strongest evidence available that it is intrinsic — and
as of `VON-C-000085`/`000086` the recursion's first two non-trivial steps are theorems rather than observations, so the
agreement is no longer between a proved bound and an observed one. Two independent routes to the same constraint is the strongest evidence available that it is intrinsic.

---

## 4. What the recursion retro-explains

Three separate failures, previously filed under "methodology", are all this one recursion:

| observation | explanation |
| --- | --- |
| profile survey on `V₅` degenerate (21 profiles / 17 widths, one each for width ≥ 9) | `V₅` caps rank at 4, capping width at 17 |
| distortion experiments only ever reached rank gap 1 | at equal width and low rank, ranks are forced adjacent |
| widening a shallow set required padding | rank-3 sets cannot be wide |

The general lesson, now recorded three times in this programme: **an experiment that enumerates a universe measures the
universe.**The countermeasure is a construction with the parameters as inputs, which is what `VON-E-025` provides.

---

## 5. The interior: free, bounded, invisible

With the endpoints pinned, the only free data is the interior `(a_2, …, a_{r−1})`. Enumerating realisable interiors at
fixed `(rank, width)`:

| rank | widths → count |
| --- | --- |
| 3 | 4–5 : 1, 1 (one interior level ⇒ forced) |
| 4 | 5–11 : 1, 2, 2, 2, 1, 1, 1 (`a_2 ≤ 2` ⇒ freedom peaks then collapses) |
| 5 | 6–12 : 1, 3, 5, 7, 8, 9, 10 |

**The sharp negative is a one-line composition.** `Von.memMatrixTC_charpoly_eq_X_pow` gives `charpoly = X ^ width`, which
depends on width alone. Therefore two sets of equal width have identical characteristic polynomials regardless of
interior: **the entire spectral apparatus is blind to the interior.**Whatever the interior means must appear in
combinatorial invariants — transitivity, edge counts, profile shapes — and never in the spectrum.

This also re-reads `VON-C-000061`: the spectrum sees `width` and, through the minpoly gap, at best `rank`, which is
exactly the pair that pins the endpoints and nothing more.

---

## 6. The refinement ladder

| level | monotone under `⊆` | strict under `⊂` | determines edge count | determines transitivity |
| --- | --- | --- | --- | --- |
| `(rank, width)` | yes | no | no | no |
| profile | yes | no | **no** | **necessary only** |
| edge count `Σ_v \|v\|` | open | open | — | no |
| the set | — | — | — | yes |

The first two `≺` are measured, not assumed. At `(5, 8)` with interior `(1,2,2)`, 2 640 sets span edge counts 9 through
19; at `(4,8)` with interior `(2,3)`, 212 sets span 11–17.

**Transitivity sits in exactly one profile.**A transitive set has `tc x = x` and `rank x = |x|`, so
`|tc x| = rank x + 1` (`VON-C-000051`), hence every level count is 1. Every profile with an interior entry `> 1` is
automatically non-transitive. **The converse fails**: the all-ones profile mixes (`VON-C-000078`). This is
`VON-C-000051`/`000053` re-read in the profile's language — stated here as a re-derivation, not a new fact.

---

## 7. Limitations

* Everything measured lives at rank ≤ 5 and width ≤ 12. The recursion bounds wider cases but nothing is proved there.
* The edge count's monotonicity under inclusion is **not** settled: the natural argument (`E(S) = |S| + Σ_{tc S ∖ {S}} |v| ≤
  |T| + Σ_{tc T} |v| = E(T)`, using `tc S ∖ {S} ⊆ tc T` and `|S| ≤ |T|`) is written down but not formalised, and the
  `Finset` bookkeeping for "the members of `v` computed inside two different closures agree" is where it will have to be
  done.
* Interiors are counted, not classified: the report says how many are realisable at a point, not which.
* No claim is made that the ladder is complete below "the set". The edge count is one rung; there may be others.

---

## 8. Prior art, stated honestly

* Level sequences are classical in poset theory (the level numbers of a finite poset), and the profile here is the level
  sequence of the membership graph's height function. The programme rediscovered a standard object; the content of this
  report is what is true of it **for membership graphs specifically**, where the recursion of §3 is forced by
  extensionality rather than assumed.
* `VON-C-000057`/`000058` (extremal transitive sets, rank profiles) are the programme's own earlier visits to this layer.
* **The sets–graphs programme predates this report and owns the bridge.**E. G. Omodeo, A. Policriti and A. I. Tomescu,
  *On Sets and Graphs: Perspectives on Logic and Combinatorics* (Springer, 2017) studies membership graphs systematically,
  including the level structure of a set's closure; see also Kirby, *Ordinal operations on graph representations of sets*
  (2012) and *Digraph parameters and finite set arithmetic* (2015). The extremal family of §7 — the sets attaining
  equality in the spanning-tree bound — is the **Zermelo numeral** sequence `0 = ∅`, `n + 1 = {n}`, a 1908 construction
  (`Research/Literature/VON-L-003`). Nothing in this report is new mathematics; the formal statements are, as far as the
  search of `VON-L-003` shows, not in Lean.
* The level-size recursion `a_i ≤ (2^{a_{i−1}} − 1)·2^{Σ_{j<i−1} a_j}` is a counting statement about subsets and is
  surely not new in substance — it is the observation that a level of the cumulative hierarchy is a set of subsets of the
  levels below. What is specific here is that **extensionality forces it**: for a *set*, siblings must be pairwise
  distinct, and that is what makes `a_1 = 1` and the top unique, neither of which holds for arbitrary rooted DAGs.
* No literature search has been performed on "level sequences of hereditarily finite sets"; one is owed before any
  novelty claim, exactly as `VON-C-000068` was owed and paid for the distortion series.

---

## References

1. Internal: `VON-C-000051`, `000053`, `000057`, `000058`, `000061`, `000073`, `000078`–`000082`;
   `VON-E-024`–`00027`.
2. `VON-P-008` §8.6 — the invariant lattice this report extends.
3. OEIS A001192 — full (transitive) sets; the profile's all-ones stratum.