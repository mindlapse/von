# VON-P-018 — Counting one fibre of the interned-tree layer: a binomial edge count, the two numerals as its ends, and one invariant in two representations

*Formalization report. Every statement below is a proved theorem of `Von` unless the row says otherwise; the declaration name is
given in each case. No novelty is claimed for any identity — see §7 — and the one genuinely specific thing here is the fibre-level
extremal classification, which the standard counting literature does not state in this form.*

## 1. What this is about

`Von/GraphTheory/InternedTree` represents a hereditarily finite set as a single number `t : ℕ` — the *code* — whose `kids` are the
codes of its members, so that a set is a finite rooted tree read as a `ℕ`, not as a nested inductive value. Two invariants already
live there: `closure t`, the set of codes reachable from `t`, and

    edgeSum t = Σ_{v ∈ closure t} |kids v|   (`Von.edgeSum`)

the number of membership edges of the tree. Both are functions `ℕ → ℕ`, no subtypes, no dependent elimination.

This report fixes one **fibre** of that layer — the trees whose level profile is `1, 1, …, 1` and then zero — and answers the
counting question on it completely: how many members, how many of each edge count, which member is the smallest and which the
largest. Then it identifies the fibre with a family of *sets* (§6) and compares the cost of proving the edge-count bounds in the two
representations (§7).

The fibre is the right object because it contains both classical numeral systems at once, one at each end of the edge-count range.
That is the content of §4, and it is why the distribution is worth computing rather than merely stating.

## 2. The fibre, and its own characterisation

    Von.chainLevel 0 = {code ∅}                        (`chainLevel_zero`)
    Von.chainLevel (n+1) = {code (insert v S) | v ∈ chainLevel n, S ⊆ closure v ∖ {v}}   (`chainLevel_succ`)

so a member is a chain of tops `t_n ⊃ … ⊃ t_0`, each new top attaching a fresh node above the previous one with an arbitrary subset of
the previous closure as its children. Equivalently, `|profile t k| = 1` for `k ≤ n` and `0` above, where `profile t k` is the level
count (`Von.profile`).

The definition above is not the characterisation; that had to be proved:

    Von.mem_chainLevel_iff_chainProfile : t ∈ chainLevel n ↔ ∀ k, profile t k = if k ≤ n then 1 else 0

with one direction by `profile_of_mem_chainLevel` and the other (`mem_chainLevel_of_chainProfile`) by induction on `n`, using
`height_inj_of_chainProfile` (a profile of all ones forces distinct heights) and `exists_kid_height`. So the family generated
recursively *is* the family cut out by the profile — the measured equality of `VON-E-201` is now a theorem, and the experiment is
retired to a regression check.

    Von.card_chainLevel : |chainLevel n| = 2 ^ (n.choose 2)

Each new top's children may be any subset of the previous closure, giving `2 ^ n` choices at step `n+1`; the recursion's images are
disjoint because a member's `n`-level node is unique.

## 3. The edge count on the fibre is binomial

Inserting a new top `v` above `S` adds one edge (`v`'s own) to the count of each node of `S`:

    Von.edgeSum_code_insert : S ⊆ closure v ∖ {v} → edgeSum (code (insert v S)) = edgeSum v + 1 + |S|

That single lemma makes the fibre's generating function factor:

    Von.sum_pow_edgeSum :
      Σ_{t ∈ chainLevel n} X ^ edgeSum t = X ^ n · (X + 1) ^ (n.choose 2)

— the `X ^ n` from one edge per level, the `(X+1)^{C(n,2)}` from the `C(n,2)` *optional* edges, each independently present. Reading
off the coefficient:

    Von.card_filter_edgeSum : |{t ∈ chainLevel n : edgeSum t = n + k}| = (n.choose 2).choose k

so the edge count on the fibre is `n + Binomial(C(n,2), 1/2)`. (The polynomial identity is `Von.sum_pow_card_powerset`, which was
generalised from `ℕ` to an arbitrary commutative semiring for exactly this use; the cardinality statement is its `X = 1` case and
does not need the generalisation.)

This fibre's distribution is the sharp end of a general statement. Because a child sits strictly below its parent's level, the
level profile bounds the edge count for *every* tree:

    Von.edgeSum_le_profile_bound : E(t) ≤ Σ_h p_h · (Σ_{j<h} p_j)

On a chain profile the right-hand side is `Σ_h 1·h = C(n+1,2) = n + C(n,2)`, exactly the maximum of this section — so §3's
distribution is the extremal fibre of a bound that holds in general, and the Zermelo end (`E = n`, at a star) is its other extreme.
Moreover the bound is a **characterisation**, not an estimate:

    Von.edgeSum_eq_profile_bound_iff :
      E(t) = Σ_h p_h · (Σ_{j<h} p_j)  ↔  ∃ n, t = numCode n

(`VON-C-000377`, `-000378`; `§F154`, `§F155`). Equality of the two sums is termwise, so it forces `kids v = {b ∈ closure t : H b < H v}`
for every node, hence one node per level, hence the numeral. So §4's fibre statement is the sharp case of a statement about **every**
hereditarily finite set: the numerals are the only sets whose edges fill their level structure completely.

**Support.** `n ≤ edgeSum ≤ n + C(n,2)`, so the support has `C(n,2) + 1` values; measured on the population of all trees of height
`≤ 4` the supports are `1, 1, 2, 4, 7, 11` for `n = 0..5` (`VON-E-201`), matching. Contiguity is a consequence of the coefficients
being positive, not of any connectedness argument — a point worth keeping, because the analogous claim for general profiles would
need one.

## 4. The ends of the range are the two numeral systems, uniquely

    Von.edgeSum_sp : edgeSum (sp n) = n                    — the minimum
    Von.eq_sp_of_edgeSum_eq : t ∈ chainLevel n → edgeSum t = n → t = sp n

    Von.edgeSum_numCode : edgeSum (numCode n) = (n+1).choose 2 = n + n.choose 2   — the maximum
    Von.edgeSum_extremes_are_numerals :
      t ∈ chainLevel n → (edgeSum t = n ↔ t = sp n) ∧ (edgeSum t = n + n.choose 2 ↔ t = numCode n)

Here `sp n` is the Zermelo numeral (the `n`-fold singleton tower, edge count `n`) and `numCode n` the von Neumann numeral, whose
edge count is the triangular number `(n+1).choose 2`. Both were already classical objects in the library (`Von.sp`, and `vNum` with
`numCode_eq_enc_vNum` identifying the code of the set numeral with the structural numeral); what is new here is that on a *fixed
fibre* each is the **unique** extremiser, so the fibre's two ends are named by the two systems and by nothing else.

That uniqueness is the one statement in this report whose form I have not seen in the counting literature. The literature counts
extensional acyclic digraphs by arcs (Tomescu, *Sets as Graphs*, Udine 2011, §2.1.2) and knows the two numeral families as the
extremal examples; the fibre-level *unique* extremal characterisation — fix the level profile, then the extremes are exactly the two
numerals — is what the formalisation adds, and it is a statement about a fibre rather than about a population.

## 5. Why the ends are what they are

The mechanism is worth stating because it explains both ends in one sentence: **the edge count on a chain profile counts which
levels are joined to which.**

* `sp n` joins every level to the one above it and to nothing else: `kids_sp_succ` gives exactly one child per top, so `E = n`.
* `numCode n` joins every level to *all* levels below it (`kids_numCode : kids (numCode n) = {numCode 0, …, numCode (n−1)}`), so
  `E = 0 + 1 + … + n = (n+1).choose 2` — the maximum allowed by `C(n,2)` optional edges plus the `n` mandatory ones.

Both are forced: a chain profile has exactly `n` nodes needing a parent edge, and exactly `C(n,2)` further pairs that may or may not
be edges, so any member's count is `n + (number of optional edges present)`, and the two ends are "none" and "all".

## 6. The fibre is a family of sets, not only of codes

`VON-C-000374`/`-000375` closed the composition the bridge inventory had listed as missing:

    Von.kids_enc            : kids (enc x hx) = codes hx
    Von.subtree_enc_iff     : Subtree (enc y hy) (enc x hx) ↔ ZFSet.Reach x y
    Von.closure_enc_eq_image : closure (enc x hx) = (tc x hx).attach.image (enc ·)
    Von.edgeSum_enc         : edgeSum (enc x hx) = ZFSet.edgeCount x hx

So every theorem in §2–§4 is a statement about the *sets* whose Ackermann codes lie in the fibre, with `edgeSum` read as
`ZFSet.edgeCount` and `|closure|` as the width. Two further transports make the set-side reading complete: the profile of a code is the
**rank profile** of its set, `Von.profile_enc : profile (enc x hx) h = #{v ∈ tc x : rank v = (h : Ordinal)}`, and the defect identity of
§3 reappears with the factor of two cleared, `Von.two_mul_edgeCount_add_crossNonEdges : 2·E + |crossNonEdges| = 2·profileBound (enc x)`
(`VON-C-000383`). The latter needs the level↔rank connector `Von.height_enc_of_rank : rank x = (r : Ordinal) → H (enc x) = r`
(`VON-C-000381`) and the transported defect `2·codeNonEdges (enc x) = |ZFSet.crossNonEdges x|` (`VON-C-000382`). In particular `card_chainLevel` counts hereditarily finite sets by width and
level-profile shape, and §4 says that among the sets of that shape the two numeral systems are the unique minimum and maximum of
`E`. The transport is what makes the two literatures — the code layer's and `VON-P-010`'s — comparable at all.

## 7. The same bound proved twice, and what it cost

The squeeze of `VON-P-010`, `width − 1 ≤ E ≤ C(width,2)`, was proved a second time in the code layer:

    Von.card_sub_one_le_edgeSum : |closure t| − 1 ≤ edgeSum t
    Von.two_mul_edgeSum_le       : 2 · edgeSum t ≤ |closure t| · (|closure t| − 1)

The comparison is the point, and it is reported as measured rather than as claimed:

| | set side (`Von.two_mul_edgeCount_le`) | code side (`Von.two_mul_edgeSum_le`) |
| --- | --- | --- |
| proof length | 96 lines | 86 lines |
| attempts | four; the first three died on `Subtype`/`attach`/`Prod.swap` plumbing | three compile rounds, all mechanical |
| new infrastructure | `ZFSet.setCard` (totalised cardinality) | none |
| mathematical input | rank antisymmetry | `kid_lt` |

Ten lines is noise, so the honest conclusion is **not** that the code side is shorter. It is that the set-side failures were
representational rather than mathematical, and that a dependent representation turned a true theorem into a hard one — the
conclusion `VON-P-010` §9 reached from its own failed attempts, now confirmed from the other direction. The bridge pays for
*formalisation cost*, and only when several theorems travel, since the transport itself cost two modules.

**Prior work.** The binomial distribution and the two numeral families are elementary and classical; the q-identity of §3 is the
product form of a well-known count of subsets by size, and §3's support statement is a corollary. Nothing here is claimed as new
mathematics. What the report adds is: (i) a machine-checked fibre-level *unique* extremal characterisation; (ii) the identification
of the fibre with the profile condition, which retires an experiment; (iii) the transport that makes §4 a statement about sets;
(iv) the cost measurement of §7.

## 8. The slack has a name, and it has a floor

Section 3 bounded `E` by the profile and §4 showed that only the numerals attain the bound. Both statements have a quantitative refinement,
and it is where this report stops being a catalogue of identities.

**The slack is a defect.** Write `codeNonEdges t` for the number of ordered pairs `(a, b)` of closure members with `H b < H a` and `b ∉ kids a`
— the level-below-level pairs that are *not* edges:

    Von.codeNonEdges_add_edgeSum : codeNonEdges t + E(t) = profileBound t
    Von.codeNonEdges_eq_zero_iff : codeNonEdges t = 0 ↔ ∃ n, t = numCode n

(`VON-C-000379`.) So the bound of §3 and the characterisation of §4 are the two halves of one identity: the gap between `E` and the bound is
the number of omissions, and "the bound is attained" is "there are no omissions".

**The defect has a floor.** Two distinct nodes at one level must differ in their children — equal kid sets would give equal codes — and
children lie strictly below their parent, so one of the two omits something it could have contained. One omission per repeated level, and
distinct levels separate their omissions:

    Von.edgeSum_add_repeatedLevels_le_profileBound :
      E(t) + #{h : 2 ≤ profile t h} ≤ profileBound t

(`VON-C-000384`.) This is the first sharpening of §3: where the profile has a repeated level the bound is not merely unattained but over by
at least one.

**How good the floor is.** Measured on all 65,536 codes of height `≤ 4` (`VON-E-204`), the floor is *tight* on 9 of the 21 fibres — including
non-chain ones such as `(1,1,2,1)` and `(1,1,2,2,1)` — and the excess over it takes eleven distinct values, so it is a floor and not a
formula. In one family the gap reaches 21 while the floor stays at 1: the floor counts repeated *levels*, and what drives the gap there is
the repeated level's *size*.

## 9. One family in full: `(1, 1, 2, k, 1)`

The family is rigid. Levels 0 and 1 are forced (the empty set; the chain node above it); level 2 is forced to the pair `{level 1}` and
`{level 0, level 1}`, since the two nodes must be distinct and both contain the level-1 node; and the root is forced by maximality to contain
everything below. **The only freedom is which `k` subsets of the four lower nodes sit at level 3**, each meeting level 2 — twelve admissible
subsets, of sizes

    4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1

(one of size 4; four of size 3; five of size 2; two of size 1). So there are `C(12,k)` configurations, and `VON-E-205` enumerates all of them:

    k:          1   2   3   4   5   6   7   8   9  10  11  12
    max E:     13  17  21  25  29  32  35  38  41  44  46  48
    bound:     14  19  24  29  34  39  44  49  54  59  64  69
    gap:        1   2   3   4   5   7   9  11  13  15  18  21

All twelve maxima agree with those obtained by brute force over every code below `2^16` (`VON-E-203`), which validates the population
measurement by an independent method. The optimum takes the `k` largest admissible subsets, so with `Σ_k` their size sum and `4 = 0+1+1+2` the
forced contribution of levels 0–2,

    E_max(k) = 4 + Σ_k + (4 + k),        gap(k) = 1 + 4k − Σ_k,

and the experiment computes this prediction from the size multiset and checks it: **it holds on all twelve points** (`VON-C-000386`). The
increments of the gap are `1,1,1,1,2,2,2,2,2,3,3` — the marginal cost of a node at the repeated level rises as the cheap subsets are used up.

**A correction, kept on the record.** An earlier note on this family (`VON-C-000385`) claimed that the "`k` largest subsets" model already
fails at `k = 5`, and drew a conclusion from that failure. It was an arithmetic slip: the prefix sums of the sizes are `4,7,10,13,16,18,…`
and `17` had been written for the fifth. The model is right. The lesson is recorded because it is reusable: a model that fails at exactly one
interior point of a monotone sequence is more likely arithmetic than phenomenon, and the guard is to have the experiment compute the
prediction and compare, rather than to read two sequences side by side.

## 10. The ladder above the edge count, and the plateau it maximises

`E` is the second rung of a one-parameter family. For a code `t`, let `codeChainCount r v` be the number of chains of `r + 1` nodes whose highest
vertex is `v` (`codeChainCount 0 v = 1`, `codeChainCount (r+1) v = Σ_{u ∈ kids v} codeChainCount r u`) and `codeChainTotal r t` its sum over the
closure. Then

    Von.codeChainTotal_zero : codeChainTotal 0 t = |closure t|        (the width)
    Von.codeChainTotal_one  : codeChainTotal 1 t = edgeSum t         (§1's invariant, as a special case)

(`VON-C-000390`), so §3's edge count is the second rung, and no new object was introduced to state it. On the numerals the ladder is binomial:

    Von.codeChainTotal_numCode : codeChainTotal r (numCode n) = (n + 1).choose (r + 1)

proved through the hockey stick `Von.sum_range_choose : Σ_{i<n} i.choose r = n.choose (r+1)`, which is not in Mathlib's form (Mathlib has the full
row sum). At `r = 2` this is `1, 3, 6, 10, …` — the edge counts of `§4`'s maxima, as expected.

**The plateau.** §4's uniqueness is a property of `r = 1` only. Measured on every chain-profile code of height `≤ 6` (`VON-E-207`, 32,768 trees at
the top), the number of rung-`r` maximisers is `2^(r−1 choose 2)`, so at `r = 3` the numeral `2059 = {0,1,3,11}` and `2058 = {1,3,11}` tie. Two
attempts to characterise the maximisers by a per-level predicate failed; what works is a *gap* condition, and it is now a theorem. Writing a level
family as `kids : ℕ → Finset ℕ` with `j ∈ kids h → j < h`, and `total` for the same ladder read on levels:

    Von.LevelFamily.total_eq_full_iff :
      (1 ≤ r) → total F r n = total full r n ↔ ∀ h ≤ n, ∀ j < h, j ∉ F.kids h → n + 2 ≤ h − j + r

(`VON-C-000399`.) The rung-`r` total is unchanged exactly when every omitted edge spans a gap of at least `n − r + 2`. Both halves of that gap
statement are proved: `Von.gap_add_card_le` — consecutive members of a `K`-element set of levels bounded by `n` differ by at most `n − K + 2` — and
its converse `Von.exists_consecutive_of_gap`, which builds a set attaining any fitting gap. The mechanism is a counting one: a chain of `r+1` nodes
has `r` gaps, each at least `1`, summing to at most `n`, so one gap of `n − r + 2` cannot fit. The support for reading `total` as a count of objects is
`Von.LevelFamily.mem_chains_iff`: a level set is a chain of `r+1` nodes topped at `h` iff it has `r+1` elements, contains `h`, stays below it, and each
*consecutive* pair is an edge.

**A repeated level: the same gap law, in both directions.** The statement above is about a family with one node per level. On a level function `lvl` that need
not be injective — a profile with two nodes at one level — the comparison family is `levelFull lvl v = {u < v | lvl u < lvl v}`, which is a level family for any
`lvl` (`VON-C-000407`), and `Von.LevelFamily.total_le_levelFull` gives `total F r n ≤ total (levelFull lvl) r n` for every graded `F`. Then

    Von.LevelFamily.total_eq_levelFull_iff :
      total F r n = total (levelFull lvl) r n  ↔  ∀ v ≤ n, ∀ u, lvl u < lvl v → u ∉ F.kids v → n + 2 ≤ lvl v − lvl u + r

(`VON-C-000411`), under three hypotheses on the level function: `lvl` is label-monotone (`u < v → lvl u ≤ lvl v`), `lvl a ≤ a`, and every level `k ≤ n` has a node
`pick k` of that level with `pick k ≤ n`. The load-bearing half is the strict one: if `F` omits `u → v` with a small level gap then `F` is *strictly* below the level
maximum. The witness is built inside `levelFull lvl`, not inside `F` — `{u, v} ∪ pick '' L` for the level set `L = [lvl u − i, lvl u) ∪ (lvl v, lvl v + j]` with
`i = min (lvl u) (r − 1)` and `j = r − 1 − i` — and because every pair of its members has increasing levels, the whole set is a chain, so no consecutiveness
argument is needed. Since the witness never consults `F`, the question of whether an omission is *live* or *dead* (`VON-C-000401`) does not arise: deadness was
never the obstruction, the comparison class was. `Von.LevelFamily.far_of_maximal` gives the same conclusion for a *maximiser* among graded families, which is how
the plateau was originally measured; `VON-E-207`'s census and the four fibres of `VON-C-000400` are therefore corollaries of the theorem rather than evidence for it.

**The characterisation decides; it does not count.** How far below the maximum a non-maximal family sits was measured on the `(1,1,2,1,1)` profile (`VON-E-211`, 768
families, 3,072 family-rung cases). The deficit `total (levelFull lvl) r n − total F r n` is exactly the number of full-family chains using at least one omitted edge
— confirmed in every case — but it is **not** the sum over omitted pairs of the chains through each: that linear formula fails on 432 of 768 families at rung 2 and
256 of 768 at rung 3, the obstruction being three-node chains that use two omitted edges (`VON-C-000412`). The deficit is a sum over chains classified by how many
missing edges they use, and no per-edge accounting can be correct.

**What the code layer meets, and what it does not.** Two of the three hypotheses are theorems on codes: `Von.height_mono_code` gives `a ≤ b → H a ≤ H b` and
`Von.height_le_self` gives `H a ≤ a` (`VON-C-000414`), the monotonicity being proved through the top child `maxKid t` — a bigger number cannot have a strictly
smaller highest bit. The third fails, and it fails structurally: the smallest code of height `k` is a tower `0, 1, 2, 4, 16, 65536, …`, so inside `{0,…,n}` only
levels up to `4` are occupied for any `n ≤ 20,000` (`VON-E-212`, `VON-C-000413`). The characterisation therefore reaches rungs `r ≤ 4` on a code fibre, however
large `n` is made.

The bridge from codes to level families (`F176b`) is open: that a chain-profile code induces a level family whose ladder agrees, rung by rung, with the code
ladder has not been shown.
Accordingly the binomial table of §10 is proved twice, once directly for `codeChainTotal_numCode` and once through `Von.LevelFamily.total_full`, and the coincidence
between the two routes is checked rather than derived.

## 11. What is open

* **The code ↔ level-family bridge.** §10's characterisation is for level families. That a chain-profile code induces one with
  `total = codeChainTotal` is open (`F176b`); until it is proved, the binomial values of §10 and the characterisation are independent results.
* **A repeated level under the gap law — settled, with a caveat.** The gap condition is now a characterisation, not one direction: `total_eq_levelFull_iff` holds
  for any occupied label-monotone level function, so a profile with two nodes at a level is covered, and the large maximiser sets counted in `VON-E-208` (1,024 at
  rung 4 of `(1,1,2,2,1)`) are all described by the gap condition (`VON-C-000411`). What remains there is quantitative rather than structural: the deficit has no
  linear formula (`VON-C-000412`), so §9's closed form for the gap does not extend to a closed form for the deficit, and §9's family still has no maximiser count.
  The caveat is on the code side: the level structure of the encoding is tower-sparse, so the characterisation reaches only small rungs on an initial segment of
  codes (`VON-C-000413`).
* **Two repeated levels.** Where the constraints interact, the reduction of §9 is unavailable: `(1,1,2,1,1)` has gap 1 while `(1,1,2,3,1)`
  has gap 3, and no closed form is known. This is the honest edge of the counting programme.
* **The proof of §9's upper bound.** The measured formula needs a proof, and the route is clear: the layer-cake identity
  `Σ_v |kids v| = Σ_{j≥1} #{v : |kids v| ≥ j}` together with `#{v at the repeated level : |kids v| ≥ j} ≤ min(k, #{admissible subsets of
  size ≥ j})` gives the min-sum form of `Σ_k`. The identity `Σ_{j≥1} min(k, #{a ∈ s : j ≤ a}) = ` sum of the `k` largest elements of `s` is
  the general lemma worth stating on its own; it has nothing to do with this fibre.
* **General profile fibres.** Fibre sizes measured on all trees of height `≤ 4` are `1, 1, 2, 8, 68, 1248` (`VON-E-201`), with no product
  structure: the generating function of §3 exists only because a chain profile has one node per level, so the optional edges are independent.
* **The algorithmic reading.** `edgeSum` is a recursion on the number, so `E` of a set is computable from its code without building the
  membership graph. Whether that is asymptotically cheaper than the closure sum has not been measured.

## Appendix — declarations cited

`Von.chainLevel`, `chainLevel_zero`, `chainLevel_succ`, `profile`, `mem_chainLevel_iff_chainProfile`, `profile_of_mem_chainLevel`,
`mem_chainLevel_of_chainProfile`, `card_chainLevel`, `edgeSum`, `edgeSum_code_insert`, `sum_pow_edgeSum`, `card_filter_edgeSum`,
`sum_pow_card_powerset`, `sp`, `kids_sp_succ`, `edgeSum_sp`, `eq_sp_of_edgeSum_eq`, `sp_mem_chainLevel`, `numCode`, `kids_numCode`,
`height_numCode`, `card_filter_height_lt`, `kids_subset_filter_lt`, `edgeSum_le_profile_bound`, `sum_levels_eq_profile_bound`,
`edgeSum_eq_profile_bound_iff`, `height_eq_zero_iff`, `sup_kids`,
`numCode_eq_enc_vNum`, `edgeSum_numCode`, `eq_numCode_of_edgeSum_eq`, `edgeSum_extremes_are_numerals`, `kids_enc`,
`subtree_enc_iff`, `closure_enc_eq_image`, `card_codes`, `edgeSum_enc`, `two_mul_edgeSum_le`, `card_sub_one_le_edgeSum`,
`two_mul_edgeCount_le`, `card_tc_le_edgeCount_succ`, `height_enc_of_rank`, `two_mul_codeNonEdges_enc`, `profile_enc`,
`two_mul_edgeCount_add_crossNonEdges`, `profileBound`, `codeNonEdges`, `codeNonEdges_add_edgeSum`, `codeNonEdges_eq_zero_iff`,
`edgeSum_lt_profileBound_of_profile_two`, `repeatedLevels`, `card_repeatedLevels_le_codeNonEdges`,
`edgeSum_add_repeatedLevels_le_profileBound`, `codeChainCount`, `codeChainTotal`, `codeChainTotal_zero`, `codeChainTotal_one`,
`codeChainTotal_numCode`, `sum_range_choose`, `LevelFamily.chainCount`, `LevelFamily.total`, `LevelFamily.chainCount_full`,
`LevelFamily.total_full`, `LevelFamily.total_le_full`, `LevelFamily.chains`, `LevelFamily.mem_chains_iff`,
`LevelFamily.total_eq_full_iff`, `gap_add_card_le`, `exists_consecutive_of_gap`, `levelFull`, `kids_subset_levelFull`, `total_le_levelFull`,
`total_eq_levelFull_of_far`, `lt_of_lvl_lt`, `pick_le_pick`, `pick_lt_iff`, `pick_inj`, `pick_injOn_Ico`, `LevelFamily.total_lt_of_chains_lt`,
`LevelFamily.total_lt_of_mem_chains`, `LevelFamily.total_lt_levelFull_of_chain`, `LevelFamily.total_lt_levelFull_of_near_omission`,
`LevelFamily.far_of_total_eq`, `LevelFamily.total_eq_levelFull_iff`, `LevelFamily.far_of_maximal`, `maxKid`, `maxKid_lt_two_pow`, `maxKid_mono`,
`height_mono_code`, `height_le_self`. All are audited (`Scripts/AxiomAudit.lean`) and none depends on more than `propext`, `Classical.choice`, `Quot.sound`.
