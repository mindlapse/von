# VON-P-020 — When the abstraction meets the encoding: the level-full bound on the interned-tree ladder

*Formalization report. Every statement marked **proved** is a declaration of `Von`, named inline and audited in `Scripts/AxiomAudit.lean`; every statement
marked **measured** comes from an experiment in `Research/Experiments/` with a sibling `.json` artefact. §7 records a refuted generalisation because its
failure is the informative part; §3c withdraws two of this report's own earlier claims for the same reason, and one of them was vacuous rather than false.*

## 1. The question

`VON-P-018` and `VON-P-019` developed a theory of **graded families**: a `LevelFamily` is a set of nodes with `kids : ℕ → Finset ℕ` and `kids_lt : u ∈ kids v → u
< v`, graded by a level function so that a child is strictly lower. The ladder `chainCount r v` counts chains of `r + 1` nodes topped at `v`, and `total r n`
sums it over `0, …, n`. Against every such family there is a fixed comparison class, the **level-full** family `levelFull lvl` which allows every edge a
grading permits. `VON-C-000411` characterised when a family attains that maximum, by a *gap* condition on omitted pairs; `VON-C-000417` gave a second
characterisation, by a *chain* condition.

The interned-tree encoding (`VON-P-017`) is a graded family in the most concrete possible sense: a hereditarily finite tree is a natural number, its children
are its set bits (`kids t = t.bitIndices.toFinset`), and a child's code is smaller (`kid_lt`) with strictly smaller height. This report asks the question the
two theories make inevitable: **does the plateau theory actually reach the encoding?**

Three answers, and the last one generalises. §§3–3a show the plateau **fails** on the code layer at every rung, with an explicit witness built from the encoding tower.
§3b shows that at rung 1 the *quantitative* question is nevertheless **closed completely** — the deficit is a digit statistic, its vanishing set is exactly the
all-ones codes, and its aggregate is sandwiched between its own last census block minus the digit sum and half the level census. §3c shows the closure is not a
rung-1 accident: a partition identity carries it to rung 2 and then to **every** rung, where the aggregate is a level census whose *weight is the previous rung's
census*, minus the same digit sum rescaled. The rungs compose by substituting weights. A theory can lose its qualitative claim at every level and still be exact at
the levels where both sides are computable — and the exactness, once found, propagates further than the qualitative claim ever did.

## 2. The transfer, and why it is not vacuous

    Von.codeFamily : LevelFamily                        -- kids := kids, kids_lt := kid_lt        (proved)
    Von.codeFamily_chainCount (r v) : codeFamily.chainCount r v = codeChainCount r v              (proved)

The code ladder's recursion (`0 ↦ 1`, `r+1 ↦ Σ over kids`) *is* `LevelFamily.chainCount`'s recursion with the same `kids`, so the identification is
immediate once `kids` agrees. The whole content of the transfer is one lemma:

    Von.height_kid_lt (hc : c ∈ kids t) : H c < H t                                                (proved)

derived from `code_kids` and `height_code` (`H t = (kids t).sup (fun c => H c + 1)`) plus `Finset.le_sup`. With the grading in hand,
`codeFamily_subset_levelFull` places the code family inside `levelFull H`, and the ladder theory applies:

    Von.codeChainCount_le_levelFull (r v) : codeChainCount r v ≤ (levelFull H).chainCount r v       (proved)
    Von.codeFamily_total_eq_iff (r n) : codeFamily.total r n = (levelFull H).total r n
        ↔ ∀ v ≤ n, ∀ s ∈ (levelFull H).chains r v, ¬ codeFamily.HasMissingEdge s                     (proved)

**The first is a new inequality about the encoding**, not a restatement of one: every code rung count is bounded by the level-full count at the same top,
with no hypothesis beyond `height_kid_lt`.

**The second is the point of the paper.** `VON-C-000413` measured the hypotheses of the *gap* characterisation on 20,001 codes and found that the occupancy
hypothesis — every level inside `{0, …, n}` occupied — fails above level 4, because the least code of height `k` is a tower (`0, 1, 2, 4, 16, 65536, …`). The
conclusion recorded there was that "`n` buys width, not depth", so the gap form reaches only rungs `r ≤ 4` on a code fibre. The chain form needs **only the
grading**, which is `height_kid_lt`. So the plateau question is well posed on the code layer at *every* rung, and the occupancy obstruction is bypassed
rather than worked around.

One caveat, stated because it is a real difference and not an oversight: `codeChainTotal` sums over `closure t` while `codeFamily.total` sums over `{0, …, n}`.
They are different objects and are deliberately not identified. The per-top bound is the statement that transfers without a support argument.

## 3. The answer is negative, and it took four steps

**Measured first (`von-e-218`).** Computing both ladders from the same height function, for `n ∈ {200, 500, 2000}`:

| rung | code (`n = 2000`) | level-full | deficit | attained |
| --- | --- | --- | --- | --- |
| 1 | 10,870 | 31,813 | 20,943 | 0.342 |
| 2 | 16,747 | 105,267 | 88,520 | 0.159 |
| 3 | 14,732 | 123,094 | 108,362 | 0.120 |
| 4 | 6,870 | 47,640 | 40,770 | 0.144 |

No non-empty rung is maximal on any bound. The attained fraction is 12–34% and is not monotone in the rung: it bottoms at rung 3 and rises at rung 4, where
both ladders approach the fibre's depth limit (`max H = 4` inside 2000).

**A distinction the measurement forced.** Rungs 5 and 6 have `code_total = levelfull_total = 0`, so `deficit = 0` reads as "maximal" to a naive check. It is
emptiness, not agreement: no six-node chain exists on either side inside the bound. The experiment now labels `empty_rung` separately and restricts the claim
to non-empty rungs. **A comparison of two zeros is not a measurement of agreement** — the same error as `VON-C-000421`'s domain too narrow to refute its own
claim, one level down.

**Rung 1 proved, for every bound.** The witness is `4 = 2^2`: it has the single code child `2`, but `H 4 = 3`, so `0`, `1`, `2` — and in fact `3` — are all
smaller and lower and therefore level-full children.

    Von.height_zero/one/two/four, kids_four, levelFull_kids_four_subset                    (proved)
    Von.codeChainCount_one_four_lt : codeChainCount 1 4 < (levelFull H).chainCount 1 4      (proved)
    Von.codeFamily_total_one_lt (n) (4 ≤ n) : codeFamily.total 1 n < (levelFull H).total 1 n (proved)

Since `codeChainCount_le_levelFull` forbids the code side from recovering the difference, a single strict top decides the totals for all `n ≥ 4`.

**Rungs 2 and 3 fall to the same top.** At `4` the code side is *forced*: `kids 4 = {2}`, `kids 2 = {1}`, `kids 1 = {0}`, `kids 0 = ∅`, so `4 → 2 → 1 → 0`
is the only chain and `codeChainCount r 4 = 1` at every rung up to 3, while the level-full side counts `4`, `5`, `2`:

    Von.codeFamily_total_lt_of_le_three (r) (1 ≤ r) (r ≤ 3) (n) (4 ≤ n) :                     (proved)
      codeFamily.total r n < (levelFull H).total r n

**Rung 4 needs a different top, and a lemma explains why one is enough.** The structural statement, and the reason behind every witness above:

    Von.codeChainCount_lt_of_missing_child (hu : u ∈ (levelFull H).kids v) (hnot : u ∉ kids v)  (proved)
      (hpos : 1 ≤ (levelFull H).chainCount r u) :
      codeChainCount (r+1) v < (levelFull H).chainCount (r+1) v

**A top that lets the encoding omit a child which itself carries a chain of length `r` counts strictly fewer chains of length `r+1`.** The proof is a
sandwich: the code count is pointwise bounded by the level-full counts over the code's own children, those children sit inside the level-full children with
`u` deleted, and `Finset.sum_erase_add` writes the level-full sum as that sum plus `chainCount r u`, which `hpos` bounds below by one. The deficit is
**omission × depth below the omitted child**. With it, rung 4 is immediate at `16 = 2^4`, whose only code child is `4` while `8 = 2^3` is a level-full child
carrying two four-node chains:

    Von.codeChainCount_four_sixteen_lt, Von.codeFamily_total_four_lt (n) (16 ≤ n)              (proved)

**The covered range.**

| rungs | proved for | by |
| --- | --- | --- |
| 1, 2, 3 | every `n ≥ 4` | `codeFamily_total_lt_of_le_three` |
| 4 | every `n ≥ 16` | `codeFamily_total_four_lt` |
| ≥ 5 | empty below `n = 65536` | `max H ≤ 4` for `n < 65536` |

Rung 4 is empty below `n = 16` — no chain of five nodes exists — so "every `n ≥ 16`" covers every bound at which the rung exists at all. On the code fibre,
**every rung that is non-empty at any bound below 65536 is strict**: the plateau fails everywhere it can be asked.

## 3a. The general rung: the tower, not the powers of two

`VON-C-000430` reduced the general claim to exhibiting, for each `r`, a top `v` with an omitted child `u` of depth below it. §7 records the failed candidate
`(2^{r+1}, 2^r)`. The correct witness replaces the *exponent* by the tower:

    u = EncTower (r − 1),     v = 2 ^ (u + 1)

Then `kids v = {u + 1}` omits `u`; `u < v` (`Nat.lt_two_pow_self`); and `H u < H v` needs only two facts — `H (2^(n+1)) = H (n+1) + 1` and monotonicity of
`H` in the code (`height_mono_code`) — with **no** exact value of `H (u + 1)` required:

    Von.height_EncTower (r) : H (EncTower r) = r                                                 (proved)
    Von.height_two_pow_succ (n) : H (2 ^ (n + 1)) = H (n + 1) + 1                                 (proved)
    Von.EncTower_lt_succ, EncTower_lt_two_pow_succ, kids_EncTower_succ                            (proved)
    Von.one_le_levelFull_chainCount_EncTower (r j) (j ≤ r) : 1 ≤ (levelFull H).chainCount j (EncTower r)  (proved)
    Von.codeChainCount_pow_lt (m) : codeChainCount (m+1) (2 ^ (EncTower m + 1)) < …               (proved)
    Von.exists_codeChainCount_lt_of_one_le (r) (1 ≤ r) : ∃ v, codeChainCount r v < …              (proved)
    Von.exists_bound_codeFamily_total_lt (r) (1 ≤ r) : ∃ N, ∀ n ≥ N, codeFamily.total r n < …     (proved)

**So the plateau fails on the code layer at every rung**, for every bound beyond an explicit `N(r) = 2 ^ (EncTower (r−1) + 1)`. §§3's results for `r ≤ 4` were
the first four instances of this, and their small witnesses (`4`, `16`) are not instances of the general construction — the general witness for `r = 1` is
already `2^2 = 4`, but at `r = 3` it is `2^5 = 32`, not the `4` that §3 used.

**Why the tower and not the powers of two** — the whole content of §7 — is that `H` is the height of the *code*, and `2^k = code {k}` so `H (2^k) = H k + 1`.
Asking for `H (2^k) = k + 1` is asking `H k = k`, which holds only for `k ≤ 4`. The tower `EncTower r` is defined exactly so that its *height* is `r`
(`height_EncTower`), which is why the child must be a tower value while the top may be a power of two.

## 3b. Rung 1, solved completely

At rung 1 the quantitative question is not merely answered — it is closed. The deficit there is a **digit statistic**, and every aggregate of it is a closed form.

**The value.** The level-full family's children of a code are the initial segment `0, …, EncTower (H v) − 1` (`levelFull_kids_eq_range`), while the code's own children
are its set bits. So the rung-1 deficit is the number of *zeros* in that window:

    Von.deficit_one_eq (v)      : (levelFull H).chainCount 1 v − codeChainCount 1 v = EncTower (H v) − #kids v   (proved)
    Von.deficit_one_eq_zeros (v): (levelFull H).chainCount 1 v − codeChainCount 1 v
                                    = #(range (EncTower (H v)) \ kids v)                                          (proved)
    Von.levelFull_chainCount_one (v) : (levelFull H).chainCount 1 v = EncTower (H v)                             (proved)
    Von.codeChainCount_one (v)       : codeChainCount 1 v = #kids v                                              (proved)

Both sides are separately exact, which is unusual here: at rung `r ≥ 2` the level-full side has only bounds.

**The vanishing set.** The deficit is zero at exactly one code per height:

    Von.deficit_one_eq_zero_iff (v) : deficit 1 v = 0 ↔ v = 2 ^ EncTower (H v) − 1                                  (proved)
    Von.complete_code_unique_per_height : two complete codes of equal height are equal                               (proved)
    Von.complete_at_height (u h) : H u = h → (levelFull H).kids u \ kids u = ∅ ↔ u = 2 ^ EncTower h − 1             (proved)

So the rung-1 deficit vanishes on the set `{2 ^ EncTower j − 1}`, and nowhere else — the complete codes are the all-ones blocks at each height.

**The aggregates.** Summing over a full tower block separates into two independent invariants:

    Von.sum_EncTower_height (h) : Σ_{v < EncTower (h+1)} EncTower (H v)
                                    = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j)                        (proved)
    Von.sum_deficit_one (h) : Σ_{v < EncTower (h+1)} deficit 1 v = [that census] − Σ_{v < EncTower (h+1)} #kids v   (proved)

The first summand is **arithmetic** — it depends only on the tower and on the level census, not on the family at all. The second is **bits**. The truncated version
needs one extra term because the weight `EncTower (H u)` is constant between tower steps:

    Von.sum_EncTower_height_range (h N) : Σ_{u < N} EncTower (H u)
      = Σ_{j < h} EncTower j · (EncTower (j+1) − EncTower j) + EncTower h · (N − EncTower h)                       (proved)
    Von.sum_deficit_one_lt (N) : Σ_{v < N} deficit 1 v = Σ_{v < N} EncTower (H v) − Σ_{v < N} #kids v               (proved)

`Σ_{v<N} #kids v` is available at every `N` by a **log-depth recursion** rather than a closed form — the digit sum is self-similar:

    Von.sum_card_kids_two_mul' (M)         : S(2M) = 2·S(M) + M                                                    (proved)
    Von.sum_card_kids_two_mul_add_one' (M) : S(2M+1) = 2·S(M) + M + #kids M                                        (proved)

where `S(N) = Σ_{v<N} #kids v`. Both were checked against direct enumeration for every `N < 300` **before** formalisation — the odd case is `#kids M`, not
`#kids M + 1`, and the difference is exactly what an unmeasured formalisation would have taken on trust.

**The growth.** The aggregate grows, and its share of the census is sandwiched at exactly one half:

    Von.census_ge_last (h)  : EncTower h · (EncTower (h+1) − EncTower h) ≤ census h                                 (proved)
    Von.sum_deficit_one_ge (h) : EncTower h·(EncTower (h+1) − EncTower h) − EncTower h·2^(EncTower h − 1)
                                   ≤ Σ_{v < EncTower (h+1)} deficit 1 v                                             (proved)
    Von.sum_deficit_one_le_half (h) : 2 · Σ_{v < EncTower (h+1)} deficit 1 v ≤ census h                             (proved)
    Von.sum_deficit_one_sandwich (h) : [lower] ∧ [upper]                                                            (proved)

**Measured**: the share is `0.200`, `0.396`, `0.4999` at `h = 2, 3, 4` — tending to `1/2` from below. The two bounds explain the limit exactly: the census is at most
`M · 2^M` and the digit sum is exactly half of that, so the deficit cannot exceed half the census; and the top block alone already exceeds the half it would need to
fall short. The residual `M²/census` vanishes.

**The one technical step, and why it is worth recording.** The bound `census ≤ M · 2^M` looked like it needed a block-by-block estimate. It needed a telescoping:

    Von.EncTower_gap_le_sq_sub (j) : EncTower j · (EncTower (j+1) − EncTower j)
                                       ≤ (EncTower (j+1))² − (EncTower j)²                                          (proved)
    Von.sum_EncTower_gap_le_sq (h) : Σ_{j < h} EncTower j · (EncTower (j+1) − EncTower j) ≤ (EncTower h)²           (proved)

The natural majorant of a term of the shape `(x) · (gap)` is not `x'²` but the *difference* `x'² − x²`, because the gap times the sum is at least the gap times the
smaller factor. It sums to a single term, and the tower's super-exponential growth makes it tight. This is a proof pattern, not an accident: any summand of the form
`(something) · (consecutive difference)` has one.

**Rung 1, therefore, is closed on five fronts** — value, vanishing set, full-block aggregate, truncated aggregate, and growth with a two-sided bound. No question
asked about the code layer at rung 1 remains open.



## 3c. Rung 2, and then every rung

Rung 1 was closed by separating the census from the digit sum. The question §3b leaves is whether that separation is peculiar to rung 1 — where both sides happen to be separately exact — or
whether it propagates. It propagates, and the reason is a single partition identity.

**The identity.** `omittedWeight 1 v` sums `EncTower (H w)` over the *omitted* children of `v`. Put the code's own children back:

    Von.omittedWeight_one_add_kids (v) :
      omittedWeight 1 v + Σ_{w ∈ kids v} EncTower (H w) = (levelFull H).chainCount 2 v

Omitted children and code children **partition** the level-full children, so nothing is left over. Both halves then aggregate: the left is the level census `Σ_v chainCount 2 v`, closed
for any rung by §3b's machinery; the right is a weighted digit sum,

    Von.sum_kids_weight_succ :
      ∀ (M) (f), Σ_{v < 2^(M+1)} Σ_{u ∈ kids v} f u = 2^M · Σ_{j ≤ M} f j

which is `-000460`'s digit sum with a general weight, from the two bit-shifts `kids_two_mul` and `kids_two_mul_add_one`. Hence

    Von.sum_deficit_two (h) :
      Σ_{v < EncTower (h+1)} deficit 2 v
        = Σ_{j ≤ h} l2c j · (EncTower (j+1) − EncTower j) − 2^(EncTower h − 1) · S(EncTower h)

with `l2c i = Σ_{j<i} EncTower j · (EncTower (j+1) − EncTower j)` and `S` the digit sum. The measured values `30` at `h = 3` and `2 424 046` at `h = 4` (`von-e-222`) are reproduced
exactly by the closed form.

**The structure, which is the result.** Put the two rungs side by side:

| rung | aggregate | weight | scaling |
| --- | --- | --- | --- |
| 1 | `Σ_{j≤h} EncTower j · w j − S(M)` | `EncTower j` | `1` |
| 2 | `Σ_{j≤h} l2c j · w j − 2^(M−1) · S(M)` | `l2c j` | `2^(M−1)` |

The weight at rung `r` is the **rung-`(r−1)` level-full census at that height**; the tower-difference sum `w j = EncTower (j+1) − EncTower j` is unchanged; the digit sum is the *same
function*, only rescaled. **The rungs compose by substituting weights** — no new combinatorics per rung.

**Every rung, with no hypothesis on `n`.**

    Von.sum_deficit_succ (n h) :
      Σ_{v < EncTower (h+1)} deficit (n+1) v
        = Σ_{v < EncTower (h+1)} chainCount_full (n+1) v − 2^(EncTower h − 1) · Σ_{w < EncTower h} codeChainCount n w

    Von.sum_levelFull_chainCount (r h) :
      Σ_{v < EncTower (h+1)} chainCount_full r v
        = Σ_{j ≤ h} chainCount_full r (EncTower j) · (EncTower (j+1) − EncTower j)

The second holds because `chainCount r v` depends on `v` only through `H v` (`levelFull_chainCount_congr_height` with `height_EncTower`), and it generalises `sum_EncTower_height`
(`r = 1`) and `l2c` (`r = 2`) into one statement. The proof of the first is three steps and introduces no new combinatorics: both sides of the deficit factor through the weighted digit
sum.

**The scaling is rung-independent, and a prediction that it was not is wrong.** From the rung-2 pattern I predicted the scaling would change to `2^(M−2)` at `r = 3`, on the reasoning
that two bit positions are pinned instead of one. Measured at `h = 3`:

| rung | deficit | census | `census − 2^(M−1)·agg` | `census − 2^(M−2)·agg` |
| --- | --- | --- | --- | --- |
| 1 | 21 | 53 | **21** | 37 |
| 2 | 30 | 62 | **30** | 46 |
| 3 | 8 | 24 | **8** | 16 |

Every rung matches `2^(M−1)` and none matches `2^(M−2)`. With the proof in hand the reason is visible: `2^(M−1)` comes from aggregating `Σ_{w ∈ kids v}` over `v < 2^M`, which pins
exactly **one** bit position however deep the chain is. The rung enters through the *weight*, never the scaling. The prediction confused "the chain has depth `r`" with "the
aggregation pins `r` positions"; the aggregation runs over `v`, one level at a time.

**The code aggregate is a tower recursion.**

    Von.sum_codeChainCount_tower_step (n h) (0 < n) (0 < h) :
      Σ_{w < EncTower h} codeChainCount n w = 2^(EncTower (h−1) − 1) · Σ_{w < EncTower (h−1)} codeChainCount (n−1) w
    Von.sum_codeChainCount_eq_zero (n h) (h ≤ n) : Σ_{w < EncTower h} codeChainCount n w = 0

Rung and height descend **together**, which is why it terminates — a fact invisible at rung 2. Below `EncTower h` every code has height `< h` and an `(n+1)`-node chain needs height
`≥ n`, so the aggregate dies exactly when the rung outruns the height. The single remaining object is therefore a `min(n, h)`-step recursion, the same character as `-000460`'s halving
recursion for `S(N)`. A one-line product formula would have to encode a product whose length is the rung; the recursion *is* the compact description.

**What the deficit share does, and three claims withdrawn.** Measuring `share(r, h) = Σ deficit r / Σ chainCount_full r` over full blocks (`von-e-223`, `von-e-224`; `h = 6` is a
dominant-block limit because `EncTower 7` has about `10^19700` digits):

| `h` | rung 1 | 2 | 3 | 4 | 5 | 6 | peak |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 0.2000 | 0.0000 | | | | | 0.2000 (r1) |
| 3 | 0.3962 | 0.4839 | 0.3333 | | | | 0.4839 (r2) |
| 4 | 0.4999 | 0.6980 | 0.7419 | 0.6666 | | | 0.7419 (r3) |
| 5 | 0.5000 | 0.7500 | 0.8490 | 0.8709 | 0.8333 | | 0.8709 (r4) |
| 6 *(limit)* | 0.5000 | 0.7500 | 0.8750 | 0.9245 | 0.9355 | 0.9166 | 0.9355 (r5) |

So at full blocks: **the share is not monotone in the rung** (it peaks, then drops); **the peak sits at rung `h − 1`** at all five heights reached; and **the peak value
rises toward 1** — `0.200, 0.484, 0.742, 0.871, 0.935` — with gaps roughly halving.

**But the peak moves when the block is truncated, and that changes what the table means.** Measuring every `N` inside the `h = 4` block (`von-e-225`):

| `N` | peak rung | peak share |
| --- | --- | --- |
| 17 – 35 | `maxH` (4) | 0.958333 = `23/24` |
| 36 – 65536 | `maxH − 1` (3) | 0.9589 falling to 0.7419 |

The peak is at rung `maxH` just above the block boundary and at `maxH − 1` from `N = 36` on. **The largest share anywhere in the block is `0.961364` at `N = 44`, rung 3 —
not at the full block**, whose `0.7419` is the *smallest* rung-3 peak in range. So the peak at `h − 1` is where the share settles at the **end** of a block, not a property
of the rung ladder: at the block's end the height-`h` codes are numerous while their rung-`h` level-full count has collapsed, so rung `h−1` carries the larger share.

**And the constant stretch is a theorem, not a measurement.** On `[EncTower h, 3 · EncTower h)`:

    Von.codeChainCount_EncTower_stretch_three (h v) : EncTower h ≤ v → v < 3 · EncTower h → codeChainCount h v = 1

A code below `3 · EncTower h` has bits within `[0, EncTower h + 1]`, so its only children of maximal height are `EncTower h` and `EncTower h + 1`, each contributing `1`; and
`exactly_one_bit` says exactly one of those two bits is set, because two children contribute at least the sum of their bits to the code. That last step is the first place in
this report where the encoding's **additive** structure does real work — every earlier bit argument went through `bitIndices` alone.

With height-invariance doing the level-full side, the share on the stretch is then a theorem too:

    Von.levelFull_chainCount_four_Ico : ∀ v ∈ Ico 16 48, chainCount_full 4 v = chainCount_full 4 16
    Von.share_four_Ico :
      (Σ_{v ∈ Ico 16 48} deficit 4 v) · 24 = (Σ_{v ∈ Ico 16 48} chainCount_full 4 v) · 23

stated multiplicatively so no truncated division appears. The `23/24` is `von-e-225`'s first-stretch value, now proved at `h = 4`; the general stretch is proved for the code
layer and the general share is not. **The stretch is also proved sharp**: `codeChainCount_EncTower_three_mul` shows the count is `2` at `3 · EncTower h`, so the constant
`3` cannot be improved. That last step needed `kids (2^a + 2^b) = {a, b}`, the equality companion of `Σ_{i ∈ kids v} 2^i = v` — a code cannot carry a bit it does not pay
for.

Three claims made during this programme are withdrawn here rather than removed.

1. **"The deficit is the entire census once the rung passes the height."** `sum_deficit_succ_top` states exactly this and is true, but its hypothesis puts the rung at `≥ h + 1`, where
   the census itself is zero — no chain of `r + 1` nodes fits in a block whose heights are at most `h`. The identity holds as `0 = 0` over its whole range. The zero-census rungs begin
   exactly at `h + 1`, which `von-e-223` reports directly. What replaces it is the table above: the deficit's largest full-block share is `0.9355` at `h = 6`, undefined beyond `h`.
2. **"The share increases with the rung."** True only up to `h − 1`.
3. **"The peak at `h − 1` is a property of the rung ladder."** It is a property of the block's *end*; truncated, the peak sits at `maxH` and reaches `23/24`.

The first two were caught by measurement, the second only after a first version of the experiment reported the vacuity check as passing on an **empty** set of rows — the failure
mode `VON-C-000426` records, that a guard against vacuity can itself be vacuous. Keeping the zero-census rows and printing the ratio as undefined is what exposed claim 1. The third
was caught only because the truncated aggregate became available; before that, no measurement could distinguish "peak at `h−1`" from "peak at `h−1` at the block's end".

**Measured, not proved.** The peak's position and its growth are measurements at five heights. Every ingredient is a theorem — `sum_levelFull_chainCount` for the census,
`sum_codeChainCount_tower_step` with `sum_codeChainCount_eq_zero` for the code aggregate, `sum_deficit_succ` for the deficit — so the measurement is of the closed forms and not of the
code layer by enumeration. A proof of the peak would need `Σ code r / Σ chainCount r` to be minimised at `r = h − 1`; both factors are monotone in `r` in opposite directions, so
the statement is a two-sided comparison. It is not proved.

## 3d. The ladder is an elementary symmetric function

Everything in §3a–§3c is a slice of one object. Write `L r h` for the level-full chain count at the tower of height `h` —
`L r h := chainCount_full r (EncTower h)` — and `w j := EncTower (j+1) − EncTower j` for the number of codes at height
exactly `j`. Two facts turn the whole ladder into a single classical object.

**The recursion and its factorisation.** `L (r+1) h = Σ_{j<h} L r j · w j`, and hence the *Pascal* relation
`L (r+1) (h+1) = L (r+1) h + w h · L r h`. Reading the second relation as a statement about the generating function
`f_h(x) = Σ_r L r h · x^r` gives `f_h − f_{h−1} = x · w_{h−1} · f_{h−1}`, so `f_h` **factors completely**:

    Σ_r L r h · x^r = Π_{j<h} (1 + x · w j)        i.e.        L r h = e_r(w 0, …, w_{h−1})

`L r h` is the `r`-th elementary symmetric function of the weights. `L r h` depends only on `H` (`levelFull_chainCount_eq_of_height`),
the weights telescope (`Σ_{j<h} w j = EncTower h`, so `L 1 h = EncTower h`), and the ladder is bracketed by
`1 ≤ L r h ≤ (EncTower h)^r`.

**This retracts an earlier judgement in this paper.** §6 previously asserted that the recursion is the compact description of
the ladder and that a closed form would ask for the wrong shape. The closed form was one factorisation away. Every rung value
computed by iterating sums is a classical symmetric function: `L 3 4 = 62 = e_3(1, 1, 2, 12)`.

**The values are kernel-checked, not computed.** `L` cannot be evaluated (`H` is not computable), so the tables of §3c rested
on Python. `ladderC`, the same recursion written directly on the weights, is executable and proved equal to `L`; with it the
rows become `decide`-checked: `h = 3: 1, 4, 5, 2, 0`; `h = 4: 1, 16, 53, 62, 24, 0`; `h = 5: 1, 65536, 1048373, 3472622,
4062264, 1572480, 0` — the same numerals, now kernel-checked, and independently confirmed by `von-e-226` against a
definitional computation of `chainCount_full`.

**The peak is a unimodality question, and half of it is settled.** `L · h` rises to `r = h−1`, drops at `h`, and vanishes
above. The upper half is characterised exactly: writing `comp h := Σ_{j<h} Π_{i≠j} w i` for the rung below the top,

    (comp h : ℚ) / (Π_{j<h} w j) = Σ_{j<h} 1 / w j                   [the complement identity as a ratio]
    e_k ≥ e_{k+1}  ↔  1 ≤ Σ_{j≤k} 1 / w j                             [every step of the ladder, exactly]

so the ladder's last step turns down because `w 0 = 1` already makes the reciprocal sum at least `1`. For an arbitrary
weight sequence the turning point is decided by that one sum: `(2, 3)` has `1/2 + 1/3 < 1` and rises, `(2, 3, 4)` has
`1/2 + 1/3 + 1/4 ≥ 1` and turns. **The lower half is not proved**: that `L` rises all the way to `h − 1` is measured at six
heights and has no proof.

**Why the peak is at the top, and why that is not automatic.** The weights are *super-increasing*: `Σ_{i<j} w i ≤ w j`, since
`w j = EncTower (j+1) − EncTower j ≥ EncTower j` follows from `2n ≤ 2^n`. Each weight dominates everything below it, so in
`Π (1 + x·w j)` the large factors dominate and the coefficients are still rising at degree `h−1`. This replaces the earlier
"the rung-`h` count collapses at the block's end" reading, which was the shape of `L` expressed in block coordinates.

**Super-increasing is not sufficient, and the counterexample is its least member.** `w = (1, 1, 2, 4, 8)` — each term the
sum of its predecessors from index 2 — gives `e = 1, 16, 85, 190, 184, 64`, so `e_4 = 184 < 190 = e_3` and the peak sits at
`h − 2` (`super_increasing_does_not_put_peak_at_top`, kernel-checked). Since `e_r` is nondecreasing in each weight, settling
that sequence settles every super-increasing sequence at or below it, so no weakening of the hypothesis that still admits
it can work. At `h = 5` the criterion on the last coordinate is exact: the failures are the interval `w_4 ∈ [8, 13]`, and
`w_4 = 14` gives the tie `e_3 = e_4 = 316`, i.e. `(7/4)·Σ_{i<4} w i` is the threshold. The repair is a *gap*,
`w j ≥ (1+t)·Σ_{i<j} w i`: the smallest `t` that works is `0` for `h ≤ 4` and `0.05` for every `h` from 5 to 30 — flat in
`h`, whereas the ladder's last ratio is 4095. The ladder is far inside the safe region, which is why the earlier reading
survived five block computations without meeting the boundary. (The mechanism is not a per-coordinate gap at the last
index: in the near-minimal `(1, 1, 3, 6, 11)` it is the *early* coordinates being slightly larger that moves the peak, so
the last-coordinate threshold does not generalise on its own.)

**The peak is a sequential object.** Two one-term recursions determine it, both pure rewritings of the Pascal step and
neither needing induction:

    e_{k+2} − e_{k+1}       = (e_{k+2}^{(k+2)} − e_{k+1}^{(k+2)}) + w (k+2) · (e_{k+1}^{(k+2)} − e_k^{(k+2)})
    e_{k+2}^{(k+2)} − e_{k+1}^{(k+2)} = w (k+1) · (e_{k+1}^{(k+1)} − e_k^{(k+1)}) − e_{k+1}^{(k+1)}

The first says the step into the peak is **affine in the last weight, with slope equal to the earlier step**. A slope and
an intercept give one zero, so for any fixed prefix the set of last weights that keep the peak at the top is an interval —
which is what the search at `h = 5` found (`w_4 ∈ [8,13]`) and what the recursions explain. The threshold follows rather
than being tabulated: for `(1,1,2,4,x)` the step is identically `x − 14`, so the peak is at the top exactly for `x ≥ 14`,
with equality at `14`. The same two recursions compute the peak of *any* weight sequence from the sequence alone, one term
at a time, in the way `ladderC` computes the ladder values.

**The threshold, and why the geometric case cannot be repaired.** The affine step has a threshold
`x*_k := −Δ_k/Σ_k`, and the criterion `w ≥ x*_k` is best stated multiplied through as `w·Σ_k ≥ −Δ_k` — dividing reverses
the inequality once `Σ_k` is negative, which is exactly the regime that matters. That regime is absorbing:
`Σ_{k+1} = Δ_k + w_k·Σ_k` is a sum of two negative terms once both are negative, so no later weight repairs it and the
peak is permanently at `n−2`. For the geometric sequence this happens at `h = 5`, so `1,1,2,4,8,16,…` has its peak at
`n−2` for every `n ≥ 5` — the boundary case of super-increasing is not an isolated failure but a permanent one. The
threshold itself is increasing in the length and converges: the ladder gives `3, 38/9, 1244892/294821 → 4.2225` against a
next weight of `2^65536`, whereas a gap family `w_j = ⌈(1+t)Σ_{i<j}w_i⌉` gives limits `8.94, 8.55, 6.78, 2.33` for
`t = 0.01, 0.05, 0.2, 1`. So the open statement is not "some `t` works" but "the limit of `x*` is bounded by a function of
the gap" — and the limits rising as the gap shrinks say that function cannot be constant.

**The threshold rises, and the weights are irrelevant to that.** With `t_k` the top margin and `s_k` the peak step of the
length-`k+2` prefix, the cross product of consecutive pairs is

    t_k · s_{k+1} − t_{k+1} · s_k  =  t_k² + P · s_k

so substituting the two recursions cancels every occurrence of the last weight. The growth rate of the weights therefore
decides only the *value* the threshold tends to, never whether it rises. The statement needs one hypothesis, `0 ≤ s_k`, in
the crossed form; the ratio form needs both steps positive because dividing does. The one family measured as
non-monotone — the geometric sequence, `3, 14, −20, …` — is exactly the family whose peak step changes sign at that step
(`1, 1, −6, −216`), so the theorem is silent there by its hypothesis rather than contradicted by the data.

**The threshold is a ratio of reciprocals.** With `P` the prefix product, `σ = Σ 1/w_j` and `τ = Σ_{i<j}1/(w_iw_j)`, the
margin and the peak step factor as

    −t_k = P·(σ − 1)        s_k = P·(σ − τ)        x*_k = (σ − 1)/(σ − τ)

Both are now exact (`topMargin_rat_eq`, `peakStep_rat_eq`): the first is the complement identity this paper already used at
the top of the ladder; the second is the same duality one index further, `e_{m−2} = P·e_2(1/w)`, obtained from a second
complement recursion. So the threshold is exactly `(σ−1)/(σ−τ)`, and the remaining hypothesis — that the peak stays at
the top — is the single inequality `σ > τ`. The gain is that the hypothesis becomes a statement about the reciprocal sequence: the weights being
super-increasing is the reciprocals decaying at ratio at least `1/(2+t)`, and the peak staying at the top is `σ > τ`. The
geometric sequence has reciprocal ratio exactly `1/2` forever — the `t = 0` boundary — while the ladder's decay is
`1/2, 1/6, 0.000183`. One caution the measurement forced: with a rounded gap, `⌈(1+t)Σ⌉ = 2Σ` for small `Σ`, so a nominal
`t = 0.01` is not a genuine gap at those sizes and the asymptotic ratio alone does not decide the criterion — the early
weights dominate `σ − τ`.

**The sign of the peak step is an identity.** With `u_j = 1/w_j`, `σ_m = Σ_{j<m}u_j` and `τ_m = Σ_{i<j<m}u_iu_j`, and
`w_0 = w_1 = 1`,

    σ_m − τ_m = 1 − Σ_{j=2}^{m−1} u_j(σ_j − 1)

whose induction step contributes exactly zero, so it telescopes. Consequently the peak step is positive precisely when the
correction sum is below `1` — the sign is *equal* to a deficit rather than bounded by one. Bounding `σ_j − 1` crudely by
`σ − 1` gives a sufficient condition, but the search found it is not necessary, and the data show why: the ladder and the
geometric family agree on their first three reciprocals and differ at the fourth, so the decision is local. A criterion
in terms of the decay *ratio* is therefore the wrong shape, however natural it looks.

**So the remaining condition is checkable.** The correction sum is bounded by keeping the first few of its terms exactly and
bounding the tail: for a sequence with `u_{k+1} ≤ ρu_k` and `0 ≤ ρ ≤ 1`,

    (1 − ρ)·Σ_{k<n} u_k ≤ u_0

which, cut at a length `J`, gives the criterion `A_J + (σ−1)·u_J/(1−ρ) < 1 ⟹ σ > τ`. On the ladder this certifies the sign
with the bound at `0.632` from `J = 3`; it certifies every gap family tested, and it does not certify the sequences that
fail. The criterion is therefore both sound and non-vacuous — the second property checked separately, since a criterion
that certifies nothing would be equally useless and far easier to mistake for a guarantee.

**The coefficients are unimodal — a classical fact, reached by an elementary route.** Newton's inequalities (1707) give
log-concavity of the normalised elementary symmetric functions and hence unimodality; nothing here is new mathematics. What
the three-line argument contributes is an alternative proof that stays in `ℕ` under the explicit hypothesis `1 < Σ 1/w_j`,
avoiding real-rootedness. It is presented for that reason and not as a discovery. **Newton and Maclaurin both say the
sequence rises and falls; neither says where the turn is**, and that is the question this paper is actually about: the
position, on which the classical theory is silent. The peak-step recursion has both terms negative once the top
margin is negative, so a descending share never turns back up — and the margin is negative exactly when the reciprocal sum
exceeds one. So the ladder's share rises to the top rung and descends after it, with one sign change. Notably this uses
none of the growth machinery that was needed to place the peak at the top: the shape below the peak is free, and
separating the two hypotheses is what made the argument short.

**Peak comparisons need no `argmax`.** Saying "the share rises at every rung up to `r`" instead of "the peak is at `r`"
avoids the tie-breaking and maximality plumbing entirely, and it is the form the rise theorems already take — so the
comparison between a family's peak and a sub-family's is three lines rather than a definitional campaign. The remaining
link between these slope statements and a bound on how far a weight can move the peak is unimodality, which is Newton's
inequality and not this paper's.

**Rising runs compose.** The positive-combination identity survives adding any number of weights to the index set: if the
share on one family rises at every rung up to `r`, so does the share on any family containing it. So a sub-family's peak is
never above the larger family's — and deleting `m` weights lowers the peak by at most `m`, a bound measured to be attained
rather than slack. **The one remaining gap between these slope statements and a statement about where the peak sits is
definitional**, not mathematical.

**The interior, in one identity.** The slope of the share at rung `r` is a positive combination of the slopes of the
share with one weight deleted, at rungs `r` and `r−1`. So the full family rises wherever the deleted family rises, which
places its peak at or above every single-weight deletion's — and that, with the threshold criterion above, bounds how far
one weight can move the peak. Measured, the deletion lowers the peak by `0` or `1` and nothing else, over thirty thousand
deletions.

**An interior rung's threshold is a shorter sequence's threshold.** Raising one weight by `d` makes the rung above it
reach the rung below exactly when `d` times the peak step of the sequence *with that weight deleted* covers the deficit —
multiplied, never divided, and with the direction of motion decided by the deleted sequence's sign. So a weight increase
moves the peak toward wherever the shorter sequence peaks. This reaches, by deletion, what duality could not carry down
from the top rung, and it is the criterion a general family's interior would be judged by.

**Any weight, not just the last.** The elementary symmetric function is affine in every weight, with slope the
`(r−1)`-th symmetric function of the indices *other than* that one — and the "other than" is a `Finset.erase`, not a
deletion map, once the subset sum is generalised from `range h` to an arbitrary finite set. The peak step's derivative in
a weight is therefore the peak step of the shorter sequence at the rung below, which is why raising a weight pushes the
peak toward wherever the shorter sequence peaks. An interior rung now admits the same "shorter sequence decides"
reduction that monotonicity in each weight gives at the top.

**The peak moves up when any weight moves up.** Raising a single weight never lowers the peak, and never moves it more
than one rung. The reason is that each `e_r` is affine in every weight, with slope the `(r−1)`-st elementary symmetric
function of the sequence with that weight deleted — so raising a weight shifts the peak in the direction of the shorter
sequence's own peak. This is proved for the last weight (where the Pascal step exposes it directly); for an interior
weight it needs a deletion map, which is bookkeeping rather than mathematics, and is the cheapest remaining large step.

**The rung below the top of the ladder rises above the one below that, at every length.** For every `n` — no lower bound is needed — the rung
`n+1` exceeds the rung `n` on the prefix of length `n+2`; for the full share that is rung `h−1` above rung `h−2`. This is
what super-increasing-ness could not give: `(1,1,2,4,8)` peaks one rung further down. What the ladder has instead is tower
growth, and the reason the conclusion needs no length bound is that each of the four ingredients — reciprocal bound, product
bound, weight jump, threshold motion — is a theorem rather than a computed instance.

**The peak sits one rung below the top of the ladder, always.** Correction: an earlier draft said the peak was at the top.
It is at `h−1`. The theorem just described bounds the peak's position from *below* — rung `h−1` exceeds rung `h−2` — and the
drop condition bounds it from *above*; the draft cited the first and described the conclusion of both. The local statement
is now proved in both directions, and the global one is Newton's theorem rather than this paper's.

**Growth pays for drift, provably.** The two halves of the peak criterion are both theorems: the reciprocal sum is
below three, and the weight jump between consecutive ladder indices covers the margin term `9P² + P`. The second follows
from the first plus one elementary fact about towers, `2^E − 1 ≥ 4E + 4`. That the estimate is easy is itself the finding:
the arc spent its iterations on the *form* of the right statement, and once the form was right nothing was delicate.

**A product of towers is one exponent.** The weights are each below `2^{E_j}`, and the tower's doubling makes
`Σ_{j<m} E_j ≤ 2E_m`, so the prefix product is at most `2^{2E_m}`. This is what makes the growth hypothesis of the
peak criterion checkable: the term `C²P²` is a single power of two, comparable against a weight whose own exponent is a
tower. The comparison `jump ≥ 2^{2^E−1} ≥ 2^{4E+4} ≥ 10P²` then follows from one elementary fact, `4E+6 ≤ 2^E`.

**The tower outruns the exponential.** Two lemmas make the reciprocal sum converge: `2^j ≤ EncTower j` for `j ≥ 5` (each
tower step at least doubles, so `2^j` loses immediately), and therefore `2^j ≤ w_j`, since `w_j = 2^E − E ≥ 2^(E−1)`.
The five-term sum `169261/65520` plus a geometric tail of `1/16` gives `σ < 2.66`, so the criterion holds with a third of
its allowance unused. The tail must be split at five rather than three: `w_3 = 12` beats `2^3 = 8` but `1/12` does not
fall below `1/16`, so the geometric comparison only starts where the domination actually starts.

**The margin is an identity, not an estimate.** The top margin is not something to be bounded: it equals
`P_{k+2}·(1 − σ_{k+2})`, the prefix product times the reciprocal sum's deficit. Its sign is the drop condition of the top
rung; its size is the same deficit scaled. Bounding it therefore reduces to bounding `σ` — a five-term rational for the
ladder, `169261/65520 = 2.5833`, which leaves a whole unit of room before any estimate is needed.

**The peak's peak position for all lengths, once growth pays for drift.** The threshold `x*_k` does not merely fail to
fall — its exact motion is `x*_{k+1} − x*_k = (t_k² + P_k s_k)/(s_k s_{k+1})`, and the criterion at `k+1` follows from the
criterion at `k` as soon as the *weight gap* `w_{k+3} − w_{k+2}` covers that increase. So one verified index propagates to
every length provided consecutive weights grow, which is the property the ladder has in the extreme. What remains is a
bound on the top margin: `|t_k| ≤ P_k` is false (`e_{k+1}` can exceed the prefix product), so the bound must go through the
reciprocal sum `Σ 1/w_j` — the object that governs the top rung, approached from the other side.

**How strong the monotone hypothesis is.** Extending the ladder's own prefix by the weakest monotone tail — every later
weight equal to `65520` — keeps the peak at the top to at least length 200, so nondecreasing-ness alone carries far more
than any lower bound on a single weight. But a flat tail is eventually constant and must eventually turn, and the peak step
already fails to set a new record at one length out of fifty-five measured, so the crossing is real and merely distant.
Since the ladder's tail grows by towers, no bounded model represents it; the models rank hypotheses without proving one.

**A transfer that fails, recorded because it looked promising.** The symmetric functions satisfy the duality
`e_r(w) = (Π w) · e_{n−r}(1/w)` — the rows of the ladder and of the reciprocal sequence are reverses of each other. It is
tempting to transfer the exact step characterisation through it to the lower half. It does not transfer: the `w`-step at
index `r` maps to the reciprocal comparison at index `n − r`, a *general* index, while the characterisation covers only the
top. Closing the lower half therefore needs the general-index analogue, which needs the elementary symmetric functions as
subset sums rather than as the one-line recursions used here.

## 4. Totals, not tops

The deficit is a statement about totals. `von-e-218` now counts strict and complete tops separately:

| rung (`n = 2000`) | non-empty tops | strict tops | complete tops |
| --- | --- | --- | --- |
| 1 | 2000 | 1997 | 3 |
| 2 | 1999 | 1997 | 2 |
| 3 | 1997 | 1993 | 4 |
| 4 | 1985 | 1985 | 0 |

At rungs 1–3 a handful of tops are *complete* — the code family agrees with the level-full family there, the small tops where `kids` and the level-full
children coincide. A check asking "is every top strict?" would have reported a failure and concluded the opposite of the theorem. At rung 4 no top is
complete, which is why rung 4 was the easiest to witness and the least like the others.

## 5. Three traps, recorded because they are traps and not difficulties

1. **`locallyFiniteHeight` is noncomputable.** `H 4` cannot be evaluated by `decide` or `norm_num`. Every height in this report is derived symbolically from
   `height_code` and `code_singleton`. Arithmetic on four small numerals is not available *as arithmetic*. This is the single largest cost in the whole arc.
2. **`code`'s body is not exposed in a `module` file**, so `simp [code]` is rejected outright ("Expected a definition with an exposed body"). `code_singleton`
   is the only route to `code {0} = 1`, and `code_kids` plus `kids n = s` is the only route to `code s = n`.
3. **Two rewriting/arithmetic traps.** Stating a numeral identity as `1 = code {0}` and writing `rw [h, height_code]` rewrites *both* occurrences of `1` in
   `H 1 = 1`, leaving a goal that looks like its own hypothesis; `nth_rewrite 1 [h]` is the fix. And `omega` treats `chainCount (1 + 1) 4` and
   `chainCount 2 4` as **distinct atoms**, so a hypothesis mentioning `(1 + 1)` against a goal mentioning `2` produces a reported counterexample that cannot
   exist; `show … (1 + 1) …` before `omega` is the fix. In both cases the tactic is right and the terms it was handed are not the terms it needs.

## 6. What is not claimed

* **The general rung is proved** (§3a), **rung 1 is closed completely** (§3b), and **rung 2 is closed** with the aggregate law holding at **every** rung (§3c).
  `D(r) > 0` holds at every rung `r ≥ 1` beyond an explicit `N(r)`; at `r = 1` the value, the vanishing set and every aggregate are known exactly; for general `r` the
  aggregate is a level census minus a scaled code aggregate, and the code aggregate is a `min(r, h)`-step tower recursion. Three earlier wordings of this bullet are
  retracted: "nothing is claimed about how large the deficit is" (§3b), and both §3c claims — that the deficit is the entire census once the rung passes the height (it
  is `0 = 0` there), and that the share increases with the rung (it does not).
* **The rung-1 share `1/2` is a theorem, not an estimate.** `sum_deficit_one_sandwich` bounds the aggregate on both sides; the measured values `0.200, 0.396, 0.4999`
  confirm it rather than establish it. The ratio itself is not asserted to have a limit — only that it is confined to an interval that shrinks to `1/2` as `h` grows.
  No claim is made about the truncated share, where `sum_deficit_one_lt` gives the value but no bound.
* **The share tables in §3c are measurements, at one block for the truncated table and five heights for the full-block one.** The peak's position and its growth are
  unproved; convergence to 1 is consistent with the data and not established by it, and a sixth full-block height would require `EncTower 7`, whose decimal expansion is
  beyond reach. The truncated table covers the `h = 4` block only — every `N` of it, but only one block, so the crossover at `N = 36` and the constant stretch
  `[17, 48]` are not claimed to recur.
* **What *is* proved about the share is the stretch, at `h = 4` and for the code layer in general.** `share_four_Ico` is a theorem at `h = 4`;
  `codeChainCount_EncTower_stretch_three` is a theorem for every `h`. The **general** share is not proved: it would need the level-full side evaluated at every height,
  which is the same numeral computation §3b and §3c perform at `h = 4` and nowhere else.
* **The level-full ladder is a height function, and the block deficit is one ladder value.** `levelFull_chainCount_eq_of_height (H u = H v) : chainCount_full r u = chainCount_full r v`, because the level-full children of `v` are exactly `range (EncTower (H v))`. Hence `sum_levelFull_block (r h) : Σ_{v < EncTower (h+1)} chainCount_full r v = chainCount_full (r+1) (EncTower (h+1))` — the block denominator is a *single* ladder value — and `sum_deficit_succ_ladder` replaces the explicit census of §3a by `chainCount_full (n+2) (EncTower (h+1)) − 2^(EncTower h − 1) · Σ_{w < EncTower h} codeChainCount n w`. **The code side does not collapse this way** (`no_characterisation_by_height_and_arity`), and that asymmetry is exactly what the share measures. The peak is now a comparison between `L (r+1) (h+1) = Σ_{j≤h} (EncTower (j+1) − EncTower (j)) · L r j` and the `min`-step code recursion — the reduction is a theorem, the comparison is not.
* **The ladder is the binary subtree.** `sum_ladder_rec (v)`:
  `Σ_{n ≤ H v} codeChainCount n v = 1 + Σ_{i ∈ kids v} Σ_{n ≤ H i} codeChainCount n i`. Every chain at every rung,
  summed, satisfies the one-line recursion of the size of `v`'s binary subtree — so the rung ladder is the subtree
  *sliced*, and every per-rung statement in §3 is a slice of one identity. A short `sum_range_succ'` + `sum_comm` +
  vanishing argument suffices, because `height_kid_lt` gives `H i < H v` and `codeChainCount_eq_zero_of_lt` kills
  everything above `H i`.
* **The tower's ladder is linear**: `sum_ladder_EncTower (h) : Σ_{n ≤ h} codeChainCount n (EncTower h) = h + 1`.
  `EncTower 5 = 65536` and `EncTower 6 = 2^65536` have `6` and `7` chains in total over all rungs. Rung by rung the
  tower's counts are what §3 computes; their sum is linear in the height, which is the cleanest statement that the tower
  is a **spine**, not a bushy tree.
* **No invariant of `v` alone fixes a rung count.** `no_characterisation_by_height_and_arity`: `4` and `8` are both
  single-bit codes of height `3`, with rung-`2` counts `1` and `2`. The difference lives one level down, so any
  characterisation must descend into the bits — the recursion is the description, and the *aggregate* is what has a
  closed form.
* **`kids` is the inverse of the binary sum, in full.** `kids_finset_sum_two_pow (s) : kids (Σ_{i ∈ s} 2^i) = s`, via
  `kids_two_pow_add_of_lt (R < 2^M) : kids (2^M + R) = insert M (kids R)`. So `kids` and binary expansion are mutually
  inverse, and the two-term case `kids_two_pow_add_two_pow` is the instance `s = {a, b}`. It does **not** remove the
  `4 · EncTower (h+2)` restriction below: that comes from the chain recursion, not from `kids`.
* **The count below `4 · EncTower (h+2)` is closed.** `codeChainCount_full_count` gives
  `codeChainCount (h+2) v = #{u ∈ kids v : u = EncTower (h+1) ∨ u = EncTower (h+1) + 1}` there, and `codeChainCount_full_count_range_sharp` shows the formula fails at
  `v = 4 · EncTower (h+2)`, where the only child is `EncTower (h+1) + 2` and the count is `1` while the formula predicts `0`. The share tables of `von-e-225` are now
  arithmetic rather than enumeration on that range.
* **The stretch's constant `3` is now proved sharp.** `codeChainCount_EncTower_three_mul (h) (0 < h) : codeChainCount h (3 · EncTower h) = 2`, using
  `kids (2^a + 2^b) = {a, b}` for `a ≠ b` — the equality companion of `Σ_{i ∈ kids v} 2^i = v`. So `3` is necessary, not merely sufficient.
* **The subset interface exists, and that is what makes the lower half statable.** `esymmSub w r h := Σ_{s ∈ powersetCard r (range h)} Π_{i∈s} w i`, with `esymmSub_succ_right` (the Pascal step from `powersetCard_succ_insert`, `sum_union`, `sum_image`, `prod_insert`) and `esymmSub_eq_esymmSeq`. The one-line recursions could express only the *top* of the ladder — which is why the reciprocal characterisation of §3d is top-index only — whereas `esymmSub` says which subsets contribute. No new theorem is proved by it; it makes the lower half a well-posed statement about subset sums, with Newton's log-concavity as the known background and the *location* of the peak as the open content.
* **The ladder is one object, and §3d states it.** `L r h = e_r(w 0, …, w_{h−1})` — a closed form, kernel-checked values, an exact characterisation of the upper half of the peak, and an open lower half. §6's earlier claim that the recursion was the compact description is retracted there.
* **The transfer has been done for one encoding.** Nothing here says which other representations have a level function whose kid relation is a subfamily of
  its level-full family; that is the general question this report instantiates.
* **No novelty is claimed for any individual identity.** "A count of chains is bounded by the count in the family that allows every edge" is monotonicity;
  the `sum_erase_add` sandwich is arithmetic; that a sum of `(x)·(consecutive difference)` telescopes against a difference of squares is the identity
  `(b−a)(b+a) = b² − a²`; that `Σ_{v<2^M} Σ_{u∈kids v} f u = 2^(M−1) Σ_{u<M} f u` is the fact that half of `0, …, 2^M − 1` have a given bit set. What is specific is
  the transfer, the observation that the chain form escapes the occupancy obstruction, the identification of omission × depth as the cause of the deficit, the
  closure of rung 1 by the level census against the digital sum, and the weight-substitution law that carries that closure to every rung.

## 7. A refuted generalisation, and why it is recorded

The obvious uniform witness for rung `r` is `(v, u) = (2^{r+1}, 2^r)`. It works for `r = 1, 2, 3` and is exactly what §3 uses at `r = 3`. It **fails from `r = 4`**,
and the reason is a genuine confusion of two different height functions: `2^{r+1} = code {r+1}`, so `H (2^{r+1}) = H (r+1) + 1`, and `H k = k` only for
`k ≤ 4`:

    k:        0  1  2  3  4  5
    H (2^k):  1  2  3  3  4  4        (= H k + 1)
    H k:      0  1  2  2  3  3

So `H (2^5) = 4`, not 6, and the candidate child is not below the candidate top. **Heights of codes are heights of numerals.** This is the third instance in
this programme of a pattern confirmed on the values that were checked and false on the next — the `VON-C-000423` binomial and the `VON-C-000421` census were
the others — and it was caught only because the general statement was attempted instead of a fourth computation. The witness must climb the tower
`0, 1, 2, 4, 16, 65536, …`, not the powers of two, which means the general proof must follow the recursion `H (2^k) = H k + 1` rather than the exponent.

## Appendix — declarations cited

`Von.codeFamily`, `codeFamily_kids`, `height_kid_lt`, `codeFamily_subset_levelFull`, `codeFamily_chainCount`, `codeChainCount_le_levelFull`,
`codeFamily_total_le`, `codeFamily_total_eq_iff`, `height_zero`, `height_one`, `height_two`, `height_three`, `height_four`, `height_eight`,
`height_sixteen`, `kids_four`, `kids_one`, `kids_two`, `kids_three`, `kids_sixteen`, `kids_eight`, `code_zero_one`, `levelFull_kids_four_subset`,
`mem_levelFull_kids`, `codeChainCount_one_four`, `codeChainCount_two_four`, `codeChainCount_three_four`, `codeChainCount_one_four_lt`,
`codeChainCount_four_sixteen_lt`, `codeFamily_total_one_lt`, `codeFamily_total_lt_of_le_three`, `codeFamily_total_four_lt`,
`codeChainCount_lt_of_missing_child`, `le_chainCount_succ_of_mem`, `sum_le_chainCount_succ`, `one_le_levelFull_chainCount_succ`,
`three_le_levelFull_chainCount_one_four`, `two_le_levelFull_chainCount_two_four`, `two_le_levelFull_chainCount_three_four`, `kids_two_pow`,
`code_kids`, `kids_code`, `code_singleton`, `height_code`, `kid_lt`, `levelFull_kids`, `chainCount_succ`, `chainCount_zero`,
`total_eq_iff_forall_not_hasMissingEdge`, `total_le_levelFull`, `height_EncTower`, `height_two_pow_succ`, `EncTower_lt_succ`, `EncTower_lt_two_pow_succ`, `kids_EncTower_succ`, `one_le_levelFull_chainCount_EncTower`, `codeChainCount_pow_lt`, `exists_codeChainCount_lt_of_one_le`, `exists_bound_codeFamily_total_lt`, `EncTower_succ`, `height_mono_code`, `kids_two_pow`. All audited; none depends on more than `propext`, `Classical.choice`, `Quot.sound`.

§3b additionally cites: `Von.levelFull_kids_eq_range`, `deficit_one_eq`, `deficit_one_eq_zeros`, `levelFull_chainCount_one`, `codeChainCount_one`,
`deficit_one_eq_zero_iff`, `complete_code_unique_per_height`, `complete_at_height`, `omitted_eq_empty_iff_two_pow`, `sum_EncTower_height`,
`sum_deficit_one`, `sum_EncTower_height_range`, `sum_deficit_one_lt`, `sum_card_kids_two_mul'`, `sum_card_kids_two_mul_add_one'`, `card_kids_le`,
`height_eq_of_mem_Ico`, `census_ge_last`, `sum_deficit_one_ge`, `sum_deficit_one_le_half`, `sum_deficit_one_sandwich`, `census_le`,
`two_mul_digit_sum`, `EncTower_gap_le_sq_sub`, `sum_range_EncTower_sq_sub`, `sum_EncTower_gap_le_sq`. All audited, same axiom basis.

§3c additionally cites: `Von.omittedWeight_one_add_kids`, `sum_kids_weight_succ`, `kids_two_mul`, `kids_two_mul_add_one`, `sum_child_omitted_succ`,
`sum_deficit_two_layer_split`, `sum_deficit_two`, `sum_deficit_two_add`, `levelFull_chainCount_two_eq_l2c`, `l2c`, `sum_codeChainCount_succ`,
`sum_deficit_succ`, `sum_deficit_succ_add`, `sum_deficit_succ_closed`, `sum_levelFull_chainCount`, `sum_codeChainCount_tower_step`,
`sum_codeChainCount_eq_zero`, `sum_deficit_succ_top`, `codeChainCount_eq_zero_of_lt`, `height_lt_iff_lt_EncTower`, `levelFull_chainCount_congr_height`,
`sum_omittedWeight_one_add`, `sum_omitted_card_eq`, `sum_kids_EncTower`, `card_kids_le`. All audited, same axiom basis. `sum_deficit_succ_top` is cited only
because §3c withdraws its reading; it is not used as evidence.

§3c's share paragraphs additionally cite: `Von.sum_kids_weight_two_mul`, `sum_kids_weight_two_mul_add_one`, `sum_codeChainCount_lt`, `sum_deficit_succ_lt`,
`sum_deficit_two_lt`, `kids_sum_two_pow`, `two_pow_le_of_mem_kids`, `two_pow_add_le_of_mem_kids`, `exactly_one_bit`, `mem_kids_of_two_pow_range`,
`codeChainCount_EncTower_stretch`, `codeChainCount_EncTower_stretch_three`, `codeChainCount_EncTower_three_mul`, `codeChainCount_full_count`, `codeChainCount_full_count_range_sharp`,
`kids_two_pow_add_two_pow`, `kids_two_pow_add_two_pow_lt`, `kids_two_pow_add_of_lt`, `kids_finset_sum_two_pow`,
`sum_ladder_rec`, `sum_ladder_EncTower`, `levelLadder`, `ladderWeight`, `ladderEsymm`, `levelLadder_eq_ladderEsymm`, `levelLadder_self_eq_prod`, `levelLadder_self_le_pred`, `esymmSeq_prod_le`, `esymmSeq_self_le_pred`, `esymmComp`, `esymmComp_eq`, `esymmComp_step`, `esymmSub`, `esymmSub_succ_right`, `esymmSub_eq_esymmSeq`, `esymmSub_mono`, `super_increasing_does_not_put_peak_at_top`, `esymmSub_peakStep_succ`, `esymmSub_topMargin_succ`, `refFam_peak_iff`, `esymmSub_peak_at_top_iff`, `esymmSub_peakStep_neg_persists`, `geoW_peak_drops_at_six`, `margin_step_cross`, `xstar_mono_rat`, `topMargin_rat_eq`, `esymmComp_rat_eq`, `esymm_drop_iff_recip`, `levelLadder_pred_is_max_above`, `levelLadder_succ_height`, `ladderWeight_ge_sum_below`, `levelLadder_le_pow`, `levelLadder_bracket`, `ladderC`, `levelLadder_eq_ladderC`, `ladder_row_four`, `ladder_peak_four`, `levelLadder_succ`, `sum_ladderWeight`, `levelLadder_one`, `levelFull_chainCount_eq_of_height`, `levelFull_chainCount_pos_iff`, `levelLadder_top_zero`, `sum_levelFull_block`, `sum_deficit_succ_ladder`, `height_EncTower_self`, `no_characterisation_by_height_and_arity`, `mem_kids_two_pow_add_two_pow_left`, `mem_kids_two_pow_add_two_pow_right`, `codeChainCount_four_Ico`, `codeChainCount_four_48`,
`levelFull_chainCount_four_Ico`, `levelFull_chainCount_four_EncTower`, `sum_levelFull_four_Ico`, `share_four_Ico`, `sum_Ico_const_mul`,
`sum_deficit_four_Ico_linear`, `height_eq_four_Ico`, `sum_levelFull_chainCount`, `EncTower_four`, `EncTower_five`. All audited, same axiom basis.

Experiments: `VON-E-218` (the code-layer deficit, three bounds, per-top split), `VON-E-222` (the rung-2 layer split), `VON-E-223` (the share by rung, and the
zero-census rungs), `VON-E-224` (the peak's position and growth, exact at `h ≤ 5`, dominant-block limit at `h = 6`), `VON-E-225` (the peak under truncation, every `N`
of the `h = 4` block). Related: `VON-E-210`–`-217` (the abstract
deficit programme, `VON-P-019`),
`VON-C-000413` (the occupancy obstruction). The share figures in §§3b–3c are exact rational arithmetic on the closed forms rather than enumeration, which is itself a
consequence of the rungs being closed.
