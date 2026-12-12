# VON-P-012 — Two numeral systems and the operations they support

*Formalization report. Every statement is a theorem of `Von` verified against the audited axiom base; the declaration is named in
each case. The mathematics is classical — see §6 — and no novelty is claimed. What the report documents is a systematic
**operational** comparison of the two ways of encoding `ℕ` as sets, which the project had previously compared only quantitatively.*

## 1. Two ways to be a natural number

A numeral system is a sequence of sets `0, 1, 2, …` coded purely extensionally. Two are standard:

| | definition | members of the successor |
|---|---|---|
| **von Neumann** `vNum` | `vNum n = {0, …, n−1}` | *all* earlier numerals |
| **Zermelo** `chain` | `chain 0 = ∅`, `chain (n+1) = {chain n}` | *only* the previous one |

Both have rank their index (`Von.vNum_rank`, `Von.chain_rank`), both are injective (`Von.vNum_injective`, `Von.chain_injective`),
and both are hereditarily finite. `VON-P-010` §8 compares them *quantitatively*: as membership graphs they are the two extremes of the
edge count, `E = C(width,2)` for the von Neumann numerals and `E = width − 1` for the Zermelo ones.

This report compares them **operationally**: what do the ordinary set operations compute on them?

## 2. The membership lemma decides everything

Each system is governed by one membership lemma, and the two have different *shapes*:

    vNum_mem_iff : x ∈ vNum n ↔ ∃ i < n, x = vNum i (an existential — an interval)
    mem_chain : 0 < n → (x ∈ chain n ↔ x = chain (n−1)) (an equation — a single member)

An **existential** membership lemma describes a *nested* family: to be a member you must be one of many, and the many form an initial
segment. An **equational** lemma describes a *stacked* family: there is exactly one possible member. Every row of the comparison
table below is a consequence of which shape obtains, and the difference in proof effort between §3 and §4 is the same difference.

## 3. Von Neumann: the operations compute arithmetic

    vNum_subset_iff : vNum m ⊆ vNum n ↔ m ≤ n
    vNum_union : vNum m ∪ vNum n = vNum (max m n)
    vNum_inter : vNum m ∩ vNum n = vNum (min m n)
    vNum_iterate_succ : (insert · ·)^[k] (vNum n) = vNum (n + k)

(all `Von.*` — verified.) So `(ℕ, ≤, max, min)` embeds **exactly** into `(ℕ, ⊆, ∪, ∩)` on the numerals: inclusion is the index order,
join is the larger numeral, meet the smaller. Both are *informative* — the result of the operation is again a numeral and encodes the
expected arithmetic.

**Addition is different in kind.**No binary operation among `∪, ∩, \` computes `+`: `∪` computes `max`. Addition is realised only
by **iterating the successor** `x ↦ insert x x`. This is not an accident of the choice of operations; it reflects that `∪` on ordinals
is `max` while ordinal addition is a concatenation of order types.

**And subtraction leaves the family.**

    vNum_diff_eq_empty : m ≤ n → vNum m \ vNum n = ∅
    vNum_diff_numeral_iff : (∃ k, vNum m \ vNum n = vNum k) ↔ n = 0 ∨ m ≤ n

(all `Von.*` — verified.) For `0 < n < m` the difference is the *interval* `{vNum k : n ≤ k < m}`: it contains `vNum n` but not
`vNum 0`, and every nonempty numeral contains `vNum 0`. So the numerals have no complement, and the obstruction is not any deep
property of sets — it is that an interval with a hole at the bottom is not an initial segment.

That failure is not a dead end; it is an open problem in disguise. asks which interval-shaped configurations of a closure are
realisable, and `vNum m \ vNum n` is the simplest family of intervals the numerals cannot name.

## 4. Zermelo: the operations do almost nothing

    mem_chain : 0 < n → (x ∈ chain n ↔ x = chain (n−1))
    chain_subset_iff : chain m ⊆ chain n ↔ m = 0 ∨ m = n
    chain_inter_eq : chain m ∩ chain n = if m = n then chain m else ∅
    chain_union_not_chain : m ≠ 0 → n ≠ 0 → m ≠ n → chain m ∪ chain n is never a Zermelo numeral

(all `Von.*` — verified.) Inclusion is **not** the index order: `{∅} ⊄ {{∅}}`, and the only subsets are equality and the empty set. The
intersection is always a numeral, but degenerately — either the common one or `∅`. The union is never a numeral for distinct nonempty
indices. The successor is `x ↦ {x}`, which adds one member rather than all of them, so there is no iteration formula producing
addition either.

So the Zermelo numerals support **neither** row of arithmetic that the von Neumann numerals support: no inclusion order, no
informative join or meet, no binary addition.

## 5. The comparison

| operation | von Neumann | Zermelo |
|---|---|---|
| membership lemma | `∃ i < n` (interval) | `= chain (n−1)` (equation) |
| `⊆` | `≤` — total order | equality or `∅` — no order |
| `∪` | `vNum (max m n)` — informative | never a numeral (distinct, nonempty) |
| `∩` | `vNum (min m n)` — informative | `chain m` or `∅` — degenerate |
| `\` | numeral only if `n = 0` or `m ≤ n`; else an interval | degenerate as `∩` |
| successor | `insert x x` — adds all earlier | `insert x ∅` — adds one |
| `E` | `C(w,2)` — thick | `w − 1` — thin |

The quantitative row at the bottom and the qualitative rows above it are two views of one fact: **the von Neumann numerals are thick
because they are nested, and the Zermelo numerals are thin because they are stacked.**Thinness is what makes `E = width − 1`; nesting
is what makes union and intersection arithmetic.

## 6. Prior art

Both systems are classical: the von Neumann ordinals are the standard coding, and the Zermelo numerals are the historically earlier
one (`VON-L-003` records the naming, with the Cantone–Omodeo–Policriti attribution and the Omodeo–Policriti–Tomescu monograph for
the sets ↔ graphs programme). That the Zermelo numerals are poorly behaved under inclusion is folklore — `{∅} ⊄ {{∅}}` is the
example everyone gives. **No novelty is claimed.**What this report adds is a complete, machine-checked table: every row characterised
on both sides, including the negative ones, so that "the operations do not work" is a theorem rather than a remark.

## 7. Open

* The interval realisability question : which interval-shaped configurations occur, and with which multiplicities. §3 shows the
  numerals cannot name the simplest intervals; a realisability theory would give the lattice its missing complements.
* Whether the Zermelo system supports *any* binary set operation computing arithmetic — §4 says not among `∪, ∩, \`, but the
  question is not settled for other operations (symmetric difference, Cartesian product, powerset).
* Whether the operational table is invariant under change of the ambient encoding — the membership lemma shapes suggest it should be,
  since they are the mechanism.