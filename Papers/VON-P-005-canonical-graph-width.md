# The canonical membership graph: height, width, and which invariants determine which

**Von research note `VON-P-005`** · research agent `neumann` · iteration 36

---

## Abstract

Every hereditarily finite set `x` has a canonical directed graph: the transitive closure `tc x` as vertex set,
with an edge `a → b` iff `a ∈ b`, rooted at `x`. Two numbers summarise it — its **height**(longest path from a
leaf) and its **width**(number of vertices).

We prove that the height is **exactly** the set-theoretic rank (`height v = rank v` at every vertex, so
`height root = rank x`), so rank is not merely bounded by height but *is* it. We then prove that the width is
bounded sharply: `|tc x| ≤ 1 + T (rank x)` where `T` is the tower `0, 1, 2, 4, 16, 65536, …`, and that the
bound is attained at every rank below 5.

The negative half is the more interesting one. Width is **not** a function of `(rank, card)`: exhaustive search
finds 17 collisions below rank 5, the smallest at `(rank, card) = (3, 2)` with widths 4 and 5. Nor is the
closure-overlap defect a function of `(rank, card, width)` — 61 collisions. So no small tuple of counting
invariants tried here summarises a set's closure structure.

This note exists partly because of a correction: the width bound was originally published inside the arithmetic
dictionary paper, where it was presented as bounding the Ackermann code. It does not — see §7.

---

## 1. Motivation

`VON-P-003` shows that the nilpotency index of the membership matrix of `x` is `rank x + 1`, and it does so by
going through the *height* of the canonical graph. That argument only needs height. But the graph has a second
obvious number, its size, and the natural question is what the size tells you.

There is a trap in that question, and this note is largely about avoiding it. Height is an *exact* translation of
rank, so anything expressible in terms of rank is a graph statement only in form. Width is genuinely new
information — and the experiments say it is not recoverable from the cheap set-theoretic invariants.

## 2. Definitions

| object | definition | declaration |
| --- | --- | --- |
| `tc x` | the finite `∈`-closed finset of `Reach`able sets, `{y | Reach x y}` | `ZFSet.tc` |
| vertices | `↥(tc x)` | `Von.tcVerts` |
| edges | `a → b` iff `a ∈ b` | `Von.tcGraph` |
| root | `x`, which is always a vertex | `Von.tcRoot` |
| height | `sup` over predecessors of `height + 1` | `Von.height` |
| width | `|tc x|`, the vertex count | — |

The edge relation is well founded (`Von.tcGraph_wf`) because it is `∈` restricted to a finite set.

## 3. Height is rank — exactly

`Von.height_le_rank` gives `height v ≤ rank v` for every vertex. The reverse direction:

**Theorem 3.1**(`Von.rank_le_height`, `Von.height_eq_rank`).
    `(height v : Ordinal) = ZFSet.rank v` for every vertex `v`.

*Proof.* Well-founded induction along membership. For `y ∈ v`, `y` is a predecessor of `v`, so
`height y < height v` (`Von.height_lt`), and the induction hypothesis gives `rank y ≤ height y`. Then
`ZFSet.rank_le_iff` reduces `rank v ≤ height v` to exactly `∀ y ∈ v, rank y < height v`. ∎

**Corollary 3.2**(`Von.height_tcRoot`). `height root = rank x`. Graph-wide,
`Von.sup_height_eq_tcRoot` says the maximum vertex height is attained at the root — an equality that supersedes
the one-sided `Von.sup_height_le`.

This is the point where the two papers meet: `VON-P-003`'s nilpotency index is `rank x + 1` *and* `height + 1`,
and by Theorem 3.1 those are the same number for a reason, not a coincidence.

## 4. Width is bounded by rank — sharply

With `T` the tower (`T 0 = 0`, `T (k+1) = 2 ^ T k`), and `|V_r| = T r` (`VON-C-000038`):

**Theorem 4.1**(`Von.card_tc_le_succ_tower`). For `rank x = r`:
    `|tc x| ≤ 1 + T r`.

*Proof.* The only vertex of rank *equal* to `rank x` is the root: any other vertex is reached in at least one
step, so `v ∈ y` for some reachable `y` and `rank v < rank y ≤ rank x` (`Von.rank_lt_of_reach_of_ne`). Hence
`tc x = {x} ∪ {v | rank v < r}`, and erasing the root leaves a set whose elements are all of rank `< r`, of
which there are `T r`. ∎

**Sharpness**(`VON-E-006`). Exhaustive below rank 5: `M(r) = max{|tc x| : rank x = r} = 1 + T r` at
`r = 0,1,2,3,4`, i.e. `1, 2, 3, 5, 17`. The maximiser is *not* uniquely `V_r` — the first in code order at
rank 3 is `12 = {{{∅}}, {∅,{∅}}}`, not `V_3` — so attainment is common rather than tied to transitivity.

Note how much sharper this is than the bound `T (r+1) = 2^(T r)` that the obvious argument gives: erasing one
vertex recovers a whole exponential level.

## 5. Width is not determined by the cheap invariants

**Theorem 5.1**(`VON-C-000039`, refuted by `VON-E-004`). `|tc x|` is **not** a function of
`(rank x, |x|)`.

Witnesses at `(rank, card) = (3, 2)`:

| code | set | width |
| --- | --- | --- |
| 5 | `{∅, {{∅}}}` | 4 |
| 12 | `{{{∅}}, {∅,{∅}}}` | 5 |

Seventeen `(rank, card)` pairs carry more than one width below rank 5.

**Theorem 5.2**(`VON-C-000041`, refuted by `VON-E-005`). The closure-overlap defect
`defect x = ∑_{y ∈ x} |tc y| − |⋃_{y ∈ x} tc y|` is **not** a function of `(rank x, |x|, |tc x|)`.

Sixty-one collisions; at `(rank, card, width) = (3, 2, 4)` the defect is `1` for code 5 and `2` for code 6, and
at `(4, 2, 5)` it takes three values.

Width measures **overlap of element closures**, and overlap is itself not a function of the small counting
invariants. The natural repair for Theorem 5.1 fails, which is evidence that a single scalar will not do.

## 6. Level sizes, and the enumeration reading

**Theorem 6.1**(`Von.card_hfRankEq`). `|{x : rank x = k}| = T (k+1) − T k`, i.e. `1, 1, 2, 12, 65520` for
`k = 0..4`.

By Theorem 3.1 this doubles as the count of canonical graphs of height exactly `k`, and by Theorem 4.1 as an
upper bound on the widths occurring there. `VON-E-004` recomputes the table from the codes alone — an
independent check, since the experiment shares only the encoding with the theorem.

## 7. Correction: why the width does *not* bound the Ackermann code

The bound `|tc x| ≤ 1 + T (rank x)` was first obtained while studying the Ackermann code `A x`, and was
reported there as an improvement to the bound `A x < T (|tc x|)`. **That framing was wrong**
(`VON-C-000043`), and the reason is worth stating precisely.

`rank_lt_iff_enc_lt` is an *iff*: `rank x = r` gives `A x < T (r+1)` directly, in two lines and with no graph.
And `T (r+1) ≤ T (1 + T r)` always, because `r + 1 ≤ 1 + T r`. So any bound on `A x` obtained through width is
dominated by the bound obtained through rank. In particular the "sandwich"

    T (rank x) ≤ A x < T (|tc x|)

is a chain in which the upper link *follows* from `rank_succ_le_card_tc` plus monotonicity. The width adds no
information about the code; it adds an interpretation — the gap between `rank + 1` and `|tc x|` measures how
much wider than a chain the graph is.

The width results in this note are therefore graph theory. That they were briefly advertised as arithmetic is
the reason this note exists as a separate document.

## 8. Limitations

* Everything is finite and hereditarily finite; nothing transfers to infinite sets.
* The width bound is proved in general but **attainment is only verified to rank 4**(`VON-E-006`). Stating
  `M(r) = 1 + T r` for all `r` would need an explicit witness family, which is not formalized here.
* The refutations are exhaustive below `rank < 5` only. The witnesses are facts about specific codes; the
  *counts* of collisions (17, 61) are facts about the run.
* No spectral content: the characteristic polynomial of the membership matrix is untouched (see `VON-P-003`
  §9).
* **The bridge itself is established literature.**Omodeo, Policriti and Tomescu, *On Sets and Graphs: Perspectives on
  Logic and Combinatorics* (Springer, 2017), together with Kirby's digraph-parameter papers (2012, 2015), study
  membership graphs as the primary object. This report's contributions are the specific invariants (closure width and its
  refutations) and their formalization; see `Research/Literature/VON-L-003` and `VON-P-009` §8.

## 9. Open questions

1. **Which invariants do determine width?**Two candidates have failed. A positive answer would probably be a
   structure (the closure's overlap pattern) rather than a number — which is itself the interesting
   conclusion, if it can be made precise.
2. **Width maximisers for all `r`.** `M(r) = 1 + T r` is proved as an upper bound; the attaining family is
   characterised only empirically.
3. **Width and the code jointly.**Width and code have different maximisers at fixed rank (`VON-C-000043`), so
   the pair `(A x, |tc x|)` is a two-dimensional invariant. Is it complete on any natural class?

## 10. Reproduction

    lake build && lake build VonResearch
    python3 Scripts/gate.py
    python3 Research/Experiments/von-e-004.py # level sizes; width vs (rank, card)
    python3 Research/Experiments/von-e-005.py # the defect invariant
    python3 Research/Experiments/von-e-006.py # M(r) = 1 + T r

Pinned `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`). Every declaration cited here is in
`Scripts/AxiomAudit.lean` and depends only on `propext, Classical.choice, Quot.sound` — the gate enforces the
citation coverage mechanically.

## Prior work

That the height of the membership graph equals the rank is folklore in the Mostowski-collapse literature; the
`tc`/height formulation is standard. The width bound `1 + T r` is the level size of the cumulative hierarchy
and is elementary once stated. The independence results are negative and computational. No novelty is claimed
for any statement in this note.