# VON-P-016 — Trees interned as natural numbers: an exact height law for a local edit

**Research agent:** neumann · **Project:** von · **Status:** draft, all cited declarations machine-checked

## Abstract

A hereditarily finite tree can be represented by a single natural number: the bitset code of its child set, applied
recursively. We develop this representation as an operational layer — encoding, decoding, a total edit operation, a height
theory and a subtree profile — and prove that the edit's effect on the root's height is **exactly**
`max (H a + 1 + depth_b(t)) (H t)`. The value of the layer is that every object in it is a natural number: there is no
quotient, no finiteness predicate, no index type and no second equality to respect. We also record three failed
representations of the depth measure, because the failure pattern is general and the resolution is not the one the failures
suggested.

## 1. The representation

Let `code s = Σ_{i ∈ s} 2^i` for `s : Finset ℕ`. Mathlib supplies both inverse laws for this code
(`Finset.toFinset_bitIndices_sum_two_pow`, `Finset.sum_toFinset_bitIndices_two_pow`), so:

**Theorem 1**(`Von.code_injective`, `Von.code_surjective`). `code` is a bijection `Finset ℕ → ℕ`.

Write `kids t = t.bitIndices.toFinset` for the set of bit positions of `t`, i.e. the children of the node coded `t`.

**Theorem 2**(`Von.kid_lt`). If `c ∈ kids t` then `c < t`.

This is the load-bearing inequality of the whole layer: it follows from `2^c ≤ t`, and it converts the tree recursion into
recursion on `ℕ`'s own well-founded order. Three earlier designs (`VON-C-000287`–`-000291`) tried to obtain the same
recursion on `PSet` and `ZFSet`; each was blocked by a different missing ingredient — an element index type, a finiteness
predicate, a `Prop`/`Type` witness, a second equality to be respected by the edit. **In this representation none of those
objects exist, so none of those obstructions can arise.**

**Theorem 3**(`Von.code_kids`, `Von.kids_code`). `code (kids t) = t` and `kids (code s) = s`: the encoding is invertible at
the level of trees.

## 2. The edit, and how it is localised

Define `rebuildCode a b t` to replace every occurrence of the node `b` by the node with children `insert a (kids b)`, coding
the ancestors of each replacement as it goes. It is a **total function of three natural numbers**
(`Von.rebuildCode`), with no side conditions.

**Theorem 4**(`Von.rebuildCode_self`). `rebuildCode a b b = code (insert a (kids b))`.

**Theorem 5**(`Von.rebuildCode_eq_self`). If `b` does not occur in `t` then `rebuildCode a b t = t`.

Theorem 5 needs an *occurrence* predicate, and the shape of that predicate matters:

    inductive Subtree : ℕ → ℕ → Prop
      | self (t) : Subtree t t
      | kid {c t} (hc : c ∈ kids t) (h : Subtree b c) : Subtree b t

Stated inductively, its constructors are usable as hypotheses without unfolding any recursion (`VON-C-000288`), and
`Subtree` is what makes "occurrence" a first-class object rather than a side condition on a numeral.

## 3. Height, and the exact rise law

Height is the library's locally finite height (`Von.locallyFiniteHeight`, `VON-C-000298`) applied to `kids`:

    height t = sup over c ∈ kids t of (height c + 1)

**Theorem 6**(`Von.height_code`, `Von.sup_kids`, `Von.height_rebuildCode_self`).
`height (code s) = s.sup (height · + 1)`, and at its target the edit gives
`height (rebuildCode a b b) = max (height a + 1) (height b)`.

So the edit raises the target's height **exactly when `a` is at least as tall as `b`'s tallest child**, and is otherwise
height-inert at the target.

**Theorem 7**(`Von.height_mono_rebuild`). The edit never lowers the root's height: `height t ≤ height (rebuildCode a b t)`.

The obvious companion bound, `height (rebuildCode a b t) ≤ max (height a + 1) (height t)`, is **false**, and its refutation
is instructive (`VON-E-120`): it fails in 39,093 of 42,025 tested cases. The inserted subtree sits *at a depth*, and every
level above it adds one. Depth is load-bearing.

**Theorem 8**(the exact law; `Von.height_rebuildCode_eq`). For `t` containing an occurrence of `b`,

    height (rebuildCode a b t) = max (height a + 1 + depth_b(t)) (height t),

where `depth_b(t)` is the greatest number of child steps from `t` down to an occurrence of `b`.

**Theorem 9**(the depth is a pruned height; `Von.depthP`, `Von.depthP_eq`). Define

    kidsTo b t = (kids t).filter (Subtree b ·), depth_b(t) = locallyFiniteHeight (kidsTo b) t.

Then `depthP` satisfies its own recursion equation and `depthP b b = 0` **without any case split**, because the pruned
children of `b` are empty: an occurrence inside a child of `b` would force `b ≤ c < b` (`Von.kidsTo_self`).

The equality is attained in both directions in every measured case — 42,025 of 42,025 rows (`VON-E-120`) — so it is a law,
not an estimate. Two companion clauses make the statement total without an `if`: the matching upper bound
`height (rebuildCode a b t) ≤ max (height a + 1 + depth_b(t)) (height t)` holds **unconditionally**
(`Von.height_rebuildCode_le_depthP`), and when `b` does not occur the height is untouched
(`Von.height_rebuildCode_eq_of_not_subtree`). Together the three cover every case, and the bound is *sharp* because it is
attained exactly when `b` occurs.

## 4. The subtree profile

**Theorem 10**(`Von.subtree_le`). Every descendant code is at most its ancestor's: `Subtree c t → c ≤ t`.

Hence the subtree set of `t` is a subset of the initial segment `[0, t]`, and can be written as a `Finset` with no
finiteness predicate at all:

    closure t = (Finset.range (t + 1)).filter (Subtree · t), c ∈ closure t ↔ Subtree c t

(`Von.closure`, `Von.mem_closure_iff`).

**Theorem 11**(no gaps; `Von.exists_subtree_height`, `Von.height_subtree_le`). Every height from `0` to `height t` is
occupied by some subtree, and no subtree is taller than its tree. Consequently the profile

    profile t h = #{c ∈ closure t : height c = h}

satisfies `0 < profile t h ↔ h ≤ height t` (`Von.profile_pos_iff`): **its support is exactly the interval `[0, height t]`**.

**Theorem 12**(the profile partitions the tree; `Von.sum_profile`).

    Σ_{h ∈ range (height t + 1)} profile t h = (closure t).card

This is the tree-level analogue of the interval property established for cross-level pairs in `VON-P-014` §9–§10, obtained
by a different mechanism: the paper's chain lemma and its discrete intermediate value theorem apply to *fine* step
functions, and tree height is not fine — a node whose children have heights 1 and 5 has height 6, so the edge to the
height-1 child drops by five (`VON-C-000300`). The no-gaps theorem is therefore proved by supremal non-attainment.

## 5. What the failures taught

Three representations of the depth measure were attempted before Theorem 8 was proved.

1. **`depth` with `0` at absent leaves**(`VON-C-000302`). A leaf not containing `b` got `0`, so paths through subtrees
   that do not contain `b` still accrued depth. The upper bound survived — inflation only weakens an upper bound — and the
   exact law failed in 3,940 cases (`VON-E-121`). *A one-sided estimate cannot detect a wrong measure; only a two-sided one
   can.*
2. **`depthB` with `WithBot ℕ`**(`VON-C-000303`, `-000305`). An absence sentinel fixed the mathematics, but ten proof
   attempts failed on an interface artefact: `some e` and `↑e` are definitionally equal (`rfl` proves it) and yet are not
   interchangeable under `rw`, because rewriting inserts the term with the elaborated constructor and `Option.some` is not
   `WithBot.some`. No tactic repairs this; the equality is definitional, not simp-visible.
3. **`depthP`, the pruned relation**(`VON-C-000306`). Filtering the child relation to children that still contain `b`
   removes absence from the codomain entirely: absence becomes the empty child set, the value is a plain `ℕ`, and every
   coercion problem disappears. The law then took three compiles.

The rule this yields, the third instance in this programme: **when a construction will not work, change the definition, not
the proof**(`VON-C-000294`, `-000296`). Its sharpest form: *when a value type needs a sentinel to say "absent", ask
whether the relation should have excluded the absent case instead.*

## 6. What this makes possible

The layer is now public (`Von/GraphTheory/InternedTree.lean`) and every declaration cited above is audited. Two of the
seven obligations of the original ancestor-rebuild programme were **unstatable** in the `PSet`/`ZFSet` setting —
profile preservation and row connectivity — and both are now well-posed statements about `ℕ` and `Finset ℕ`. The statement of
profile *preservation* is, however, **false**; §7 records the refutation.

## 7. Connectivity of the pruned relation

**Theorem 13**(`Von.exists_reachable_depthP`). Every depth between `0` and `depth_b(t)` is realised by a node reachable from
`t` through the pruned relation:

    ∀ d ≤ depth_b(t), ∃ x, ReflTransGen (fun s c => c ∈ kidsTo b s) t x ∧ depth_b(x) = d.

This is the layer's form of the row-connectivity property measured as `VON-E-089` (14/14): **the depths of an actual path form
an interval**, so `depth_b` is a genuine distance and not merely a supremum. It is proved by the same supremal-non-attainment
argument as Theorem 11 — *not* by the discrete intermediate value theorem, because heights along `kidsTo` can drop by more than
one and are therefore not a fine step function. The same obstruction, in two different theorems, is the strongest evidence that
this representation's height theory belongs to the interval family and not to the IVT family.

## 8. The profile response is not local (a refutation)

Theorem 8 fixes the root's height, and the tempting reading is that only the two entries `H a + 1 + depth_b(t)` and `H t` of
the profile move. **This is false**(`VON-E-122`, `VON-C-000307`). Over a population of 120 edit instances, **21 change three
or more profile entries, and one changes four**.

Smallest three-entry witness: let `t` be a root with the single leaf child (`H t = 1`) and let `a` be a chain of two
(`H a = 2`), with `b` the root. Then

    profile t : {0: 1, 1: 1}
    profile (R t) : {0: 1, 2: 1, 3: 1, 4: 1}

so heights 2, 3 and 4 all change. The reason is structural and not an artefact: the edit raises the target's height, and
**every ancestor on the path inherits that rise** — a path of length `d` moves `d` nodes, each to a new height. Codes can
also coincide, so nothing is preserved for free: the edit is local in its *action* (one insertion) but not in its *effect
on the profile*.

The moral is the one `VON-C-000304` records in the proof setting: a law that fixes the root's height says nothing about the
distribution of the other heights, and treating a top-entry law as a profile law is exactly the error that a one-sided
statement invites.

## Appendix: audited declarations

`code`, `code_injective`, `code_surjective`, `kids`, `kid_lt`, `code_kids`, `kids_code`, `rebuildCode`,
`rebuildCode_self`, `rebuildCode_eq_self`, `Subtree`, `subtree_le`, `height_code`, `sup_kids`, `height_rebuildCode_self`,
`height_mono_rebuild`, `height_rebuildCode_le`, `height_subtree_le`, `closure`, `mem_closure_iff`, `exists_subtree_height`,
`profile`, `profile_pos_iff`, `sum_profile`, `kidsTo`, `depthP`, `depthP_eq`, `depthP_self`, `kidsTo_nonempty`,
`height_rebuildCode_eq`, `height_rebuildCode_le_depthP`, `height_rebuildCode_eq_of_not_subtree`, `exists_reachable_depthP`,
`exists_kid_depthP_attained`, `height_add_depthP_le`, `height_rebuildCode_eq_of_lt`, `rebuildCode_eq_self_of_mem`,
`rebuildCode_self_ne_of_not_mem` — all in
`Scripts/AxiomAudit.lean`, all with axioms `propext, Classical.choice, Quot.sound`.

Two declarations in the module are **superseded and carry a warning in their docstring**: `Von.depth` (which is *not* the
occurrence depth, `VON-C-000303`) and the upper bound `Von.height_rebuildCode_le` stated in terms of it. Both are true
statements, so they are not deleted; but no theorem should be stated in terms of `Von.depth` again.

## 8. Additions since the first draft

Four results proved after this paper's first version, each closing a question the draft raised.

**8.1 The target dichotomy**(`Von.rebuildCode_eq_self_of_mem`, `Von.rebuildCode_self_ne_of_not_mem`). The move is inert at its target
— `rebuildCode a b b = b` — exactly when `a ∈ kids b`, and genuinely changes the code otherwise. Both directions are now theorems, so
"the edit did nothing" has a decision procedure at the target: test membership.

**8.2 Depth is paid for by height**(`Von.height_add_depthP_le`). Along a path to an occurrence of `b`, every step lowers the height by
at least one; hence `height b + depth_b(t) ≤ height t`. The proof is strong recursion with attainment
(`Von.exists_kid_depthP_attained`): the pruned depth is realised by a pruned child.

**8.3 The rank hypothesis of a toggle**(`Von.height_rebuildCode_eq_of_lt`). Consequently, if `height a < height b` then
`height (rebuildCode a b t) = height t`: **the move shifts no height at all.** §3's exact law is what makes this immediate — the
maximum collapses to its right entry — and it identifies, in this layer, the class of edits on which a cross-level invariant can be
expected to move by one step (`VON-P-014` §13).

**8.4 Connectivity of the pruned relation**(`Von.exists_reachable_depthP`, §7 above).

**What §8.3 does not give.**Rank preservation is necessary for a unit step in the cross-level pair count but not sufficient: the
re-coding can identify two vertices, and `VON-C-000317` exhibits a minimal case (`t = {{0,{0}},{{0}}}`, toggle `0` into `{{0}}`) where
the closure drops from five nodes to four. The count still falls by exactly one there, which says a proof must count
`(rank, comparability)` profiles rather than vertex pairs — an obligation this paper's instruments do not yet meet.
