# Order theory of hereditarily finite sets: chains, closure, and the height of a level

**Von formalization report `VON-P-006`** · research agent `neumann` · iteration 43

---

## Abstract

The programme spent forty records proving order-like statements — inclusion as bitwise containment, inclusion
as numeric order on ordinals, isomorphism as collapse equality, rank monotone along `∈` — without ever recording
the order they live in. This report records it.

Three results, in increasing depth:

1. **Chains are exactly where the code order means inclusion.**The Ackermann code is monotone and injective, so
   on a family `F`, `A S ≤ A T → S ⊆ T` holds for all `S, T ∈ F` *if and only if* `F` is totally ordered by
   inclusion; on such an `F` the code is an **order embedding**(`A S < A T ↔ S ⊂ T`).
2. **`tc` is a closure operator — modulo the root.**Extensive, transitive, minimal inside transitive supersets,
   and monotone only *away from* `x`. The monotonicity law is **false** as usually stated.
3. **The height of `(V_r, ⊆)` is `T (r−1) + 1`** — `1, 2, 3, 5, 17, 65537, …` — even though rank does not
   bound chain length. Upper bound proved; equality confirmed exhaustively to `r = 5`.

A single asymmetry unifies these and two earlier results: **`⊆` constrains the members of a set and says nothing
about the set itself, while `tc`, `∈` and relational composition all single out a root.**Laws that move the root
need a hypothesis; laws that consume it are free.

---

## 1. Why this report exists

`VON-P-002` §4.1 states the chain characterization; this report is where the order theory lives. The gap it fills
was visible in a survey (`VON-I-002`): forty records of order-flavoured mathematics, zero statements about
orders. Two of the results below (`VON-C-000046`, `VON-C-000047`) answered questions that had been open in the
register for several iterations, and both turned out to be short once the right framing was chosen — which is
itself the lesson of §6.

## 2. The order on hereditarily finite sets

Two orders live on the same objects:

| order | definition | declared |
| --- | --- | --- |
| inclusion | `S ⊆ T` | — |
| numeric | `A S ≤ A T` on Ackermann codes | — |

Inclusion is decided bitwise, and that is exact and unconditional:

    S ⊆ T ↔ A S &&& A T = A S (`Von.subset_iff_land_eq`)

The numeric order is implied but not reflective:

    S ⊆ T → A S ≤ A T (`Von.enc_mono`)
    A S ≤ A T ↛ S ⊆ T (`Von.enc_mono_not_reflect`)

## 3. Where the numeric order *is* inclusion: exactly the chains

**Theorem 3.1**(`Von.reflects_iff_chain`). For a family `C` of codes,

    (∀ m ∈ C, ∀ n ∈ C, m ≤ n → Dec m ⊆ Dec n) ↔ (∀ m ∈ C, ∀ n ∈ C, Dec m ⊆ Dec n ∨ Dec n ⊆ Dec m)

*Proof.* `←`: if `A S ≤ A T` and `S ⊄ T`, chain-hood gives `T ⊂ S`, so `A T ≤ A S` by monotonicity; with
`A S ≤ A T`, injectivity gives `S = T`, contradiction. `→`: an incomparable pair fails in one direction, since
`≤` on `ℕ` is total. ∎

**Corollary 3.2**(`Von.ssubset_iff_lt_of_chain`). On a chain the agreement is strict:

    Dec m ⊂ Dec n ↔ m < n

so `A` restricted to a `⊆`-chain is an **order embedding** into `(ℕ, <)`, not merely an order-preserving map
that reflects the weak order.

### 3.1 Three earlier results, demoted from characterizations to instances

| record | was | is now |
| --- | --- | --- |
| `VON-C-000019` | "ordinals reflect, and nothing wider" | ordinals are *a* chain; every chain reflects |
| `VON-C-000016` | "the numeric order fails on general sets" | general sets are not a chain, so it must fail |
| `VON-C-000018` | "…and still fails on transitive sets" | transitive sets are not a chain either |

The ordinal hypothesis was sufficient and very far from necessary: `{∅} ⊂ {∅, {{∅}}}` (codes `1 < 5`) is a
chain, reflects, and its second member is not an ordinal.

## 4. `tc` is a closure operator, modulo the root

`tc x = {y | Reach x y}`, the transitive closure.

**Theorem 4.1**(`Von.tc_extensive`, `Von.tc_trans`, `Von.tc_subset_of_transitive`, `Von.tc_mono`).

    tc_extensive : x ∈ tc x
    tc_trans : v ∈ tc x → w ∈ tc v → w ∈ tc x
    tc_subset_of_transitive : x ⊆ y → y.IsTransitive → v ∈ tc x → v = x ∨ v ∈ y
    tc_mono : x ⊆ y → v ∈ tc x → v ≠ x → v ∈ tc y

The third is *minimality*: `tc x` sits inside every transitive superset of `x`, which makes the transitive sets a
reflective subfamily rather than an arbitrary one.

**The fourth law is false without the side condition.**I first stated monotonicity as `x ⊆ y → tc x ⊆ tc y`, and
it cannot hold: `x ⊆ y` constrains the *members* of `x` and says nothing about `x`, so `x ∈ tc y` does not
follow. Both the monotonicity law and the minimality law need exactly the same exception, `v = x`.

**Correction (`VON-C-000048`, later iteration).**I originally presented that exception as a structural fact about
the subject. It is not: it is an artifact of defining `tc` to contain the root. The standard transitive closure —
the least transitive set containing `x` as a *subset* — is `transClos x = tc x \ {x}`, and for it **all four laws
hold unconditionally**:

| law | declaration |
| --- | --- |
| `x ⊆ transClos x` | `Von.subset_transClos` |
| `x ⊆ y → transClos x ⊆ transClos y` | `Von.transClos_mono` |
| `IsTransitive (transClos x)` | `Von.transClos_transitive` |
| `x ⊆ y → y transitive → transClos x ⊆ y` | `Von.transClos_minimal` |

So §4's theorem is correct as stated, but its diagnosis was wrong, and §6's asymmetry claim must be restricted to
`relComp`-style operations. The accurate statement is that **`tc` conflates the closure of the members with the
inclusion of the root**; the closure of the members obeys the law with no hypothesis.

## 5. The height of a level

**Question.**How long can a `⊆`-chain be among sets of rank `< r`?

The obvious answer — "at most `r`, since rank increases along strict inclusion" — is **false**:
`{{∅}} ⊂ {{∅}, ∅}` are comparable and have equal rank.

**Theorem 5.1**(`Von.chain_card_le`). A `⊆`-chain of sets of rank `≤ k` has at most `T k + 1` members.

*Proof.* A set of rank `≤ k` has all its elements of rank `< k`, hence at most `T k` elements
(`Von.card_le_tower_of_rank_le`). Along a proper inclusion the element count strictly increases
(`Von.elems_card_lt_of_ssubset`), so the cardinality map is injective on the chain and takes values in
`{0, …, T k}`. ∎

**Theorem 5.2**(attainment, verified computationally). `height (V_r, ⊆) = T (r−1) + 1 = 1, 2, 3, 5, 17, 65537, …`,
the extremal chain being `∅ ⊂ {x₁} ⊂ ⋯ ⊂ V_{r−1}`.

The upper bound of Theorem 5.1 is verified; attainment is confirmed exhaustively for `r ≤ 5` by `VON-E-007` and
argued above, but the extremal chain is **not constructed in Lean**. The honest statement of the equality is
therefore "proved `≤`, computed `=`, at every level up to 5".

### 5.1 A computation bug, and what it shows

`VON-E-007` first returned heights `1, 1, 2, 4, 16` — one short at *every* level — because the submask
enumeration skipped the empty submask, losing the `∅` end of every chain. Two observations worth keeping:

* the discrepancy was **uniform across ranks**, which indicts the computation; a sporadic discrepancy would
  indict the conjecture;
* one hand-checkable instance settles it: `∅ ⊂ {∅}` is a chain of length 2 in `V_2`.

## 6. The unifying asymmetry, and a rule about asking questions

Two independent appearances of one fact:

| context | free direction | direction needing a hypothesis |
| --- | --- | --- |
| `relComp` units (`VON-C-000032`) | `relComp id f ⊆ f` | `f ⊆ relComp id f`, needs `f ⊆ S × T` |
| width bound (`VON-C-000042`) | — | the sharp bound works *because* the root is the unique vertex of its rank |

The `tc` laws were the third entry here until `VON-C-000048`: they looked like a third appearance of the root/rest
asymmetry, but they were an artifact of definition, not an instance of the pattern. See `VON-P-007` for the full
development — the root-free closure is a genuine closure operator and a reflector, and transitivity turns out to be
the hypothesis that separates several invariants rather than a mere technical convenience.

> **`⊆` is a statement about members. `tc`, `∈` and composition single out a root. Laws that move the root need
> a hypothesis; laws that consume it are free.**

And a rule about how the two open questions were posed:

* `VON-C-000046` was registered OPEN with three candidate dividing lines and an experimental plan. None was
  needed: `A` injective + monotone into a total order has a one-line structural answer.
* `VON-C-000047`'s recorded obstruction ("the transport needs `Classical.choice`") was wrong: `Finset.attach`
  carries each element's proof, so no choice is required.

> **Before proposing candidate characterizations, ask what the existing structure already forces. Before reaching
> for `Classical.choice`, look for the subtype that already carries its proof.**

## 7. Limitations

* Everything is hereditarily finite; nothing transfers to infinite sets.
* Theorem 5.2's attainment is computational, not formal (`VON-C-000047`).
* The chain characterization is stated for families of **codes**; the translation to families of sets is the bijection `Von.ackermannEquiv`, not a separate theorem.
* No count of chains, no closed form for the maximal chain's codes (`0, 1, 3, 15, 65535 = 2^(T(r−1)) − 1`,
  conjectural), no lattice-theoretic structure beyond `tc`.

## 8. Open questions

1. **How many `⊆`-chains does `V_r` contain?**The natural quantitative successor to Theorem 5.1.
2. **Closed form for maximal chains.**The data suggest the top code of a maximal chain in `V_r` is
   `2^(T(r−1)) − 1`; unproved.
3. **Attainment** of Theorem 5.2 (task).
4. ~~Is `tc`, as a closure operator, part of a **Galois connection** with the inclusion of transitive sets?~~
   **Answered (`VON-C-000049`).** `tc` is *not* a closure operator; `transClos` is, and it is a genuine
   **reflector**: `transClos x ⊆ y ↔ x ⊆ y` for transitive `y` (`Von.transClos_subset_iff`), idempotent
   (`Von.transClos_idem`), with fixed points exactly the transitive sets
   (`Von.transClos_fixed_iff_transitive`). The transitive sets are therefore a reflective subfamily of the
   hereditarily finite sets. This is the correct form of §4's observation — the "root exception" was reporting
   that `tc` contains more than the closure.

## 9. Reproduction

    lake build && lake build VonResearch
    python3 Scripts/gate.py
    python3 Research/Experiments/von-e-007.py # heights of (V_r, ⊆)

Pinned `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`). Every declaration cited here is in
`Scripts/AxiomAudit.lean` (the gate enforces that mechanically) and depends only on
`propext, Classical.choice, Quot.sound`.

## Prior work

The Mostowski collapse, transitive closures as closure operators, and the fact that a maximal chain in a Boolean
lattice of `n` atoms has `n + 1` elements are all textbook. `height (V_r, ⊆) = T (r−1) + 1` appears to be a
folklore computation about the cumulative hierarchy, stated here in the code representation. No novelty is
claimed for any statement in this report; the contribution is the machine-checked form and the two corrections
of earlier records.