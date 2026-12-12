# VON-I-002 — frontier discovery: order theory

**Iteration 38. A planning investigation, prompted by the register thinning to two bounded follow-ups.**

## The observation that prompted it

Across 45 records the programme keeps proving *order-like* statements, and never records the order:

| statement | order content | declaration |
| --- | --- | --- |
| `S ⊆ T ↔ A S &&& A T = A S` | subset is bitwise containment | `Von.subset_iff_land_eq` |
| on ordinals, `S ⊆ T ↔ A S ≤ A T` | subset is numeric order | `Von.ordinal_subset_iff_code_le` |
| `A` fails to reflect `⊆` generally | the order is *not* the numeric one | `VON-C-000016/000018` |
| rooted iso ↔ collapse equality | iso is an equivalence, quotienting to identity | `VON-C-000003` |
| `rank` monotone along `∈` | `∈` is well founded with a rank function | `Von.rank_le_of_mem_tc` |
| `tc` | — | **was not recorded as a closure operator** |

So the discipline is present in *content* and absent in *form*.  That is exactly the gap §5 of the mission
describes: two objects sharing a representation but differing in algebraic structure.

## What the programme already has that makes this cheap

1. `ZFSet.IsTransitive` exists in Mathlib, and `nat_isTransitive` shows the von Neumann numerals satisfy it.
2. The membership relation is well founded (`ZFSet.mem_wf`), so `⊆`-chains are rank-stratified.
3. `⊆` on HF sets is decided by bitwise containment — so **every order question about a finite family is
   decidable**, hence the experiment workspace applies directly (§10).
4. The Ackermann map is an order *embedding* on ordinals and (provably) not on anything larger — a ready-made
   source of negative results.

## First theorem taken (this iteration)

`tc` as a closure operator, with the root exception made explicit:

    tc_extensive            : x ∈ tc x
    tc_mono                 : x ⊆ y → v ∈ tc x → v ≠ x → v ∈ tc y
    tc_trans                : v ∈ tc x → w ∈ tc v → w ∈ tc x
    tc_subset_of_transitive : x ⊆ y → y.IsTransitive → v ∈ tc x → v = x ∨ v ∈ y

The last is the *minimality* law, and it is what makes the transitive sets a reflective subfamily rather than an
arbitrary one.

**The monotonicity law is false as first stated.**  I wrote `x ⊆ y → tc x ⊆ tc y` and it cannot hold: `x ⊆ y`
constrains the *members* of `x` and never `x` itself, so `x ∈ tc y` does not follow.  This is the **third**
appearance of the same root/rest asymmetry in the programme — after `relComp`'s one-sided units (`VON-C-000032`)
and the sharpened width bound, which worked precisely by erasing the root (`VON-C-000042`).  Three independent
occurrences is enough to call it a structural feature of the representation rather than a coincidence:

> **`⊆` is a statement about members; `tc`, `∈`, and composition all have a distinguished root.  Any law moving
> the root between closures needs a hypothesis.**

## The open question this points at

The mission's §19 asks for a *general structural characterisation* of the families on which numeric comparison
reflects inclusion.  Current state: true on ordinals (`VON-C-000019`), false on general sets
(`VON-C-000016`), false on transitive sets (`VON-C-000018`), and one-sidedly true only for `∅`
(`refers_iff_eq_empty`).  Nobody has characterised the families.

Registered as **`VON-C-000046` (OPEN)** — the register's first open conjecture in many iterations, which is the
correct state for a live frontier.

## Ranking of next steps

| candidate | value | risk |
| --- | --- | --- |
| characterise reflecting families via `⊆`-chains and code order | high, answers a standing instruction | needs a formulation that is not circular |
| `tc` as a Galois connection (`℘`-adjunction with transitivity) | medium, order-theoretic infrastructure | Mathlib's `GaloisConnection` API |
| the `∈`-order as a tree/forest and its height function | medium | overlaps `VON-P-005` |
| lattice laws for `∪`, `∩`, `\`, `^^^` as a Boolean algebra | low (the code already proves them) | none |

The first is the one to attempt: it is what the mission asks for and the register now records it as open.

## Note on process

This iteration produced infrastructure (four laws) plus a plan plus one open conjecture, rather than a headline
theorem.  That is the correct shape for frontier discovery per §7: the register was not empty, but it contained
only bounded follow-ups, which the mission treats as a signal to plan rather than to proceed.
