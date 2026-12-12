# VON-I-001 — survey of existing formalized infrastructure

Recorded before adding any new infrastructure, as the project rules require. Version: Lean
`v4.36.0`, Mathlib `v4.36.0` (tag `v4.36.0`, commit `fc4f59e5`).

## Available and used

| Facility | Where | Used for |
| --- | --- | --- |
| `ZFSet` (quotient of `PSet`) | `Mathlib/SetTheory/ZFC/Basic.lean` | the material-set universe |
| `ZFSet.mem_wf` | same, l. 550 | well-foundedness of `∈`, hence of membership graphs |
| `ZFSet.inductionOn` | same, l. 556 | well-founded induction over sets |
| `ZFSet.Hereditarily` | same, l. 745 | the generic `Hereditarily p` predicate (not used: `HF` is defined by a finite witness instead, which is what the bridge needs) |
| `ZFSet.insert/union/sep/sUnion/powerset` + `mem_*` lemmas | same | closure lemmas for `HF` |
| `ZFSet.rank`, `rank_le_iff`, `lt_rank_iff`, `rank_lt_of_mem`, `rank_insert` | `Mathlib/SetTheory/ZFC/Rank.lean` | `rank_nat`, `HF.rank_lt_omega`, `memChain_iff` |
| `ZFSet.vonNeumann` (`V_ o`) | `Mathlib/SetTheory/ZFC/VonNeumann.lean` | context for `HF ⊂ V_ω` (not yet used) |
| `ZFSet.IsTransitive` | `Mathlib/SetTheory/ZFC/Ordinal.lean` | numerals are transitive |
| `Ordinal.lt_omega0`, `Ordinal.succ_le_iff`, `Order.succ_eq_add_one` | `Mathlib/SetTheory/Ordinal/*` | rank arithmetic |
| `Nat.bitIndices`, `Nat.sum_map_two_pow_bitIndices`, `Nat.two_pow_le_of_mem_bitIndices` | `Mathlib/Data/Nat/BitIndices.lean` | the flat Ackermann decoding |
| `Finset.equivBitIndices : ℕ ≃ Finset ℕ` | `Mathlib/Combinatorics/Colex.lean`, l. 535 | the flat bijection, already formalized |
| `SimpleGraph.adjMatrix_pow_apply_eq_card_walk` | `Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean`, l. 401 | template for the directed walk-counting lemma |
| `Quiver.Path` | `Mathlib/Combinatorics/Quiver/Path.lean` | possible alternative to hand-rolled directed walks |

## Available, relevant, not (yet) used

* `Lists`/`Finsets` (`Mathlib/SetTheory/Lists.lean`) — a *computable* model of ZFA sets: `Lists α`
  is a genuine inductive type of hereditarily finite lists, and `Finsets α = Lists α / Equiv` is
  its extensional quotient. The development stops early: `Finsets` has only `EmptyCollection`,
  `Inhabited` and `DecidableEq`; there is no membership theory, no recursion principle, and no
  bridge to `ZFSet`. This is the most promising piece of existing infrastructure for the
  computable side of the project.
* `Multiset`/`Finset` quotients — the reason `inductive HF | mk : Finset HF → HF` is rejected by
  the kernel ("non valid occurrence"): a quotient is not a strictly positive container. Any
  computable HF representation must go through `Lists` + quotient, not through `Finset` directly.
* `Mathlib/Data/Finsupp/WellFounded.lean` — lexicographic well-foundedness techniques, relevant
  if the project ever needs multiset-based termination measures.

## Confirmed absent (searched, not found)

* Any formalization of the Mostowski collapse: `grep -rn "Mostowski" Mathlib/` is empty.
* Any notion of "membership graph" or `∈`-graph.
* `WellFounded.of_finite` for an arbitrary relation on a finite type — and it cannot exist without
  acyclicity, since `r = ⊤` on a two-element type is not well founded. `Von.collapse` therefore
  takes `hwf : WellFounded E` explicitly.
* A directed-graph analogue of `adjMatrix_pow_apply_eq_card_walk` (only the `SimpleGraph` version
  exists).

## Consequences for the design

1. `HF` is defined as "belongs to a finite `∈`-closed finset" rather than recursively, because a
   recursive definition over `Finset` is rejected and the recursive definition over `Lists` would
   force a quotient (Mathlib's `Finsets` route) that has almost no theory yet.
2. `collapse` takes well-foundedness explicitly; the membership graph instantiates it from
   `ZFSet.mem_wf.onFun`.
3. The flat Ackermann correspondence is *not* re-formalized. Only the recursive (hereditarily
   finite) version is new, and the experiment cross-validates the two existing implementations
   instead of adding a third.
