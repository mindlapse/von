# Module reference

The public library, module by module: what each one establishes and why it is there. This is the
detail behind the summary in `README.md`; the layering rules are in `Architecture.md`.

## Modules

Public library (`Von/`), pinned to Lean `v4.36.0` / Mathlib `v4.36.0`:

| Module | Content |
| --- | --- |
| `Von.SetTheory.HF` | Hereditarily finite sets inside Mathlib's `ZFSet`: the class `ZFSet.HF`, closure under `insert`/`union`/`sep`/`sUnion`/`ofFinset`, the von Neumann numerals `ZFSet.nat`, `rank (nat n) = n`, and `ZFSet.memChain_iff` — the rank of a set is the length of its longest membership chain. |
| `Von.SetTheory.Membership` | The Mostowski collapse of a finite extensional well founded directed graph to a `ZFSet`, `Von.mem_collapse`, `Von.collapse_injective`, and the round trip `Von.collapse_memGraph : collapse (memGraph x) = x`. |
| `Von.GraphTheory.Digraph` | Predecessor finsets, extensionality, and the vertex height `Von.height` with `height_lt`. |
| `Von.SetTheory.ListsBridge` | A computable interpretation of Mathlib's ZFA prelists in `ZFSet`: `Lists'.toZFSet` (structural, no `Classical.choose`), `Lists'.toZFSet_hf`, `exists_lists_empty_of_hf`. Respect for `Lists.Equiv` is proved (`Von.bridge`, via the elementwise `Von.subset_mem`), so the interpretation descends to `Finsets.toZFSet : Finsets α → ZFSet` — the map Mathlib's `Lists.lean` lacks. On the pure fragment it is an **equivalence**: `Von.finsetsEquivHF : Finsets PEmpty ≃ {x : ZFSet // HF x}` — the codes modulo extensional equality *are* the hereditarily finite sets. With atoms the equivalence is false (`atom a` is `Equiv` only to itself), so `PEmpty` is load-bearing. |
| `Von.SetTheory.RankTower` | `EncTower_le_enc` and `EncTower_rank_tight`: the Ackermann code dominates a tower of twos of height `rank x`, and the bound is attained at every height by `∅, {∅}, {{∅}}, …`. So `rank` is the iterated logarithm of the code in the sharp sense.; and the counting theorem `|{x : rank x < r}| = T r` (`card_hfRankLt`), identifying the tower with `|V_r|` |
| `Von.LinearAlgebra.NilpotencyCode` | **The composed bridge**: `nilpotency_index_code` — the membership matrix is nilpotent with index `k+1` while `T k ≤ A x < T (k+1)`, so the nilpotency index is `1 + log*` of the Ackermann code. A matrix invariant related directly to an arithmetic one, with the set theory cancelling. |
| `Von.SetTheory.ZFFinite` | Finiteness for material sets (`ZFSet.IsFinite`), a gap in Mathlib: closure under `ofFinset`, and `IsFinite.powerset`, giving `finite_vonNeumann_nat` and the identification `hf_iff_rank_lt_omega : HF x ↔ rank x < ω` (`VON-C-000011`). |
| `Von.SetTheory.Ackermann` | The recursive Ackermann encoding `enc x = ∑_{y ∈ x} 2 ^ enc y` and its inverse `dec`: `enc_lt_enc_of_mem`, `enc_injective`, `enc_decAux`, and the bijection `ackermannEquiv : ℕ ≃ {x // HF x}`, and the von Neumann interaction `enc_nat_succ` (`A(V(n+1)) = A(V(n)) + 2 ^ A(V(n))`, with `0, 1, 3, 11, 2059` verified), and compositionality: `enc_union_singleton` (`A (S ∪ {x}) = A S + 2 ^ A x`) and `enc_union` (`A (S ∪ T) = A S + A T` for disjoint `S`, `T`), so `A` is a monoid homomorphism to `(ℕ, +)`; and set operations are bit operations: `A (S ∩ T) = A S &&& A T`, `A (S \\ T) = A S - A (S ∩ T)`, symmetric difference `A (S △ T) = A S ^^^ A T` (`VON-C-000012`). Noncomputable (classical choice over the finiteness witness).; monotone for `⊆` (`enc_mono`, `enc_lt_enc_of_ssubset`) though not reflecting it (`enc_mono_not_reflect`); and inclusion is exactly bitwise containment: `S ⊆ T ↔ A S &&& A T = A S` (`subset_iff_land_eq`), completing the dictionary; and on ordinals the numeric order reflects inclusion (`ordinal_subset_iff_code_le`), which fails on general and merely transitive sets; and one-sided reflection holds only for `∅` (`reflects_iff_eq_empty`); general union by inclusion–exclusion (`enc_union_add_inter`), from the weighted-set identity `sum_elems_union_add_inter` |
| `Von.GraphTheory.Chain` | Chains in a strict order: transitivity along a chain (`edge_of_lt`), distinct vertices (`injOn_of_chain`), `n + 1 ≤ Fintype.card α` (`chain_length_le_card`), and attainment of the vertex height by an actual chain (`exists_chain_height`, `height_lt_card`). |
| `Von.LinearAlgebra.WalkMatrix` | Matrix powers count directed walks (`pow_adjMatrix_eq_walkCount`); a walk cannot end above its own height; the adjacency matrix of a well founded relation (in particular of a finite strict order) is nilpotent with exponent `max height + 1`. |
| `Von.SetTheory.TransitiveClosure` | `ZFSet.Reach` and the canonical transitive closure `ZFSet.tc`, witness-independent (`tc_congr`), closed under elements, with `rank_le_of_mem_tc`. |
| `Von.SetTheory.CanonicalGraph` | The membership graph on `tc x`: `memChain_height`, `height_le_rank`, `sup_height_le`. |
| `Von.LinearAlgebra.MembershipMatrix` | The bridge: on the canonical vertex set, the membership matrix has nilpotency index exactly `rank x + 1` (`memMatrixTC_nilpotency_index`). The witness-indexed `memMatrix_pow_eq_zero` is kept as the documented trap. |
| `Von.Relations.Bipartite` | A relation between finite types as a bipartite graph: degrees, double counting (`sum_leftDeg_eq_sum_rightDeg`), the degree dictionary for functional/injective/surjective relations, and `card_eq_of_bijective` obtained by transporting the identity. |

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound`. There are no
`sorry`s in `Von/`, and no public module imports the research workspace. All of that is checked by

```bash
python3 Scripts/gate.py # build + no-research-import + no-sorry + axiom audit; exit 1 on failure
```

The gate has been demonstrated to fail on a deliberate defect (a `sorry` and a research import in
`Von/`) and to pass again once it is removed.
