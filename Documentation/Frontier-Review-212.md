# Frontier Review — iteration 212

**Scope.**A review of the rank/adjacency front, which has run since iteration 151 (sixty-one iterations). Required by §18: the frontier file records
questions, not answers, and periodically the answers have to be read together.

## 1. What the front has established

Four results, all machine-checked, all about rank *as such*:

| result | statement | Lean |
| --- | --- | --- |
| counting bound | `nullity A ≥ \|L_r\|`, `r` = highest repeated level | `card_level_le_finrank_ker` |
| truncation | `nullity A = nullity A[rank < r, rank ≤ r]` | verified 65,460/65,460, not formalised |
| singularity | `det A = 0`, with no diagonal hypothesis | `det_eq_zero_of_acyclic`, `det_memMatrixTC_eq_zero` |
| no perfect matching | `permanent A = 0` | `permanent_eq_zero_of_acyclic`, `permanent_memMatrixTC_eq_zero` |

Plus infrastructure: `exists_zero_of_acyclic` (no permutation is supported by an acyclic relation), `finrank_ker_memMatrixTC_eq_one` (no repeated level
⇒ nullity 1), `finrank_vanishAbove`, `ker_le_vanishAbove`, and the component set.

**The strongest single sentence the front has produced**: *a rank function into a linear order cannot strictly decrease under a bijection.* Singularity,
the permanent, and the absence of perfect matchings are three corollaries of that one fact. Everything else on the front is either a counting bound or
a reduction of the object.

## 2. What the front has refuted

Six combinatorial formulas for the rank or the excess, all dead:

level-size profile (`-000174`), `max |L_i|` refinement (`-000185`), repeated-level counts (`-000188`), maximum matching (`-000207`), distinct-row count
(`-000208`), bipartite cyclicity (`-000209`).

Also refuted earlier and unrelated: `rank = width − 1` (65,460/65,536), `nullity ≤ |L_r| + 1` above rank 5, and total unimodularity (`-000199`, det-2
non-principal minors).

## 3. The verdict

**The front is closed for closed-form answers.**The six refutations are not a run of bad luck; they are a consistent signal that the rank of this
matrix does not factor through counts of the membership relation. `VON-C-000188` diagnosed this correctly four iterations ago and it has been
confirmed twice since.

**What remains live, and what does not:**

| item | verdict |
| --- | --- |
| a closed-form formula for `rank A` | **closed** — six refutations; do not reopen without a new idea, not a new count |
| truncation theorem in Lean | **live** — the paper's §7.5 rests on a verified-but-unformalised statement; this is the largest gap between prose and machine |
| non-principal minors / torsion | **live but low value** — measured to death (2-unimodular, det-2 rare, size 5 clean); a theorem here would be tidy, not deep |
| interval property mechanism | **live** — 20/20 measured, mechanism untested; this is a *different* question (cross-count intervals), not the closed family |
| Hamiltonian theorem, Kirby digraph | **dormant** — no reason to resurrect without a new connection |

## 4. Recommendation

**Stop hunting the rank.**Two concrete directions, in order:

1. **Formalise the truncation theorem.**It is verified on paper at 65,460/65,460 and is cited in the paper; its components exist
   (`VON-C-000183` carries a `#check`-confirmed checklist). This closes the largest prose-to-machine gap on the front and is mechanical rather than
   speculative.
2. **Re-enter breadth.**The front has absorbed sixty-one iterations and is now generating refutations faster than results. The transferable tools it
   produced — acyclicity ⇒ singular, the min argument, the level-truncation view — are unused outside it. The deferred interval property is a
   natural first consumer because it is a *count of edges between levels*, which the level-truncation machinery already describes.

## 5. What would count as a new idea here

Not another count. Either:
- a **structure theorem** for `A` as a matrix (a normal form, a decomposition into blocks with known ranks), or
- a **comparison** of `A` with a matrix whose rank is known — the incidence matrix of the same poset, the zeta matrix of the rank order, or the
  adjacency matrix of the underlying DAG — and a formula for the difference.

Either would give the rank without predicting it from counts, which is the only route the evidence leaves open.
