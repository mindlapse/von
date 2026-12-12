# Frontier Review 178 — the rank front, after 28 iterations

Snapshot, not a replacement for `RESEARCH_FRONTIER.md`. Written at iteration 178, 28 iterations after `Frontier-Review-150` told the
programme to "start the interval construction or leave set theory". It left, and entered linear algebra through the rank of the membership
matrix.

## 1. What is established, with honest status

| result | status | record |
| --- | --- | --- |
| `rank(A) = width − 1` | **REFUTED**, 65,460/65,536 violations | `VON-C-000149`, `VON-E-043` |
| the rank is not a function of the seven-tuple | **REFUTED** determinism | `VON-C-000150`, `VON-E-044` |
| `rank x ≤ rank(A) ≤ width − 1` (sandwich) | **PROVED in Lean** | `rank_memMatrixTC_le`, `rank_le_rank_memMatrixTC` |
| `rank(A) = width − 1 ⟺ all vertex ranks distinct` | measured, **0 violations**; numerals are 5 of 76 sharp sets | `VON-C-000159`, `VON-E-046` |
| rows are up-sets (328,060 collisions), columns are member sets (0) | measured; corrects an earlier orientation error | `VON-C-000162`, `VON-E-052` |
| `e_∅ ∈ ker A` always; `nullity = 1 ⟺ ker = span{e_∅}` | measured, 0 exceptions; `e_∅` part **PROVED in Lean** | `VON-C-000165` |
| kernel elements are balanced weight systems | **PROVED in Lean** | `memMatrixTC_mulVec_eq_zero_iff` |
| the system is triangular by level; singleton levels weightless | **PROVED in Lean** | `kernel_level_reduction`, `kernel_weight_eq_zero_of_singleton_level` |
| a nonzero kernel vector's top level is repeated | **PROVED in Lean** | `exists_two_of_weight_ne_zero` |
| `nullity ≥ |L_r|` (⇒, sharpness converse) | **PROVED on paper**, 0 violations; Lean | `VON-C-000173` |
| no formula in the level sizes determines the nullity | **REFUTED**, 3 ambiguous profiles | `VON-C-000174`, `VON-E-057` |
| on `(1,1,1,2,2)`, a 4×4 determinant decides 2 vs 3 | measured 960/960 | `VON-E-060` |
| `nullity(A) = nullity(A[rank < r, rank ≤ r])` | **PROVED on paper**, 65,460/65,460; Lean | `VON-C-000176` |
| the truncation iterates | **REFUTED** — it is a fixed point | `VON-C-000177`, `VON-E-064` |

Eleven Lean-verified declarations on this front. Two paper theorems await formalisation.

## 2. The pattern that matters: five corrections in eight iterations

In the last eight iterations the programme corrected itself five times — the orientation of rows and columns, a kernel-basis computation
bug, an over-attributed impossibility claim, a withheld negative result against an audited theorem, and a withdrawn "algorithm" claim. Four
of those five were caught by the programme itself, which is the machinery working. But the *rate* is a signal.

**The common shape of all five: a claim was made about the relationship between an object and a computation of it, without first asking
what the object is.**Rows are not member sets (they are up-sets). The kernel basis is not the augmented block. Weightlessness does not
descend below `r`. The truncation does not shrink its measure. The level-size profile does not fix the nullity. Each failure was a
*representational* mistake — reasoning about the thing by reasoning about a convenient description of it.

This is the same failure mode the 150 review diagnosed as "deep and narrow", in a different dress: the programme is very good at building
one artefact carefully and less good at checking that the artefact is the object in question. **The remedy that has actually worked is
cheap measurement before formalisation** — `VON-E-052` (count collisions), `VON-E-057` (group by profile), `VON-E-064` (test the
iteration). Two lines of Python has repeatedly been worth more than a day of proof.

## 3. Is the front exhausted?

For the *core questions*, nearly. `rank(A) = ?` — refuted as a formula, but now: bounded above by `width − 1` (proved), bounded below by
`rank x` (proved), sharp iff ranks are distinct (measured), and equal to the nullity of a specific minor (proved on paper). What remains is
**not** more measurement of the same kind. It is one of:

1. **The determinantal characterisation.** `VON-E-060` works because it isolates the right minor. Is there, for every profile, a minor whose
   singularity *is* the excess dimension? `VON-C-000174` kills size formulas; nothing kills determinantal ones. This is a real question and it
   needs a new instrument: the kernel is a linear code, and the structure observed (support on a level interval, weights bounded by 3, three
   ambiguous profiles) is matroid-shaped rather than matrix-shaped. **A matroid/coding-theory viewpoint is the natural next discipline**
   (§8 "emerging mathematical disciplines").
2. **Formalisation debt.**Two theorems are proved on paper and unverified: the counting bound and the truncation identity.
   The paper cites both as unverified, which is honest but is a standing weakness of the third asset. This is bounded, well-specified work.
3. **Return with the new tools.**(`width ≤ 2^rank`) and (dimension of the span of member-set indicators) are rank-of-submatrix
   questions and were abandoned for lack of a handle. `VON-C-000176` is that handle: `rank` is the nullity of a submatrix, so becomes a
   statement about minors.

## 4. Recommendation

**Do the formalisation debt (§3 item 2) next, then open a matroid/coding-theory front (§3 item 1) if the determinantal question survives one
probing experiment.**The debt is bounded, and it protects the paper's integrity: right now `VON-P-013` contains two theorems that only a
human has checked. The determinantal question is the only genuinely open mathematical question on this front, and it should be probed with a
cheap experiment — search for the minimal singular minor per profile on a large population — before any proof attempt.

**Do not** continue measuring the same population with more refined size invariants: `VON-C-000174` has closed that road, and a fourth
refinement of `max_i |L_i|` would be the "first genuine sign of a rut" that the 150 review warned about.

## 5. What the front has made possible that did not exist before

- A method: **weight systems** convert an incidence dependence into a linear-algebraic constraint problem, and that is what finally closed
  the converse of the sharpness criterion after three content-based mechanisms failed.
- A principle: **count constraints, do not exhibit relations**(`VON-C-000173`).
- A correction discipline: **a computation that contradicts a machine-checked theorem is evidence about the computation**(`VON-C-000175`),
  and **a reduction is a recursion only if the measure strictly decreases**(`VON-C-000177`).
- Two questions that are now cheap to ask because the machinery exists: the determinantal characterisation, and whether the rank "lives" in a
  proper submatrix for structured families.
