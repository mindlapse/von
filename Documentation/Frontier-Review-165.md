# Frontier review — iteration 165

**Scope.**Fifteen iterations since `Frontier-Review-150.md`, all inside one new front: the **linear-algebraic rank of the membership
matrix**. This review is a snapshot; `RESEARCH_FRONTIER.md` remains the living document.

**State.** `GATE PASSED` — 439 audited declarations, 13 papers, 164 records, 49/49 experiments, 7 open tasks.

---

## 1. What is actually established

### 1.1 The front's original question, answered at both ends

    Von.rank_le_rank_memMatrixTC : rank x ≤ (rank(A) : Ordinal) — the set rank is a floor
    Von.width_le_two_pow_rank : |tc x| ≤ 2 ^ rank(A) — so log₂(width) is a floor
    Von.rank_memMatrixTC_le : rank(A) ≤ |tc x| − 1 — the ceiling

Two lower bounds of genuinely different kinds (order theory; linear algebra) and one ceiling. `VON-C-000159` measures that neither floor
dominates: for `width ≥ 10` the attainable rank strictly exceeds the set rank (min set rank 4, min matrix rank 5 below rank 5).

### 1.2 The invariant is new

`rank(A) = dim span{1_{M(v)}}` is not a function of `width`, `E`, `#sameRank/2`, `#distinct ranks`, `height`, `#member-pairs` or
`Σ|M(v)|²` — **nor of all seven together**, with an explicit 7-vertex witness pair (`VON-C-000150`). The nullity distribution
(`VON-C-000158`) is unimodal and tight: `1:76, 2:996, …, 11:192, 12:16`, sum 65,536.

### 1.3 The sharpness criterion, halved

`rank(A) = width − 1 ⟺ all vertices have distinct ranks` (0 violations in 65,536; 0 in 3,000 random sets up to rank 6).

* `⟸` **PROVED**(`VON-C-000157`), and its proof mentions no member set at all: pure counting, `Fin (rank x + 1)`.
* `⟹` **OPEN**. The mechanism was hypothesised, then refuted: dependences are *not* Boolean — the maximum coefficient in an
  integral kernel basis is 2, not 1 (`VON-C-000158`).

### 1.4 Infrastructure built, and one error class named

Proved: the projection lemma (`Von.exists_coord_inj`), `≤ 2^r` zero-one vectors in a subspace (`Von.card_zero_one_le`),
`exists_natCast_of_le`, `exists_rank_eq_natCast`, `exists_upChain`, `chain_le_rank`, `col_memMatrixTC_injective`,
`finrank_span_cols_eq_rows`. Two are set-theory-free and Mathlib candidates.

Three errors of my own were caught and recorded rather than absorbed:

1. **A vacuous theorem**(`VON-C-000154`): `chain_le_rank` quantified its chain over all `i : ℕ`, unsatisfiable in a finite set. Every
   automated check passed — it built, had no `sorry`, and had a perfect axiom profile. **The gate proves soundness, not content.**
2. **An orientation error**(`VON-C-000162`): rows are up-sets, not member sets. 328,060 row collisions, 0 column collisions. The
   conclusions survived via `rank(A) = rank(Aᵀ)`; the justification did not, and the row version of the `2^rank` bound is **false**.
3. **A premature task closure**(`VON-C-000163`): was marked done an iteration before it was.

---

## 2. What is open, and how open it really is

| question | obstruction | cost estimate |
| --- | --- | --- |
| repeated rank ⟹ dependence | need an integer relation among member-set indicators with multiplicity; the Boolean mechanism is refuted | high — needs either a combinatorial lemma on indicator families or a dimension argument avoiding explicit relations |
| characterise `rank(A)` structurally | must be field-agnostic (`VON-C-000153`) and cannot use counting invariants (`VON-C-000150`) | high; the two floors give the bracket but not the value |
| interval property for cross-non-edges | connectivity of a configuration space, not a count | deferred four times; **do not sharpen it a fifth time** |
| / Kirby digraph | scope never assessed | unknown; may be worth discarding |
| Hamiltonian instantiation | no published theorem chosen | low value at present |

**The honest shape of .**It is one question, not a list: *which downward-closed families of member sets have independent
indicator systems, and when does the root's vanishing row account for the whole kernel?* Everything proved this stretch is a bracket
around it.

---

## 3. What is settled and should not be reopened

* `E ≤ C(w,2)`; no binary operation among `∪, ∩, \, △` computes `+` on numerals; token similarity cannot find duplicate theorems.
* **Matrix rank ≠ set rank ≠ nilpotency index.**Three invariants; `VON-P-003`'s title names one and proves another (`VON-C-000149`,
  and `VON-P-003` now carries a §0 caution).
* **Rows are up-sets, columns are member sets.**Do not "fix" this by relabelling; the asymmetry is the content (`VON-C-000164`).
* **Dependences are not Boolean**(`VON-C-000158`).
* **A measured inequality may be a proved theorem seen through the wrong lens** — dissolved this way.

---

## 4. What to do next, with cost estimates

1. **, by dimension rather than by relation**(high cost, highest value). The kernel has dimension `nullity ≥ 1`; the repeated-rank
   case must force `≥ 2`. A promising route not yet tried: bound `nullity` from below by the number of "collisions" among rank classes
   using the projection lemma — i.e. reuse the instrument rather than build a new one.
2. **Write the second paper of the front**(moderate cost). `VON-P-013` is now dense: two floors, the nullity distribution, the refuted
   mechanisms, three error records. It is approaching the point where the *errors and their lessons* deserve their own note
   ("three ways a formalisation can be right and wrong"), which is more useful to a reader than another theorem.
3. **Offer the two set-theory-free lemmas upstream**(low cost, real value): `Von.exists_natCast_of_le` and
   `Von.card_zero_one_le`/`exists_coord_inj`. §13 asks for this and it has been deferred too long.
4. **Discard or scope /**(low cost). An untouched task four reviews old is clutter, not a frontier.

---

## 5. Honest assessment

**What went well.**The front has a spine: one invariant, two floors, one halved criterion, one refuted mechanism, one explicit witness
pair. The experimental workspace became an instrument that *caught* things — the sharpness test refusing to attain exposed two broken
experiment drafts; the collision count exposed an orientation error before it became a false theorem.

**What went badly, and is the same failure three times.**All three errors were *plausibility* failures, not proof failures: a vacuous
hypothesis that type-checked, an orientation that read well, a task closed because the surrounding work was done. None was caught by the
gate, and none would have been caught by more careful proving — only by checking the *statement* against an example. The programme needs
a cheap statement-check habit, not more diligence:
**every new theorem gets one concrete instance, and every "distinct" or "all" gets a count.**

**Is this front still productive?**Yes, but it is converging on a single question that has resisted two mechanisms. The
recommendation is one more serious attempt at by dimension; if that fails, the front should be *left open* — the bracket is
already publishable — and the next iteration should start elsewhere, as iteration 151 did when it left set theory.

**Standing goal: ACTIVE.**
