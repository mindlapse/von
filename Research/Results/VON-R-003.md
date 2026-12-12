# VON-R-003 — research review, iterations 3–5

**Scope.** The interval in which `Von` stopped being a collection of bridges and started producing
theorems that need each other: powerset closure of the hereditarily finite sets, chains in strict
orders, the `card`-form of nilpotency, the Ackermann bijection, and the von Neumann recurrence.

## Conjectures

| id | statement | outcome |
| --- | --- | --- |
| `VON-C-000001` | `HF` is closed under powerset, with `2 ^ n` elements | **PROVED** |
| `VON-C-000002` | the Ackermann encoding is a bijection `HF ≃ ℕ` | **PROVED** |
| `VON-C-000008` | `A ^ card α = 0` for a finite strict order | **PROVED**, with `1 ≤ card α` required |
| `VON-C-000010` | `A (V (n+1)) = A (V n) + 2 ^ A (V n)` | **PROVED** |

Refuted: none this interval (`VON-C-000005` was refuted earlier and stands).  Unresolved:
`VON-C-000006` (rank of a code as an iterated logarithm), `VON-C-000003` remainder.

## The two discoveries that matter

**1. `VON-C-000008` was false as stated, and the counterexample is the empty type.**  On `α = ∅` the
adjacency matrix is `0 × 0` and `A ^ 0 = 1 ≠ 0`, so `A ^ card α = 0` fails.  The fix is not a
technicality: the `card` exponent convention needs `card ≥ 1`.  A hypothesis that informal reasoning
drops silently, caught only because the empty case was checked.

**2. Rank-based induction cannot prove injectivity of the Ackermann encoding.**  The natural statement
"no collisions among sets of rank `< n`" fails because comparing two sets requires knowing that element
codes are distinct *on both sides*, and an element of `x` has rank below `x` while an element of `y` has
rank below `y`; no single bound below `n` covers a cross pair.  The ordinal-indexed form fails for the
same reason.  What works is induction on the **code**: membership strictly decreases it
(`enc_lt_enc_of_mem`), so a code bound constrains the elements of both sides at once.  This is a general
lesson about injectivity proofs for well-founded recursions, not a peculiarity of this encoding.

A third, smaller, engineering lesson: factoring a proof argument out of a summand into a companion
function with a `dite` (`encOf`) unblocks the entire finset reindexing library.  Without it, surjectivity
is stuck at `Finset.sum_attach`.

## Existing mathematics identified

* `Nat.equivBitIndices : ℕ ≃ Finset ℕ` with `Finset.sum_toFinset_bitIndices_two_pow` and
  `Finset.toFinset_bitIndices_sum_two_pow` — the flat binary bijection is **already in Mathlib**, so the
  recursive encoding reduces to it instead of reproving binary uniqueness.  This is the single largest
  piece of duplicated work avoided in the interval.
* `Finset.exists_mem_eq_sup` — the attainment step for the vertex height (`exists_chain_height`) is the
  same lemma that `memChain_height` already used for the membership graph.
* `Nat.lt_two_pow_self`, `Nat.two_pow_le_of_mem_bitIndices` — the two facts that make
  `enc_lt_enc_of_mem` and `lt_of_mem_bitIndices` one-liners.

## New public library capabilities

* `Von/GraphTheory/Chain.lean` — chains in a strict order: `edge_of_lt`, `injOn_of_chain`,
  `chain_length_le_card`, `exists_chain_height`, `height_lt_card`.
* `Von/SetTheory/HF.lean` — powerset closure, `subsets`, `card_elems_powerset`.
* `Von/LinearAlgebra/WalkMatrix.lean` — `pow_adjMatrix_eq_zero_of_card`.
* `Von/SetTheory/Ackermann.lean` — `enc`, `enc_injective`, `decAux`, `enc_decAux`,
  `ackermannEquiv : ℕ ≃ {x // HF x}`, `enc_nat_succ`, `enc_union`, `enc_union_singleton`.

64 declarations under axiom audit, all `propext, Classical.choice, Quot.sound`.  Nine public modules.

## Theorem transfers achieved

* **Sets → linear algebra**: set rank bounds adjacency-matrix nilpotency, in two forms
  (`rank ≤ k` and `card α`), with the sharpness counterexamples from the earlier interval.
* **Sets → arithmetic**: the Ackermann bijection, and then the encoding is a *monoid homomorphism*
  `(HF, disjoint union) → (ℕ, +)` (`enc_union`).  This is the strongest form of the bridge so far: not a
  bijection of carriers but a functor on structure.
* **Arithmetic → sets**: the von Neumann numerals acquire codes `0, 1, 3, 11, 2059, …` by the recurrence,
  cross-validated against the independent computable experiment.

## Novelty assessment

None of the mathematics is new.  Ackermann's encoding is 1937; the rank/nilpotency identification is
elementary; the chain-distinctness argument is folklore.  What is new here is the *formalization* and,
in two places, the record of why the obvious formalization fails (rank induction; the `card = 0` case).
No novelty claim is made, and none should be inferred from the absence of these results in Mathlib.

## Limitations carried forward

* `enc`, `decAux`, `ackermannEquiv` are **noncomputable** (classical choice on the finiteness witness).
  The verified bijection does not compute; the computable implementation is a separate, unverified one,
  and they agree only on evaluated values.  This is the one part of the arithmetic bridge that is
  asserted rather than proved.
* `VON-C-000006` (iterated logarithm) remains computational only.

## Most promising directions

1. **F10 — codes of the finite-set operations.**  With `enc_union` available, the open question is what
   `A` does to intersection, difference and powerset.  `A (P S)` is the interesting one: it would connect
   the encoding to the subset lattice, i.e. the same bridge Horizon I builds from the set side.
2. **F7/ — `{x // HF x}` is `V_ω`.** Powerset closure was the last missing generator; the
   identification is now a rank induction.
3. **`VON-C-000006`** — attackable now that `F` is a verified strictly increasing sequence with a
   recurrence, but still a `Nat.log` arithmetic exercise with no structural payoff.

## Paper progress

`VON-P-003` gained Theorems 4.9–4.11 with declaration traceability.  `VON-P-001` (membership graphs and
arithmetic encodings) is now materially out of date: it predates the Ackermann bijection, and the
bijection plus compositionality is the paper's natural second half.  Revising it is the highest-value
paper work available.
