# Frontier review — iteration 150

*Required by §18 ("periodically conduct a broader review") and requested by . This is a **snapshot**, not the living frontier:
`RESEARCH_FRONTIER.md` remains the working document. Everything here is stated against the gate: 420 audited declarations, 29
modules, 13 papers, 39 experiments, 0 `sorry` in `Von/`.*

## 1. What is actually established

Read by area, not by date.

**The encoding (`ZFSet.enc`).**A bijection to `ℕ` with an explicit inverse (`ackermannEquiv`, `decAux`); additive over disjoint
union, multiplicative over products; inclusion is **bitwise**(`subset_iff_land_eq`), not numeric; numeric order reflects inclusion
exactly on `⊆`-chains (`enc_reflects_iff_chain`) and therefore exactly on the numerals (`enc_reflects_iff_vNum`) and on the
hereditarily finite **ordinals**(`enc_reflects_iff_isOrdinal`).

**The numerals, three ways**(`VON-P-011`). For `HF x`, these are equivalent and each is necessary and sufficient:

| condition | shape |
|---|---|
| `2E = width(width−1)` | quantitative |
| `tc x` is a `⊆`-chain | pairwise |
| every vertex of `tc x` is a transitive set | **elementwise** ← weakest shape |

**The edge count `E`.** `width − 1 ≤ E ≤ C(width,2)`, both sharp; the profile-refined bound
`2E ≤ width(width−1) − #sameRank` with equality exactly on the numerals; the defect split
`#incomparable = #sameRank + #crossNon` with both halves even (`Finset.even_card_of_involution`); the cross count is twice its
unordered half (`card_crossNonEdges_eq_two_mul`).

**The two numeral systems, operationally**(`VON-P-012`). Von Neumann: `⊆` is `≤`, `∪`/`∩` compute `max`/`min` and stay in the family,
`+` is iterated successor, `\` leaves the family. Zermelo: `⊆` is equality-or-`∅`, `∪`/`\`/`△` never stay in the family, `∩` stays
degenerately. The mechanism is the *shape* of the membership lemma (existential vs equational).

**Bridges**(`Documentation/Bridges.md`, 6 inventoried). sets ↔ codes ↔ membership graphs ↔ `0/1` matrices ↔ linear algebra, plus the
transitive-closure/morphism material of `VON-P-004`/`-008`.

## 2. What is open, and how open it really is

| # | question | status | obstruction |
|---|---|---|---|
| | for a fixed rank profile, is the number of unordered incomparable cross-level pairs an **interval**? | measured exhaustively (21/21 profiles below rank 5) | it is a **connectivity** claim about a configuration space, not a counting claim; needs an interpolation construction |
| | Kirby digraph parameters | untouched | scope not yet assessed |
| | instantiate a published Hamiltonian-path theorem through `Von.build` | P3, scoped | choice of published theorem not made |
| new | product/powerset on Zermelo numerals | open, unmeasured | pair/powerset API; small cases look non-trivial (`(∅,∅) = {{∅}}` is a numeral) |

 and are administrative and can be closed by inspection.

## 3. What is settled and should not be reopened

Recorded so that future iterations do not spend rounds re-deriving or re-doubting:

* `E ≤ C(width,2)` was **never** open (`VON-C-000123`'s correction; the register said otherwise for four iterations).
* The numerals are the **only** chain closures, and the closure of a numeral is the interval of numerals (`mem_tc_vNum`).
* `enc` is not the numeric order, and no amount of looking for a numeric characterisation of `⊆` will succeed — it is bitwise.
* There is **no** binary set operation among `∪, ∩, \, △` computing `+` on numerals; `∪` is `max`.
* Zermelo numerals support **no** informative binary operation.
* Token-similarity cannot detect duplicate theorems (`VON-C-000120`); the defence is grep-by-name, which has failed four times when
  the grep was by *type shape* instead.

## 4. What to do next, with cost estimates

1. **, the interval construction** — the only substantive open mathematical question in the programme. Cost: high (a
   realisability construction). Payoff: closes the lattice-complement gap too (`vNum_diff_numeral_iff` identifies the missing
   complement *as* an interval). **This is the highest-value item and has been deferred repeatedly; the next iteration that wants a
   hard problem should take it.**
2. **Power set and product on Zermelo numerals** — cheap (2–3 rounds), closes the last operational cell of `VON-P-012`, and the small
   cases are genuinely interesting (`{(∅,∅)} = chain 3`).
3. **A new discipline.**The library has almost nothing on vectors, inner products, or linear maps beyond nilpotency; §8 lists these
   horizons and they are unexplored rather than closed. Cost: high, payoff: breadth, which the programme has lacked for ~20 iterations.
4. **Administrative:** close, ; decide 's scope or drop it.

## 5. Honest assessment

The programme is **deep and narrow**. 420 audited declarations, 29 modules and 13 papers all sit inside one story: *how a hereditarily
finite set behaves under five different representations*. That story is now told three times over (`VON-P-010`, `-011`, `-012`) and its
open questions are enumerated.

Two risks worth naming:

* **Diminishing returns.**The last ten iterations produced many correct theorems and no new *idea*. The idea-producing iterations were
  the ones that asked a question the library could not previously express ('s elementwise hypothesis came from an experiment;
  `VON-C-000145`'s arithmetic question came from asking what a familiar operation does in an unfamiliar place).
* **A single hard question is being circled rather than attacked.** has now been deferred three times, each time with a better
  statement of it. Better statements are progress, but the pattern is recognisable: it is easier to sharpen than to solve.

The recommendation is therefore explicit: **next iteration, either start the interval construction or leave set theory entirely.**A
fourth sharpening of would be the first genuine sign of a rut.