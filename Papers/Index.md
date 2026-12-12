# Papers

Manuscripts, notes and formalization reports. Traceability rule: every theorem in a paper names the
Lean declaration that establishes it, and the paper says whether that declaration is verified.

| id | title | kind | status | verified declarations |
| --- | --- | --- | --- | --- |
| `VON-P-013` | The matrix rank of the membership matrix: a sandwich, a triangular certificate, and an invariant the profile cannot see | formalization report | **CLOSED** — every assertion verified in Lean or refuted and recorded (§8); **revised after `VON-C-000173`**: §7 now gives the weight proof — kernel elements are balanced weight systems, the system is triangular by level, singleton levels and the root are weightless, and **`nullity ≥ |L_r|`** is proved on paper (Lean pending,); §7.4 records the unexplained tightness `nullity = max_i |L_i|` for 65,184 sets. Earlier: §0 of `VON-P-003` cautions that nilpotency index ≠ matrix rank; §6 is measured (`VON-E-043`–`056`) | all cited declarations audited; see appendix of the paper |
| `VON-P-001` | Hereditarily finite sets, membership graphs, the finite Mostowski collapse, and the Ackermann encoding | formalization report | draft, revised at iteration 5 (added Section 5: the encoding, its bijection and its additivity) | all; see appendix of the paper |
| `VON-P-002` | The Ackermann code as a bridge between hereditarily finite sets and arithmetic | formalization report | revised at iteration 35: corrected the sandwich claim (`VON-C-000043`), added level sizes; earlier at iteration 23 it added the additive/multiplicative split, the counting theorem `\|{rank < r}\| = T r`, the product and exponential rows, and a rewritten open-questions section; 45 declarations tabulated | all; see appendix of the paper |
| `VON-P-003` | Set rank is the nilpotency index of the membership matrix | formalization report | revised at iteration 155: added §0 cautioning that *nilpotency index* is not *matrix rank* (`VON-P-003`'s title invite that error; `VON-P-013` refutes the inference); earlier at iteration 35: set ↔ graph transfer upgraded to an equality (`height = rank`); width correction noted | all; see appendix of the paper |
| `VON-P-007` | Transitivity as the separating hypothesis: closure operator, reflector, width formula, rank/cardinality sandwich, spectral separation of size from depth | formalization report | complete for stated results; consolidates `VON-C-000048`–`000057` including §7.1 on counting transitive sets (`A001192`), the extremal formula, and the refuted topology correspondence | all; see the body's inline citations |
| `VON-P-008` | From invariants to maps: isomorphism, functoriality, and the distortion of membership | formalization report | complete for stated results; consolidates `VON-C-000062`–`000067` and `VON-E-016`–`019`, including two falsified proof routes and the extensionality result that makes the isomorphism arrow vacuous | all; see the body's inline citations |
| `VON-P-009` | The level-count profile of a hereditarily finite set: endpoints, freedom, and a refinement ladder | formalization report | **revised at iteration 88**: §3 now tabulates which steps of the level-size recursion are proved (`i = 2` proved, `i = 3` classified with the count open) and records the two devices — `memChain_iff` for existence, `Order.lt_succ_iff` for ordinal arithmetic; §8 gains a prior-art note on why extensionality, not the subset count, is what is specific here. Previously: consolidates `VON-C-000078`–`000082`, `VON-E-024`–`027` | all; see the body's inline citations |
| `VON-P-006` | Order theory of hereditarily finite sets: chains, closure, and the height of a level | formalization report | complete for stated results; consolidates `VON-C-000045`–`000047` and the chain characterization, with two corrections of earlier records | all; see the body's inline citations |
| `VON-P-005` | The canonical membership graph: height, width, and which invariants determine which | research note | complete; gives the width results a home after the `VON-C-000043` correction (they are graph theory, not arithmetic) | all; see §2 and the body's inline citations |
| `VON-P-004` | Hereditarily finite sets as a category: function graphs, composition and the automorphism count | formalization report | complete for stated results; consolidation of iterations 24–28 (`VON-C-000032`–`000036`), including one retraction | all; see appendix of the paper |

## Kinds

* **Formalization report** — established mathematics newly verified. The mathematics is not
  claimed as new; the value is the machine-checked statement and the interface.
* **Research note** — a new-looking observation with computational evidence, too small for a
  manuscript. Written only if the general statement survives a proof attempt.
* **Manuscript** — substantive new mathematics with proofs. None yet, and none is manufactured to
  fill the category.

## Rules

1. No paper without a corresponding result. A paper's theorem table must point at declarations that
   compile in the pinned toolchain.
2. Novelty is qualified. "Not in Mathlib" is not "new"; each paper carries an explicit prior-work
   section and, where the literature search is incomplete, says so.
3. Citation coverage is checked mechanically: `Scripts/gate.py` fails if any paper cites a `Von.*` declaration
   absent from `Scripts/AxiomAudit.lean`. The rule is only as good as its enforcement.
4. Failures are publishable too: a counterexample note is a legitimate paper if the counterexample
   is interesting. See `Research/Counterexamples/`.
| `VON-P-012` | **Two numeral systems and the operations they support** — the *operational* comparison of the von Neumann and Zermelo codings of `ℕ`, complementing `VON-P-010` §8's quantitative one. Von Neumann: `⊆` is `≤`, `∪`/`∩` are `max`/`min` and stay in the family, `+` is only iterated successor, and `\` leaves the family — the failure being an **interval**, which is 's object. Zermelo: `⊆` is equality-or-`∅`, `∪` never stays in the family, `∩` stays degenerately. §2 isolates the mechanism: an **existential** membership lemma (`vNum_mem_iff`) describes a nested family, an **equational** one (`mem_chain`) a stacked family, and every row follows. §6 states plainly that both systems are classical and **no novelty is claimed**; the addition is a complete machine-checked table including the negative rows. | `Papers/VON-P-012-two-numeral-systems.md` |
| `VON-P-011` | **Three faces of the finite von Neumann numerals** — the three necessary-and-sufficient conditions on a hereditarily finite set: maximal edge count `2E = w(w−1)`, the closure being a `⊆`-chain (equivalently: `enc` reflects inclusion on it), and **every vertex being a transitive set**. The last is elementwise — no comparability at all — and §5 tabulates them as a hierarchy of hypothesis strength. §6 transfers the elementwise form to the membership matrix (relation-transitivity ⟺ numeral). §2 includes the rank-profile refinement and the parity of the defect; §7 states plainly that **no mathematics here is new**(Mathlib's ordinal machinery; Omodeo–Policriti–Tomescu) and that only the combination — `enc` is Von's object — is specific. §8 lists the open interval question. | `Papers/VON-P-011-three-faces-of-numerals.md` |
| `VON-P-010` | **The edge-count ladder** — `E(x) = Σ_{v ∈ tc x} |v|`, the spanning-tree bound `width ≤ E + 1` proved by counting rather than graph theory, the extremal classification `E = width−1 ⟺ x is a Zermelo numeral`, monotonicity (the ladder rung), the upper bound `E ≤ width(width−1)` with the sharp `C(width,2)` measured only, the bridges' agreement (`rank`, `enc`, `E` all indexed by the same `r`), and the two classical numerals as the two extreme set graphs. **No novelty claimed**; prior art in §8 (Omodeo–Policriti–Tomescu 2017; Zermelo numerals). Failures kept in §9: a dependent representation that made a true theorem hard, and a circular experiment. | 10 sections |

| `VON-P-014` | **Cross-level pairs** — the identity `c = K(profile) − E` (`Von.card_crossPairs_add_edges`) and its sparsity sharpness | formalization report | complete for stated results | cited declarations audited |
| `VON-P-015` | **The Ackermann linear extension** — comparison and inclusion on the ordinal subfamily, with the non-ordinal counterexamples that separate them | formalization report | complete for stated results | cited declarations audited |
| `VON-P-016` | **Chains in the Boolean lattice** — `(m+1)^N` chains, and the divisor-lattice transfer holding exactly on squarefree parts with the exponent correction `C(e+m,m)` | formalization report | complete for stated results; the divisor formula's formalisation is open (`VON-C-000286` §6) | cited declarations audited |
| `VON-P-017` | **Interned trees** — `code`/`kids`/`closure`, minor realisability of every `0/1` pattern (`Von.exists_minor_realisation`), and the cost bracket `k ≤ m(A) ≤ 2k+1` | formalization report | complete for stated results | cited declarations audited |

*Numbering note: `VON-P-016` was briefly used twice — for the chains paper and for the interned-trees paper. The interned-trees paper is now `VON-P-017`; every citation of `VON-P-016` in the register refers to the chains paper. Papers `VON-P-001`–`009` predate this table and still need rows.*
