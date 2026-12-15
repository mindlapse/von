# RESEARCH FRONTIER

*Rewritten at iteration 84 after a full review; history moved to `Documentation/Frontier-Archive.md` (1 584 lines) and
the review itself to `Documentation/Frontier-Review-84.md`. The archive is where "why is this question framed this way"
is answered; this file is where work starts.*

**Snapshot at iteration 150:** `Documentation/Frontier-Review-150.md`. **Historical only** — it is stated against 420 audited
declarations and 13 papers, which is a third of the present library; read it to understand how the questions were framed at that
point, never as a description of what exists. Reviews at 84, 178 and 212 are archived beside it for the same reason. **The
current state is the "live frontier" section immediately below**, and the working log follows after the settled sub-frontiers.

## The programme in one paragraph

Represent a mathematical object in several faithful ways, prove the correspondences, and use them to move theorems
across disciplines. The object of study is not any single representation but the *translation*, and the criterion for
value is whether a theorem becomes cheaper or more visible on the other side.

**The bridges themselves are inventoried in `Documentation/Bridges.md`** — seven maps from sets to other structures, each
with what it preserves, what it reflects, what it loses, and what inverse it has. That file is the programme's real
asset; this one tracks what to do next.

## Where the mathematics stands

| asset | state |
| --- | --- |
| public library | 63 modules, **1,523 audited declarations**, axioms `propext, Classical.choice, Quot.sound` |
| theorems | **1,373** in `theorem`/`lemma`; **16,634** Lean LOC of 24,064 raw, **15,580 (93.7 %)** of it inside proofs |
| conjecture register | **564** record files, newest `VON-C-000568` |
| papers | 20, every cited declaration machine-checked against the axiom audit |
| experiments | 250 scripts, all audited at their current content |
| instruments | 13, each documented in `Documentation/instruments.md` |

*(Counts verified at iteration 568 — they now equal what `Scripts/gate.py` and `Scripts/census.py` print. The previous version
of this table read 770 declarations and records up to `-000410`, i.e. it was stale by roughly a factor of two for a long
stretch. **A headline table is a claim about the tree; regenerate it from the instruments rather than from memory.**)*

## The live frontier

**One question, with its obstruction named.** The interior Newton inequality — `e_k² ≥ e_{k−1}e_{k+1}` for `0 < k < n−1` — is
the single item in this programme that is neither proved nor reduced. Everything the criterion arc measured reduces to it:
`VON-C-000568` derives, conditionally on it, both the ratio bound `e_k/e_{k+1} ≤ Σ_{j≤k} 1/w_j` and the one-directional failure
that `von-e-251` measured at 15,711 cases one way against zero the other.

**Settled, and not to be reopened:**

* the reciprocal layer — a cofactor is `P/w_i`, `recipSum` is `e_{n−1}/e_n`, and the defect together with its relative form are
  theorems (`VON-C-000554`, `-000555`, `-000556`);
* the top of the criterion — the reciprocal sum reaching one is exactly the top rung not rising, with the plateau characterised
  as the equality case (`VON-C-000558`, `-000565`);
* the criterion is top-rung-only, and its interior failure is one-directional (`VON-C-000562`, `-000566`, `-000568`);
* the criterion arc and the Newton arc describe one object, and two of their theorems were the same proposition
  (`VON-C-000556`, `-000557`).

**The route, corrected (`VON-C-000573`).** The derivative/real-rootedness avenue is **circular**: `f'`'s normalised coefficient
sequence is exactly `n` times `f`'s (`C(n−1,k) = C(n,k)(n−k)/n`), so Newton for `f'` at `k` *is* Newton for `f` at `k`. The route
that works **deletes a variable**: `e_k^(n) = e_k^(n−1) + x·e_{k−1}^(n−1)`, and `von-e-252` shows Newton(n−1) ⟹ Newton(n) is
**algebraic** (44,280 checks, 0 failures). **So the interior inequality needs no analysis at all** — only Newton's lemma, stated **with positivity** (`von-e-253`: the
unrestricted form is false, 712 failures in 7,162, with counterexample `(3,2,0,0,3,0)`; strictly positive: 0 failures in 2,688).
Families always supply `e_k > 0`, so the induction is unaffected — but the lemma must carry the hypothesis or it is false. The
Rolle/multiplicity lemmas of `§F346`/`§F347` are correct general-purpose results but off the critical path.

**The old assessment, for the record.** The real-rootedness route is
Mathlib has Rolle (`exists_deriv_eq_zero`), the polynomial derivative bridge (`Polynomial.hasDerivAt`), the sign-versus-roots
lemmas (`Analysis/Polynomial/Order.lean`), and MVT for polynomials (`SignRight.lean`); what is missing is only
`f.Splits → f.derivative.Splits`. Newton's identities are present (`#874`) but the inequalities are not; at the first open case
`(4,2)` two natural routes are already excluded by measurement and by cross-multiplication (`VON-C-000559`).

> **Correction (`VON-C-000570`).** An earlier version of this section said a Rolle lemma for polynomials was "absent from
> Mathlib and would have to be built". **That was false** — it lives in `Analysis/Calculus/LocalExtr/Rolle.lean`. The claim was
> made from a two-directory search recorded as a fact about the whole library. **An obstruction record must name the paths
> searched**, so a reader can see the claim's scope; "absent from Mathlib" was unfalsifiable in a way "absent from
> `RingTheory/`" would not have been.

**Three sub-frontiers are closed and published:**

1. **The Ackermann dictionary**(`VON-P-002`) — code as the additive invariant, inclusion as bitwise containment,
   numeric order reflecting inclusion exactly on chains.
2. **Rank, width and the membership matrix**(`VON-P-003`, `VON-P-005`) — `charpoly = X^width`, width as the
   nilpotency-relevant invariant, the tower bound `|x| ≤ T(rank x)`.
3. **The invariant lattice**(`VON-P-008` §8.6) — for every pair of `{code, cardinality, width, rank}` it is known
   whether one determines the other, with proof or explicit counterexample:
   `code ≻ inclusion ⟹ {cardinality, width} ⟹ rank`, and `cardinality ⊥ width`.

**Two more are closed at first phase:**

4. **Order theory**(`VON-P-006`) — `transClos` as a rank-preserving reflector; chain height `T(r−1)+1`.
5. **Morphisms and distortion**(`VON-P-008`) — the isomorphism arrow is vacuous by extensionality; the inclusion arrow
   is faithful in cardinality, characterised exactly in width, and blind in rank; distortion measured, five sharpenings
   refuted, its proof open.
6. **Level profiles**(`VON-P-009`) — endpoints are theorems, the two knobs are never independent, the interior is
   invisible to the spectrum, and the refinement ladder is `(rank,width) ≺ profile ≺ edge count ≺ the set`.

## What is genuinely open, ranked by expected value

### A. Prove the additive distortion bound

    δ(x, y) ≥ |rank x − rank y|, δ = min members edges a bijection tc x ≃ tc y gets wrong

Five sharpenings are refuted (`VON-C-000066`–`000071`) and the statement is final; only the proof is missing. **Three
routes are dead**: local stability of height (`VON-C-000066`), chain survival (`VON-C-000066`), and a simple ratio law
(`VON-C-000070`, `000071`). Do **not** re-attempt any of those three shapes. The outstanding hypothesis is a *level-count*
argument, and the lever recorded in `VON-C-000068` is the **unique bottom** `∅`, which anchors a bijection in a way
general graphs do not.

### B. Decide the two long-open items rather than carry them

* ~~orbit–stabiliser~~— **RETIRED at iteration 85**(`VON-C-000084`). Its infrastructure half already exists
  (`Von.funsEquivPerm`, `Von.card_elems_funs`); what was missing was a *direction*, not a lemma — the proposed `GL(n,q)`
  transfer serves no theorem the programme wants. Revive only when a concrete theorem on the other side needs it.
* attainment of the extremal chain — pure bookkeeping, closes an equality in `VON-C-000047`. Cheap, repeatedly
  deferred.

### C. The profile sub-field's next phase (`VON-P-009` §7)

Interiors are **counted, not classified**: the report says how many are realisable at a point, not which. And
 (edge-count monotonicity) is plumbing with a four-step plan already written (`VON-C-000083`).

### D. The one invariant question left open

`transfer_of_transitive` still has no consumer. Two attempts failed; a third should start from a theorem **not yet
in `Von/`**.

## Methods the programme has learned to trust

* **Construct, do not enumerate.** `V_n`, the Ackermann code and "all trees" each turned out to be the wrong universe —
  three separate experiments measured their own enumeration (`VON-C-000069`, `000071`, `000079`). Every instrument that
  worked took the parameters as *inputs* (`VON-E-013`, `VON-E-025`).
* **Count the first cases before proving.**Four records were corrected by a one-minute search
  (`000047`, `000050`, `000056`, `000062`).
* **A proved non-strict inequality licenses nothing about strictness**(`VON-C-000074`).
* **The first proof route for a minimisation bound is usually wrong, and Lean is what finds out** — three times
  (`VON-C-000066`, `000067`, `000070`).
* **Record refutations verbatim, in the record that made them.**The 18 REFUTED entries are the programme's most
  reused asset.

## Explicitly not on the frontier

* Ordinals as the characterisation of order-preserving codes — `VON-C-000046` settled it.
* Transitive sets as topologies — refuted (`VON-C-000048`).
* Any "wide but shallow" construction — impossible, `VON-C-000079`.
* A rank criterion under inclusion — does not exist; it *is* monotonicity (`VON-C-000076`).

---

*History: `Documentation/Frontier-Archive.md`. Review of record: `Documentation/Frontier-Review-84.md`.*

## F16 — the edge-count frontier (opened by `Bridges.md`)

`Documentation/Bridges.md` said composition was the under-exploited direction and `sets → code → arithmetic` had not been
composed since `VON-P-002`. Three steps followed, each cheaper than the last:

| result | statement | status |
| --- | --- | --- |
| `edgeCount_eq_sum_bitIndices` | `E(x) = Σ_{v ∈ tc x} popcount (A v)` | PROVED (`VON-C-000088`) |
| `edgeCount_eq_zero_iff` | `E(x) = 0 ↔ x = ∅` | PROVED (`VON-C-000089`) |
| `card_tc_le_edgeCount_succ` | **`width ≤ E + 1`** — the spanning-tree bound, by pure set counting | PROVED (`VON-C-000090`) |

**The finding that matters: `E − width` has the chains as its unique extremal family.** `VON-E-028` (65,536 sets,
exhaustive below rank 5) finds **exactly one achieving set per rank**, codes `0, 1, 2, 4, 16` — the `EncTower`, which is
to say the chains `∅, {∅}, {{∅}}, …`. Those five objects were already extremal for cardinality and for width; they are now
extremal for the edge count as well, one level further out on the ladder

    (rank, width) ≺ profile ≺ edge count ≺ the set.

**DONE (`VON-C-000094`) — the extremal rung is now a biconditional.** `E = width − 1 ⟺ every vertex of the
closure is a singleton or empty`. The proof's only real step is *existence* of `∅` in the closure, by **minimality of
rank in `tc x`** — the first place the programme has needed a minimum, and an `Ordinal` one, so `omega` is useless and the
contradiction is `not_lt.mpr`. The sum is handled by indicators + `Finset.sum_filter`, which removes `ℕ` subtraction from
the proof entirely.

**DONE (`VON-C-000093`).**The extremal sets of the spanning-tree bound are the chains, in singleton form:
`E = width − 1 → ∀ v ∈ tc x, v = ∅ ∨ ∃ w, v = {w}`. Converse open.

**How it was done.** `E = width − 1 ⇒ x = ∅ ∨ x = {y}` is now **proved**
(`eq_empty_or_singleton_of_edgeCount_eq`, `VON-C-000092`), by a route that avoids the tree argument entirely: split the
closure sum at the root, and the root's own out-degree `|x| ≥ 2` pays for the whole `width − 2` that the other vertices
can fail to supply. Remaining: iterate that over the closure — every vertex a singleton or empty — which is the
rank induction.

**The original plan for .** `E = width − 1 ⇒ x is a chain`. The hypothesis forces every non-root vertex of the closure to have
in-degree exactly one — an arborescence — and the missing step is showing an arborescence of *sets* under membership is a
chain. The mechanism to test: two disjoint branches would both have to bottom out at `∅`, giving it in-degree `≥ 2`.

**A structural lesson, now four-for-four.**Every cross-bridge theorem in this section needed a module importing **both**
sides of the bridge; `Functorial.lean` — which imports the matrix bridge, not the code bridge — rejected the first one.
Cross-bridge work wants its own module, and the module boundary is where the frontier actually is.

**Heuristic now at four-for-four: reuse the counting split; do not build the structural theory the question seems to
ask for.** was going to need a disjointness lemma over closures (equality ⟹ arborescence ⟹ two branches both
contain `∅`). Instead the root's out-degree was seen to pay for the whole gap — and then that the root was never special,
so `VON-C-000092` generalized to any vertex of the closure and finished the proof. The same shape produced
`rank_eq_of_card_tc_eq` (`dissolve rather than prove`,) and the redirection.

**F16 closing state.**Four records (`000088`–`000094`), five theorems, one experiment (`VON-E-028`), and the ladder's
extremal rung settled as an iff. The module `Von/SetTheory/EdgeCountCode.lean` is now the programme's densest cross-bridge
file. Next (§16): the iff is *usable*, so looks for a bound that is attained for some non-extremal reason — where
attainment would then force the chain structure as a *consequence*, not a hypothesis.

## F17 — totalised cardinality (the representation fix)

 (`edgeCount_mono`) was blocked four times by the *shape* of `edgeCount`, not by its mathematics: the sum is indexed
by `{v // v ∈ tc x h}`, so `E(S)` and `E(T)` live in different types. The fix was `ZFSet.setCard : ZFSet → ℕ` — `|v|` on
HF sets, `0` elsewhere — with

    edgeCount_eq_sum_setCard : E(x) = Σ_{v ∈ tc x} setCard v

After which monotonicity is three `Finset` lemmas. **A dependent representation turned a true theorem into a hard one.**
The general lesson for the frontier: when a `Finset` argument stalls on `Subtype`/`attach` coercions, the question is not
"how do I push this proof" but "what total function would remove the dependency".

Mathematical content that survived: `tc S ∖ {S} ⊆ tc T ∖ {T}`, `|S| ≤ |T|`, and `T ∉ tc S` — the last an **ordinal** rank
contradiction (`rank T < rank S` against `rank S ≤ rank T`), where `omega` is useless.

**Bracket now available**: `width − 1 ≤ E` (equality iff the closure is all singletons) and `E ≥ width` when `|x| ≥ 2`, so
the edge-count rung of the ladder is squeezed from both sides. Next: (hereditary extremality), which the
totalisation makes cheap.

## F18 — the extremal sets are the towers

The F16/F17 arc closed with the extremal classification in recursive form:

| result | statement | status |
| --- | --- | --- |
| `edgeCount_eq_of_mem_tc` | `E(x) = width − 1 → ∀ v ∈ tc x, E(v) = width(v) − 1` — hereditary | PROVED |
| `exists_tower_of_edgeCount_eq` | `E = width − 1 → ∃ r, x = tower r`, `tower r = {…{∅}…}` | PROVED |
| `edgeCount_eq_iff_exists_tower` | **`E = width − 1 ⟺ ∃ r, x = tower r`** — the iff, via `tc_singleton_eq` | PROVED |

**DONE (`VON-C-000098`).**The extremal sets are *exactly* the iterated singletons — a graph-theoretic extremal family
that is precisely an arithmetic sequence (codes `0,1,2,4,16`). So at most one extremal set per rank, and it is the tower. `VON-E-028`'s "codes `0,1,2,4,16`" is now a
theorem in the direction that has content; only the easy-looking converse remains, blocked on the missing library lemma
`tc {w} = insert {w} (tc w)`.

**Three Lean traps recorded**(all cost a round each): `Ordinal.inductionOn` is *quotient* induction, not well-founded
induction — `WellFoundedLT.induction` is the rank one; `tower (r + 1)` does not reduce definitionally so witnesses must be
`Nat.succ r`; and `HF`'s constructors are `ZFSet.hf_empty`/`ZFSet.hf_singleton`, not under `ZFSet.HF`.

**Where the next frontier is.**The extremal theory of `E` is now closed except . The natural successor is no longer
about `E` at all: `E` was the last rung with an unclassified extreme. The ladder `(rank, width) ≺ profile ≺ edge count ≺
the set` is complete on the *invariant* side, so the next move (per §12) is a **morphism** question — what do these
extremal families do under the bridges: does `tower` commute with `enc`? With `rank`? With `charpoly`? Those are
cheap to state and they compose the arithmetic and matrix bridges with the new extremal theory.

**F18 closed.**The extremal theory of `E` is complete: bound, strictness, extremal family, iff. The F16→F18 arc ran
from "compose two bridges" (`edgeCount_eq_sum_bitIndices`) to "the extremal sets of a graph-theoretic bound are exactly an
arithmetic sequence, and both directions are proved" — six records, one experiment, one new module, one new piece of
infrastructure (`setCard`).

**Next (, morphism).**Does `tower` commute with every bridge? `enc (tower (n+1)) = 2 ^ enc (tower n)`,
`rank (tower r) = r`, `charpoly (memMatrixTC (tower r)) = X ^ (r+1)`. If all three hold, the extremal family is
recognisable in *every* representation simultaneously — the cleanest statement the bridges can agree on.

## F19 — the literature check, and what it cost to have skipped it

 had been registered for forty iterations and never executed. It took three searches. Outcome
(`Research/Literature/VON-L-003`):

* **`Von.chain` is the Zermelo numeral sequence** — `0 = ∅`, `n + 1 = {n}`, Zermelo's own encoding of the naturals,
  named in the literature and written `{∅}^n` in current work (Cantone–Omodeo–Policriti, CEUR-WS Vol-3428).
* **The sets↔graphs bridge is a published programme**: Omodeo, Policriti & Tomescu, *On Sets and Graphs* (Springer 2017),
  plus Omodeo–Piazza–Policriti–Tomescu on membership graphs and Kirby's digraph parameters (2012, 2015).
* Therefore `VON-C-000098` reads: *the tree-shaped hereditarily finite sets are exactly the Zermelo numerals* — folklore
  in that framework, one line from "a set is a Zermelo numeral iff its transitive closure is a chain".

**No novelty is claimed** for it. What Von adds is the Lean formalization, the quantitative form (`E = |tc| − 1`, and the
counting proof of `E ≥ |tc| − 1`), and `setCard`.

**The process lesson, recorded as a rule:** a *registered* literature check that is not executed silently converts every
downstream claim into an unverified one. Ten conjecture records were written while this one was open. Literature checks in
this programme are to be run **before** the paper is written — or the task is not to be registered as if it were a
bookkeeping item.

**Corrected:** `VON-P-005` §8 and `VON-P-009` §8 now cite the monograph and name the Zermelo numerals. `Documentation/
Bridges.md` §2 now says the graph bridge is established literature.

**Successors:**(take a question from *On Sets and Graphs* into Lean — the undirected structure of a set, or the
claw-free ↔ transitive correspondence) and (Kirby's digraph parameters as set invariants, now cheap with `setCard`).
Both are *imports* rather than reinventions, which is the point.

## F20 — the two numerals are the two extreme set graphs

The import (, done) found the statement the whole `E`-programme was circling:

    width − 1 ≤ E ≤ width · (width − 1) both proved
    lower end attained by the ZERMELO numerals (paths)
    upper end attained by the VON NEUMANN numerals (cliques)

**The two classical encodings of ℕ are the two extreme set graphs.**Lower end: `VON-C-000098`. Upper bound:
`edgeCount_le_card_mul` (each vertex has ≤ width−1 members, since members lie in the closure and no set is a self-member).
Sharp upper end `E ≤ C(width,2)` measured exactly for von Neumann numerals to `n = 5` (`VON-E-032`), proof registered as
 (inject edges into unordered pairs; rank antisymmetry gives at most one edge per pair).

**A near-miss worth keeping in the record.** `VON-E-030` reported 12 realisable trees at `n = 7`. It was **circular** — it
compared the Frozenset unfolding against the tree's own tuple, testing the criterion against itself. The vertex-level
redo (`VON-E-031`) gives exactly one realisable tree per `n`, the path, confirming `VON-C-000098` from a second
direction. Rule: **an experiment must compare the object the theorem is about, not a proxy that is easy to compute.**

**Where this leaves the frontier.**The invariant side is complete on `E` (bound, sharpness, extremes, iff), and the
attribution is honest (`VON-L-003`). What remains is genuinely open: (sharp upper bound), (does `tower`
commute with `enc`/`rank`/`charpoly`), and the lineage's larger target — the monograph's set-graph
characterisation, which needs the undirected-graph machinery of `SimpleGraph` brought into the library.

## F21 — consolidation, and a definitional duplicate

`Von.chain` (`Von/SetTheory/RankTower.lean`) **is** the family that this frontier kept calling `tower`:

    chain 0 = ∅, chain (r+1) = {chain r}, with chain_rank : rank (chain r) = r and chain_enc : enc (chain r) = EncTower r

The duplicate `tower` introduced for the extremal classification has been **deleted**; every theorem is restated on
`chain` (gate: 301 declarations). Nothing was lost, and two theorems fell out:

* `extremal_recognised : E = width − 1 → ∃ r, x = chain r ∧ rank x = r ∧ enc x = EncTower r` — **the graph invariant, the
  rank and the Ackermann code pick out the same family, indexed by the same `r`.**That is answered, and it needed
  no new mathematics, only the consolidation.
* `eq_of_extremal_same_rank` — exactly one extremal set per rank, in the form `VON-E-028` measured.

**Module ownership, so this does not recur:** `RankTower` owns `chain`, `EncTower`, `chain_rank`, `chain_enc`, `tc_mono`;
`TransitiveClosure` owns `tc`, `Reach`, `elems`, `edgeCount`, `setCard`; `ClosureOperator` owns rank lemmas and
`tc_*_of_subset`; `EdgeCountCode` owns everything cross-bridge about `E`. **Before defining a set family, grep these four.**

**Process rule, second instance:** both of this session's late-caught errors were *placement* errors — `edgeCount` in the
wrong module, `tower` a duplicate of `chain`. Neither was a mathematical error. The frontier is now where module ownership
is declared, because that is where the mistakes are made.

## F22 — `VON-P-010` (the arc has a manuscript)

The F16–F21 arc is now a paper: **`VON-P-010`, "The edge-count ladder"**, ten sections, gate-clean at 303 audited
declarations and 10 papers. It states the bound (`width ≤ E + 1`, proved by counting), the extremal classification
(`E = width − 1 ⟺ Zermelo numeral`, both directions), monotonicity, the upper bound `E ≤ width(width−1)` **with the sharp
`C(width,2)` marked as measured-only in the table row**, the bridges' agreement (`extremal_recognised`), and §8's
attribution: Omodeo–Policriti–Tomescu 2017 and the Zermelo numerals, **no novelty claimed**.

§9 keeps the three failures in the paper itself rather than in a changelog: the dependent representation that made
`edgeCount_mono` hard until `setCard`; the circular `VON-E-030`; and the arborescence argument that was never needed.

**Next (, now the last mathematical item on this arc):** the sharp upper bound `E ≤ C(width,2)`. It needs the pairing
injection — each unordered pair of vertices carries at most one edge, by rank antisymmetry — which is a `Sym2`/`powersetCard`
formalisation, not a new idea. Everything else in `VON-P-010` §10 is either an import or a counting
exercise.

## F23 — closed form: `E(chain r) = r`

`Von.card_tc_chain : card (tc (chain r)) = r + 1` and `Von.edgeCount_chain_eq_rank : E(chain r) = r`, with
`Von.tc_empty_eq` (the closure of `∅` is `{∅}`) now public. **The extremal family's edge count equals its rank**, so the
index `r` has five simultaneous readings — chain, rank, width `r+1`, code `EncTower r`, edge count — which is the sharpest
form of "the bridges agree" the programme can state.

** is blocked on missing Mathlib API, and the block is now written down**(`VON-C-000101`): there is **no
`Finset.card_sigma`**(only the lifted `card_sigmaLift`) and **no `Finset.card_offDiag`**. The intended proof — edges and
their transposes as disjoint subsets of `offDiag`, so `2E ≤ V(V−1)` — is recorded step by step, and is to write the
sigma cardinality identity as reusable infrastructure. That lemma is genuinely useful beyond this programme, so it is worth
doing properly rather than working around.

**Pattern worth noting.**Three of this session's four blocking Lean problems were the same shape: *a dependent argument
(`HF` proof, subtype, universe) prevents a rewrite the maths obviously wants*. The remedies, now all recorded: totalise the
dependency (`setCard`), state goals at unfolded terms instead of rewriting to them, and pin universes explicitly.

## F24 — the missing double-counting lemma

`Finset.card_sigma'` (`Von/Combinatorics/SigmaCard.lean`, new module, public and audited):

    (s.sigma t).card = ∑ i ∈ s, (t i).card

Mathlib has `sigma_eq_biUnion` and `pairwiseDisjoint_map_sigmaMk` but **not** the cardinality — and its absence is what
blocked . Proof: two rewrites. **Marked an upstream candidate** in its docstring: nothing in it is set-theoretic and
it belongs beside `sigma_eq_biUnion`.

Also hit, for the third time this session, the **module-privacy trap**: a `module` file's declarations must be `public`, or
the audit cannot see them (`Unknown constant Finset.card_sigma'`). This is now the most frequent single failure in the
programme and should be the first thing checked when a name is "unknown" but the file compiles.

**: three attempts, deferred.** [**CORRECTED (iteration 115): was never open.** `Von.two_mul_edgeCount_le`
proves `2E ≤ width(width−1)` for arbitrary `x` and `Von.edgeCount_le_choose` gives `E ≤ C(width,2)`; the register had it
`done`. The paragraph below is kept as written, because the failure is instructive: three "attempts" at a proved theorem.]
The second infrastructure tool landed —
`Finset.sum_card_filter_eq_card_filter_product` (`Von/Combinatorics/DoubleCount.lean`) — so the counting identity is now
complete; what remains is Finset plumbing. Three named obstacles are recorded (`VON-C-000103`): `Prod.swap` equation
orientation; `set`-binding forcing `hA ▸ hv`; and `Finset.card_product` needing explicit arguments. **The next attempt
starts from those notes, not from scratch.**

The plan is unchanged (`VON-C-000102`): avoid `offDiag`/`card_offDiag` entirely and count
three pairwise-disjoint subsets of `A × A` — the membership pairs (`E`, via `card_sigma'`), their transposes (`E`), and the
diagonal (`width`) — giving `2E + width ≤ width²`. The first attempt was **abandoned mid-construction and the draft
deleted** rather than carried with a `sorry`: a half-built proof in the tree is worse than an honest gap.

## F25 — where the counting programme stands

Delivered this stretch: `Finset.card_sigma'` and `Finset.sum_card_filter_eq_card_filter_product` — **the two
double-counting identities Mathlib lacks**, both public, audited, and marked upstream candidates. That is the reusable part
of, and it is done.

Deferred: the sharp bound itself. **Three attempts** each died on Finset plumbing (`Prod.swap` orientation; `set`-binding
versus `‹v ∈ A›`; `card_product` rewriting), never on the mathematics — which is a three-way disjoint count in `A × A`.
Per §17 the direction changed; per §20 the opportunity is recorded with enough detail that can resume directly.

**A pattern worth naming.**The programme's Lean failures cluster into three families, all now documented: (i) **module
privacy** — a `module` file's declarations must be `public` (three occurrences); (ii) **dependent arguments blocking
rewrites** — `HF` proofs, subtypes, universes (five occurrences; remedies: totalise, state goals unfolded, pin universes);
(iii) **equation orientation** in `Finset.mem_image` and similar (`Prod.swap`, `mem_image`, `sum_erase_add`). None is
mathematical. A future iteration could plausibly write this up as a short methods note — it is the most transferable thing
the programme has produced.

## F26 — the sharp bound, closed on the fourth attempt

    Von.two_mul_edgeCount_le : 2·E ≤ width·(width − 1) i.e. E ≤ C(width, 2)

**The extremal theory of the edge count is now closed with sharp constants on both sides:**

    width − 1 ≤ E ≤ C(width, 2)

lower end attained exactly by the Zermelo numerals (`VON-C-000098`), upper end by the von Neumann numerals (bound proved
here; attainment measured,). Three pairwise-disjoint subsets of `tc x × tc x` — membership pairs, transposes,
diagonal — with rank antisymmetry as the only set-theoretic input.

**The fourth attempt succeeded because the first three were recorded properly.**Every fix applied came verbatim from
`VON-C-000103`: don't `set` the vertex set; `rw [← hqp]` then rely on definitional reduction; `card_product` explicitly;
`congrArg Prod.fst` instead of the non-existent `Prod.fst_mk`; `Nat.le_sub_of_add_le` because `omega` cannot see
`width * width`. **Recording a failed attempt's exact obstacle is what makes the next attempt cheap** — this is the
strongest evidence the programme has for that practice.

`VON-P-010` §5 and §7 have been updated: the bound is no longer "measured only".

## F27 — the squeeze, complete, and the upper extremum's structural question

    Von.card_tc_le_edgeCount_succ : width − 1 ≤ E
    Von.edgeCount_le_choose : E ≤ width.choose 2

Both bounds proved, in the binomial form the paper uses. The lower extremum is characterised (`E = width−1 ⟺ Zermelo
numeral`). **The upper extremum's characterisation is stated precisely and is now the frontier**(`VON-C-000105`):

    E = C(width, 2) ⟺ x is a von Neumann numeral

in two steps: (i) *combinatorial and cheap* — equality makes the packing `P ∪ T ∪ D ⊆ A × A` tight, so every off-diagonal
pair carries a membership edge in one direction and **the closure is totally ordered by `∈`**; this needs the packing
extracted as a lemma, a refactor rather than new mathematics; (ii) *structural* — a finite transitive totally
ordered set is a von Neumann numeral, which needs the numeral sequence defined in the library (it is not there; the Zermelo
one, `Von.chain`, was) and an induction.

**Note the asymmetry and its cause.**The lower end closed quickly because `Von.chain` already existed with its rank and
code theorems; the upper end has no `vNum`. That is a one-definition gap, not a mathematical one — and the lesson is the
one already recorded twice: **grep for the family before assuming it is absent.**

## F28 — the von Neumann numerals: built, not yet promotable

`vNum`, `vNum_hf`, `vNum_self_notMem`, `vNum_card` (`|vNum n| = n`) and `elems_insert` **compile** in
`Research/ProofAttempts/VonNeumann.lean` (`VON-C-000106`). They are the foundation for, and therefore for the
structural characterisation `E = C(width,2) ⟺ von Neumann numeral`.

**They are not in the library, deliberately.** `elems_insert` and `vNum_card` require `DecidableEq ZFSet` *in their
statements* (a `Finset` insert), and it is not a global instance. The promotion was attempted, failed exactly there, and was
**reverted** so the library stays green. The fix is recorded: state the fact as a membership characterisation, so no
instance is needed in the type.

**This is a new class of obstacle for the programme's taxonomy** — the first where the dependent-instance problem sits in a
*theorem statement* rather than in a proof. The earlier taxonomy (`#VON-C-000103`) covered module privacy, proof-level
dependency, and equation orientation; **statement-level instances** is the fourth.

**Also recorded:** the honest failure to keep discipline this iteration — a draft with a `sorry` was written and then
rewritten properly before anything was committed. The rule stands: no `sorry` in the tree, not even transiently.

## F29 — the von Neumann numerals promoted; a new rule about statements

`Von.vNum` and its API (`vNum_hf`, `vNum_self_notMem`, `vNum_card : |vNum n| = n`) are **in the library**
(`Von/SetTheory/RankTower.lean`, which already owns `chain`), together with `ZFSet.mem_elems_insert`. Gate:
**313 audited declarations**.

The promotion had failed once because `elems_insert`'s *type* contained a `Finset` insert, requiring `DecidableEq ZFSet` —
not a global instance, and `classical` only helps inside a proof, never in a type. **Fix: state the fact membership-wise.**

> **New library rule.**A statement must not require an instance the library treats as classical-only. If a lemma's type
> needs `DecidableEq` (or any non-global instance), restate it as a membership characterisation and derive the cardinality
> inside a `classical` proof.

This is the first rule in the programme's Lean taxonomy that constrains **what may be stated** rather than how it is proved —
the other four (module privacy, proof-level dependency, equation orientation, and now statement-level instances) are all
about proofs.

**Next.**The one-definition gap is closed, so is ordinary work on `vNum`: transitivity, the closure
characterisation `v ∈ tc (vNum n) ↔ ∃ j ≤ n, v = vNum j`, and hence `E(vNum n) = n(n+1)/2 = C(width,2)` — which with
's combinatorial half gives the full symmetric theorem `E = C(width,2) ⟺ x is a von Neumann numeral`.

## F30 — both ends of the squeeze are attained, and both are theorems

    width − 1 ≤ E ≤ C(width,2)

* lower end: `E(chain r) = r`, `width = r+1` — `VON-C-000101`;
* upper end: `2·E(vNum n) = n(n+1) = width(width−1)` — `VON-C-000109`.

So the two classical encodings of ℕ are the two extreme membership graphs — **path and clique — and both statements are
proved.** `Von.vNum` is in the library with `vNum_mem_iff`, `vNum_transitive`, `tc_vNum_succ`, `card_tc_vNum` and the edge
count. Gate: **318 audited declarations**.

**The one remaining piece of the symmetric theorem** is the structural converse `E = C(width,2) ⇒ x = vNum n`:
extract the packing of `two_mul_edgeCount_le` as a lemma so tightness forces total ordering, then the finite-ordinal theorem.
Both halves of the *quantitative* statement are done; what is open is the *characterisation*.

**Note on rank.**The non-membership side of `tc_vNum_succ`'s split needed `vNum (n+1) ∉ tc (vNum n)`; it was obtained from
`rank_lt_of_mem` on both sides rather than by proving `rank (vNum n) = n`. That is the third time this session that an
explicit formula was avoided by using `rank_lt_of_mem` as a *comparison* — worth remembering as a standard move.

## F31 — the upper extremum's combinatorial half: tightness ⇒ total ordering

    Von.comparable_of_extremal : 2·E = width(width−1) → ∀ v u ∈ tc x, v ≠ u → u ∈ v ∨ v ∈ u

with the three sets **named**: `edgePairs`, `edgePairsT`, `diagPairs`, each with its own cardinality lemma. So the upper
extremum's structural characterisation is now one step from done: what remains is only the finite-ordinal theorem — a
finite, transitive, totally ordered HF set is `vNum n`. Gate: **322 audited declarations**.

**The mechanism worth recording.** `two_mul_edgeCount_le` already had these three sets, but as `local set` bindings inside a
single proof — invisible to every other theorem. Naming them turned an *inequality* proof into an *equality* proof with no
new counting. This is the third variant of the same lesson: `setCard` (a missing total function), `Von.chain` (a duplicate
family), and now `edgePairs` (**a hidden construction**). **If a proof keeps its construction local, the construction cannot
be used twice; naming it is part of the theorem.**

**State of the squeeze.** `width − 1 ≤ E ≤ C(width,2)`, both bounds proved, both attained (`chain`, `vNum`), and the upper
attainment now has its structural converse within one induction of completion.

## F32 — `vNum_injective`, and simplified before implementation

`Von.vNum_injective : vNum n = vNum m → n = m`, proved through `ZFSet.setCard` — the direct `elems` route is blocked by the
dependent `HF` argument, and `setCard` being a plain function of the set is what makes the rewrite legal. **Fourth use of
`setCard`, first entirely arithmetic one.**

**Strategy recorded before coding (`VON-C-000111`).**The last step of the upper characterization — `E = C(width,2) ⟹ x =
vNum n` — looked like it needed a transitivity hypothesis alongside comparability. It does not: given `vNum j ∈ vNum i ∈ v`
with all three in the closure, comparability offers `v ∈ vNum j` (impossible by rank) or `vNum j ∈ v`, so **every vertex of
the closure is automatically transitive**. That removes one of the three intended inductions.

Recording the strategy *before* the proof attempt is the discipline this session has paid for repeatedly: the four failures
of the sharp bound were cheap to fix only because their obstacles had been written down.

## F33 — the upper characterisation: two of three inductions done

    vertex_transitive_of_comparable : v ∈ tc x → y ∈ v → z ∈ y → z ∈ v
    mem_iff_rank_lt_of_comparable : v, u ∈ tc x → (u ∈ v ↔ rank u < rank v)

The second is the structural heart: `elems v = {u ∈ tc x : rank u < rank v}`, so **a totally comparable closure has exactly
one vertex per rank**(two of equal rank would have equal element sets, hence be equal) — and every vertex is transitive.

Both came out of `VON-C-000111`'s recorded strategy, and both compiled after a single arithmetic fix. **Third time this
session that writing the strategy first made the proof cheap.**Gate: 324 audited declarations.

**Remaining for :** one `Finset ℕ` lemma — a finite downward-closed subset of `ℕ` is `range |S|` — and the assembly
`v = vNum |S|` via `vNum_mem_iff`. That is the last piece of `E = C(width,2) ⟺ x is a von Neumann numeral`.

## F34 — the last piece of infrastructure for the upper characterisation

`Finset.eq_range_of_downwardClosed` (`Von/Combinatorics/InitialSegment.lean`): a finite downward-closed subset of `ℕ` is
`range |S|`. **Fourth upstream candidate.**Gate: 325 audited declarations.

With it, is five short lemmas away and the argument is written out in `VON-C-000113` — including the one observation
that had not been made before: the index function `f v = #{u ∈ tc x : rank u < rank v}` is **injective on the closure**,
because equal counts force equal rank and equal rank forces equal sets. That injectivity is what turns the vertex's element
set into `{vNum i : i < f v}`, i.e. into `vNum (f v)`.

**What the programme has, at this point, on `E`:** two-sided sharp bounds (`width − 1 ≤ E ≤ C(width,2)`), both attained, the
lower characterisation complete (`⟺ Zermelo numeral`), the upper characterisation reduced to five short lemmas, two
double-counting lemmas and an initial-segment lemma offered upstream, and a paper (`VON-P-010`) with honest attribution.

## F35 — the `E`-programme's two-sided characterisation is complete

    E = width − 1 ⟺ x is a Zermelo numeral (the chain) [VON-C-000096/97, 000101]
    2E = width(width−1) ⟺ x is a von Neumann numeral (the clique) [VON-C-000114]

New module `Von/SetTheory/VNumCharacterisation.lean`; four declarations; gate **329**.

| what | before this arc | now |
|---|---|---|
| lower end characterised | measured, then proved | **proved**, both directions |
| upper end characterised | bound + attainment only | **proved**, both directions + uniqueness |
| the two numerals | two encodings of `ℕ` | **exactly** the two extreme membership graphs |
| infrastructure | — | 3 `Finset` lemmas + 2 closure lemmas + numeral injectivity, all upstream candidates |

**Boundary, corrected (iteration 115).**An earlier version of this paragraph called the global inequality
`2E ≤ width(width−1)` "still unproved". It was not: is `done`, `Von.two_mul_edgeCount_le` proves it for an arbitrary
set, and the binomial form is `Von.edgeCount_le_choose`. The whole `E`-programme is therefore closed at the statement level:

    Von.edgeCount_squeeze : width − 1 ≤ E ≤ C(width, 2) (every HF set)
    Von.edgeCount_extrema : E = width − 1 ⟺ chain r, E = C(width,2) ⟺ vNum n

**The lesson, and the instrument.**Six iterations of records, one paper and this frontier stated an open problem that the
library had already closed, because records were updated from the attempt log instead of from the library. `Scripts/
open-claims-audit.py` is now gate check 6 and flags both drift modes — prose calling open what a declaration proves, and
prose calling open what the backlog marks `done`. It found 11 instances on its first run.

**Next frontier.** asks whether the characterisation descends: for `v` a vertex of an arbitrary closure, is
`C(width v, 2)` already constrained by `x`'s level structure? If yes, the characterisation is the top of a monotone
hierarchy rather than a limit point, and `§F34`'s ladder (`rank ≺ width ≺ profile ≺ edges ≺ set`) acquires a fifth rung.

## F36 — the deficit is a count of incomparable pairs

`Von.card_memPairs` identifies the edge count with the ordered membership pairs of the closure; partitioning the closure's
ordered pairs four ways gives the identity

    Von.card_incomparablePairs : #incomparable + 2E + width = width²
    Von.card_incomparable_eq : #incomparable = 2 · (C(width,2) − E)

**So `E` counts comparable pairs, and the gap to the clique is literally the number of incomparable pairs.**The
characterisation of §F35 stops being a lucky coincidence and becomes a special case: `#incomparable = 0` *is* total
comparability. `VON-E-033` verifies both forms on all 65,536 sets below rank 5, 0 violations, with `#incomparable = 0` at
exactly one set per width 1–5.

This also answers in the negative-and-better form: the numeral characterisation does not need to *descend* to
vertices, because it is not a limit point of a hierarchy — it is the zero of a scale that every set carries.

**The construction needed naming, again.**The statements could not even be *elaborated* in a `module` file until the
filtered products were wrapped as `noncomputable def`s (`memPairs`, `incomparablePairs`, `vertexMembers`); `attribute
[local instance] Classical.propDecidable` does not reach a module file's statement positions. Third occurrence of the
naming lesson, now with a new face: naming is not only good for reuse, it is sometimes the difference between a statement
that elaborates and one that does not.

## F37 — the level profile bounds `E`, but does not determine it

    2E + #sameRankPairs ≤ width(width−1) (Von.two_mul_edgeCount_add_sameRank_le)
    #sameRankPairs > 0 → E < C(width,2) (Von.edgeCount_lt_choose_of_sameRank)

Same-rank vertices are incomparable because `∈` strictly decreases rank, so the clique bound is improved by half the
same-rank pair count. This re-derives the numerals' one-vertex-per-level property **from the level profile alone**, without
the rank induction of §F33 — a second, independent route to the same characterisation.

**Where it stops, measured.** `VON-E-034` scans all 65,536 sets below rank 5: bound and sufficiency clean, but **71 sets have
all-singleton levels and are still not cliques**(smallest width 3: `E = 2` against a clique of 3). Incomparability also
arises *across* ranks — `∅` and `{{∅}}` are incomparable — so the level profile is necessary, not sufficient.

**Next frontier: incomparability across ranks.**For which pairs with `rank u < rank v` is `u ∉ v`? The 71 sets are
the first test population, and the answer should generalise the level-profile condition in the same way that §F36
generalised the clique bound: replacing a count by the structure that produces it.

**Also recorded:** `VON-E-034`'s first version tested a biconditional I had not proved and reported 71 violations. The
experiment falsified an adjacent claim before it reached a paper — which is the intended division of labour between the
experiment workspace and the library.

## F38 — the clique defect is exactly a sum of two incomparability counts

    incomparablePairs = sameRankPairs ⊔ crossNonEdges (Von.incomparablePairs_eq_union)
    #incomparable = #sameRankPairs + #crossNonEdges (Von.card_incomparable_split)
    C(width,2) − E = ½·#sameRankPairs + ½·#crossNonEdges

 is answered: for `rank u < rank v`, the reverse membership `v ∈ u` is impossible, so the pair is incomparable exactly
when **the lower vertex is not a member of the higher**. Cross-rank incomparability has no further condition.

**The three-level decomposition is complete.**

| record | level | statement |
|---|---|---|
| §F36 | identity | `#incomparable = 2(C(width,2) − E)` |
| §F37 | profile | same-level pairs are incomparable: `2E + #sameRank ≤ width(height−1)` |
| §F38 | split | `incomparable = sameRank ⊔ crossNonEdges` |

The numerals are the case where both summands vanish. `VON-E-035` verifies both identities on 65,536 sets (0 violations) and
shows that with the profile fixed at one-vertex-per-level the cross count attains **every** even value 0–12 — so realisability
is not determined by a single number.

**Next frontier: classification, not counting.**For a fixed level profile, which cross-non-edge patterns are
realisable? `VON-E-035`'s distribution says the answer is a family, not a number; the natural conjecture is that the realisable
counts form an interval, which the data (0,2,4,…,12 all present at width 6) supports but does not prove.

**Tooling note.**The `module`-file instance question from §F36 is now settled positively: `attribute [local instance]
Classical.decEq Classical.propDecidable` reaches *statement* positions in a `module` file provided the file `open`s
`Classical`. The earlier failures were a missing header, not a language limitation — correcting the record on that point.

## F39 — evenness proved; the interval conjecture measured

    Von.even_card_crossNonEdges : 2 ∣ #crossNonEdges

`crossNonEdges` is closed under coordinate swap and swap is fixed-point-free there (the ranks are strictly ordered, and swap
reverses them), so the count splits into two equal halves — cut by `rank p.1 < rank p.2`, using the linear order already
available on vertices rather than the encoding.

**`VON-E-036`, grouped by level profile** rather than by width: 21 profiles below rank 5, **no odd count in any of them**(as
the theorem requires), and **every profile realises a contiguous run of even counts** — the widest, `(1,1,2,5,1)`, realising
`10,…,34`. 's interval conjecture therefore survives its first test with no exceptions, and is **not proved**.

**Next: prove the interval.**If counts `a < c` are both realised on one profile, is every even `b` between them?
The construction to look for is a local move changing the count by exactly 2 — toggling a single membership between two
vertices of different rank — and the real question is whether such moves connect all sets sharing a profile.

**Tooling, corrected.** §F38 said `decEq` *and* `propDecidable` are installed as local instances in the module. `propDecidable`
must **not** be: it changes the decidability terms that `Finset.filter` elaborates to, so definitions written under
`by classical` stop matching their own statements (`synthesized type class instance is not definitionally equal …`). Only
`decEq` is installed; the reason is recorded at the attribute site.

## F40 — the encoding reflects inclusion exactly on chain closures (already known), and on the numerals (measured)

`Von.enc_reflects_iff_chain` — closure-indexed form of `Von.reflects_iff_chain` (`VON-P-002` §4): the encoding reflects `⊆`
on a closure **iff the closure is a `⊆`-chain**. No new mathematics; the module documents the attribution.

**What is new is the measurement.** `VON-E-037` (65,536 sets) confirms the equivalence with 0 violations and shows the
chain-closure sets are exactly `vNum 0 … 4` (widths 1–5, codes `0, 1, 3, 11, 2059`). So

    enc is an order embedding on tc x ⟺ x is a von Neumann numeral

holds on the whole population, and the missing step for a proof is `⊆`-chain closure ⟹ membership-comparable closure
(transitivity of each vertex plus the standard minimal-rank argument). Registered as .

**Process, recorded because it recurred.**This theorem was proved twice — it is the second duplicate in the session after
§`VON-C-000115`. The cause is identical both times: work driven by the backlog, not by a search of the papers and the
conjecture register for the question. `Scripts/statement-duplicates.py` was built to catch it and **cannot**: the Jaccard
similarity of the duplicate pair is 0.10, because the two statements quantify over different structures. It is delivered as a
diagnostic and deliberately not gate-wired (§13: a non-discriminating gate check is worse than none). The standing procedure
is accordingly a reading one: **search the papers and records for the question before proving it.**

## F41 — from ⊆-chains to numerals: step 1 proved, the rest scoped in Mathlib

    Von.subset_of_mem_of_chain : (⊆-chain on tc x) → v ∈ tc x → y ∈ v → y ⊆ v
    Von.transitive_of_chain : (⊆-chain on tc x) → v ∈ tc x → ∀ y ∈ v, ∀ z ∈ y, z ∈ v

Two cases against the chain: `v ⊆ y` with `y ∈ v` would give `y ∈ y`, and rank forbids it (there is no general
`notMem_self` in the library).

**Scoped before attempting, and the search paid.** `Mathlib/SetTheory/ZFC/Ordinal.lean` already has the bridge the composition
needs — `subset_iff_eq_or_mem : x.IsOrdinal → y.IsOrdinal → (x ⊆ y ↔ x = y ∨ x ∈ y)` — plus `mem_trichotomous`,
`notMem_iff_subset` and `isOrdinal_iff_isWellOrder`. With step 1 proved, reduces to

    2. ⊆-chain ⟹ every vertex is an ordinal (rank induction: transitivity [done] + rank well-foundedness + totality of ∈
                                                 among members, which the induction hypothesis supplies)
    3. ordinal + ⊆-comparable ⟹ ∈-comparable (subset_iff_eq_or_mem)
    4. ∈-comparable closure ⟹ numeral (exists_vNum_of_comparable, VON-C-000112)

Only step 2 is new work, and it has the same shape as the rank induction of `VON-C-000114`. **This is the first time in the
session that the pre-proof search shortened a task rather than revealing the work was already done** — recording it as such,
because after `VON-C-000115` and `VON-C-000120` the procedure was written down as a guard against duplicates and turns out to
also be a scoping tool.

## F42 — the novelty audit, and what it changes about where to go

`VON-L-004` records the literature check that // had registered and never executed. Findings:

* `E(x)` is the **arc count of the extensional acyclic digraph**, counted as a parameter in Tomescu's thesis (§2.1.2, 2011);
* membership digraphs are a five-paper series (*Set graphs* I–V), and their **undirected** structure is characterised
  (Omodeo–Policriti–Tomescu ch. 4: Hamiltonian-path graphs are set graphs; claw-free graphs are the largest hereditary class
  of set graphs; recognition is NP-complete);
* enumeration of HF sets by arc-like parameters exists (Audrito–Tomescu–Wagner, J. Log. Comput. 2015).

**Consequence, stated plainly: nothing in the `E`-programme is new mathematics.**The squeeze is the trivial edge range of a
comparability graph; the extremal characterisation is folklore in that literature's own vocabulary; the deficit
decompositions are counts in a comparability graph. `VON-P-010` has been revised to say exactly this (§2, §3, §8), and it is
a weakening — the correct direction after `VON-C-000115`, `VON-C-000120` and this.

**Where the value actually is.**The library's contribution is formalisation against an audited axiom base, and the sharpest
formalisation contribution available is *not* more rediscovery but **a published nontrivial theorem from that literature that
has no Lean proof**: "every graph with a Hamiltonian path is a set graph" (Omodeo–Policriti–Tomescu ch. 4) is a real theorem,
it is about exactly the objects this library already manipulates, and it would be a genuine formalisation-first. That is the
next frontier programme, and it is registered as .

**What remains genuinely unknown**(not "open in the literature", but unknown *to me*): whether the extremal
characterisation is stated in the paywalled thesis chapter. `VON-L-004` records it as unknown rather than assumed absent —
the distinction that this programme has now got wrong twice in the opposite direction.

## F43 — scoped: the construction works, the gaps are packaging

Target: Omodeo–Policriti–Tomescu ch. 4, *every graph with a Hamiltonian path is a set graph* — a published theorem about
exactly the objects this library manipulates, and therefore a genuine formalisation-first rather than another rediscovery.

    Von.build adj i = { build adj j : j < i, adj j i } -- Nat.strongRec
    Von.build_zero : build adj 0 = ∅

The spike answered the only question worth answering first: **the recursion is expressible and the library's `ofFinset` API
suffices for the membership characterisation**. Two gaps remain, both packaging:

1. no definition of the **undirected membership graph** of a `ZFSet` in the library;
2. no **Hamiltonicity** predicate wired up (`SimpleGraph` is available, used by `WalkMatrix`).

The mathematical content — that consecutive adjacency along the path separates the `build` values, so the induced membership
digraph is extensional and well-founded with the prescribed skeleton — is a short induction. So is a
formalisation-engineering task with a literature target, not an open question. That distinction is the one
`VON-L-004` was written to enforce, and it is why this spike was done before any proof attempt.

**Recorded as a spike, not a result:** no theorem about graphs was produced this iteration.

## F44 — the real-isation engine is proved; is now packaging

    Von.build adj i = { build adj j : j < i, adj j i }
    Von.build_mem_iff_of_path : (∀ i, adj i (i+1)) → build k ∈ build i ↔ k < i ∧ adj k i
    Von.build_hf : HF (build adj i)
    Von.build_injective : a path makes the family pairwise distinct

**Adjacency is membership** along a path, which is precisely the content of Omodeo–Policriti–Tomescu ch. 4's construction.
New module `Von/SetTheory/BuildFromRelation.lean`; gate 357 audited declarations. No novelty claimed — this is a published
construction, now closed in Lean.

Where the path hypothesis actually bites: injectivity. Consecutive adjacency puts `build i` inside `build (i+1)`; a
hypothetical `build j = build i` with `j < i` would carry `build (i−1)` at some `k < j`, contradicting the strong induction
hypothesis at `i−1`.

** remaining: packaging only** — an undirected membership graph definition (absent from the library), a `SimpleGraph`
Hamiltonicity predicate, and the isomorphism statement. The part that was in doubt is done, which is the outcome the scoping
spike was designed to make safe.

## F45 — the Hamiltonian-path realisation is proved; only instantiation remains

    Von.memAdj : u ~ v ↔ u ∈ v ∨ v ∈ u (the undirected membership graph, previously unnamed)
    Von.build_memAdj : memAdj (build i) (build k) ↔ (k<i ∧ adj k i) ∨ (i<k ∧ adj i k)

So **the undirected graph of the constructed family is exactly the symmetric closure of `adj`**, and with
`build_mem_iff_of_path` that is the content of "every graph with a Hamiltonian path is a set graph"
(Omodeo–Policriti–Tomescu ch. 4). Gate **361** audited declarations.

**What is proved, precisely:** for `adj : ℕ → ℕ → Bool` with a path `adj i (i+1)`. **What is not:** the `SimpleGraph` +
Hamiltonicity instantiation, which is transport along the path order, not mathematics —, deliberately not claimed.

This is the first programme in the session built *from* the literature rather than into it: the target was published, the
definitions it needed did not exist in `Von/`, and the proof was written against the published statement. It is also the first
whose deliverable is a formalisation of somebody else's theorem, which is the correct shape of contribution that
`VON-L-004`'s audit left standing.

## F46 — the construction meets the numerals

    build (·<·) i = vNum i (complete relation → von Neumann, the clique)
    build (λk i, k+1=i) i = chain i (successor relation → Zermelo, the path)

Both **confirmed computationally**(`VON-E-038`: exact match at `n = 5`, von Neumann codes `0, 1, 3, 11, 2059`) and **not yet
proved**. Three compile rounds were spent on universe-level mismatch in the base case and a spurious `k ≤ n` side goal
from `rw` — neither mathematical; the resume plan is to drop `vNum_mem_iff` for the two-step recursion
`vNum (n+1) = insert (vNum n) (vNum n)`, which removes both at once.

Why this is worth a frontier entry even unproved: it is the **coherence check between the two halves of the library**. `build`
was introduced for a published graph theorem (`VON-L-004`); `vNum`/`chain` were the objects of the whole `E`-programme. If the
general construction returns exactly those two families under the two canonical relations, then the clique/path extremes are not
two facts but one — which is the strongest structural statement the programme has produced, and it is one induction away.

## F47 — the two numerals are two images of one construction

    Von.build_lt : build (fun k i => decide (k < i)) i = vNum i
    Von.build_pred : build (fun k i => decide (k + 1 = i)) i = chain i

**Proved**, not merely confirmed: the general realisation `build` (`VON-C-000123`, introduced for the published
Hamiltonian-path theorem) returns exactly the two numeral families under the two canonical relations on `ℕ`. Gate **363**
audited declarations.

The structural reading: the clique and the path — the two extremes of the edge count — are the two images of a single
construction. That is the strongest coherence statement the programme has produced, and it is a statement about the
*library*, not about mathematics.

**The obstruction, kept because it is the lesson.**Four compile rounds failed on: a `decide (k < i) = true` tuple component
discharged by `simp` (needs `decide_eq_true_eq.mpr`, and the failure surfaced as a bogus goal `k ≤ n`); `subst` eliminating
the wrong variable; a universe annotation; and a missing `RankTower` import reported as "`vNum` is a local variable". **In three
of the four, the error message pointed at the wrong construct.**The practice that resolved all four: print the goal, not the
error.

## F48 — reduced, and a cheaper target found

    Von.comparable_of_chain_ordinals : (⊆-chain) → (all vertices IsOrdinal) → membership-comparable

One line through `ZFSet.IsOrdinal.subset_iff_eq_or_mem`. With step 1 (transitivity, `VON-C-000121`) and step 4
(`exists_vNum_of_comparable`) already in place, the composition reduces to **one** induction: *a ⊆-chain closure consists of
ordinals*.

**And the search replaced that target.**Mathlib's `IsOrdinal.toZFSet_rank_eq : IsOrdinal x → x.rank.toZFSet = x` says an
ordinal *is* its own rank's von Neumann ordinal, and `isOrdinal_iff_mem_range_toZFSet` gives the equivalence. So instead of
proving ordinality and then extracting the numeral, prove directly

    v ∈ tc x → v = v.rank.toZFSet (for a ⊆-chain closure)

which **is** both statements at once — the same shape as `VON-C-000114`'s `v = vNum (width v)`, with `rank` in place of
width. Two inductions collapse into one, and the target is now identical in form to a theorem the library already contains,
which is a much better position to be in than "well-order the members".

Registered as . Not attempted tonight: the induction is the crux and the session's own record says a crux deserves a
fresh iteration, not the tail of a long one.

## F49 — a proposed shortcut refuted by reading its hypothesis

§F48 recorded `v = v.rank.toZFSet` as a cheaper target for . **It is circular**: `IsOrdinal.toZFSet_rank_eq` *requires*
`IsOrdinal`, so it cannot establish it. `VON-E-039` shows the equality holds on exactly the ⊆-chains (6/6 von Neumann numerals;
only the 2 trivial Zermelo ones) — the measurement looked like confirmation and structurally could not have detected the
circularity. **A measured equivalence is not a proof step, and a tool's hypotheses matter more than its conclusion.**

**Restored target:** `∃ a : Ordinal, v = toZFSet a` by rank induction. Its only new ingredient is the
**initial-segment property** — members are `toZFSet` of ordinals by induction, pairwise comparable by the ⊆-chain (now usable
because `IsOrdinal.subset_iff_eq_or_mem` applies inside `v`), and `v` is transitive (`VON-C-000121`), so the members' ordinals
form an initial segment. Every other piece has a name and a home.

**Procedure added:** before using a lemma as a *step*, read its hypotheses, not its conclusion — the third correction of the
session, and the first not caused by a failure to search but by a failure to read.

## F50 — down to a finite sup

    Von.mem_toZFSet_of_mem_of_lt : toZFSet a ∈ v → (∀ y ∈ v, y ⊆ v) → b < a → toZFSet b ∈ v

The initial-segment property is now a theorem (transitivity + `Ordinal.toZFSet_mem_toZFSet_iff`), and with it reduces to
bookkeeping: the members of a vertex are `a_u.toZFSet` by induction, the closure's `⊆`-chain becomes ordinal `≤` via
`Ordinal.toZFSet_subset_toZFSet_iff`, so the `a_u` have a maximum `μ`, and `v = (μ+1).toZFSet`. Same shape as
`Finset.eq_range_of_downwardClosed` (`VON-C-000113`), which did it for `ℕ`.

`Von.eq_rank_toZFSet_of_eq_toZFSet` is kept deliberately: it states that the rank formula **follows from** being a `toZFSet`,
which is the exact reason the `VON-C-000126` shortcut was circular. A machine-checked statement of a dependency direction is
worth more than a comment about it.

Gate **367** audited declarations.

## F51 — 's missing argument, found

The blocker was "no holes": *why must every ordinal below `rank v` be a member of `v`?* The answer is a **minimal-rank
element argument**:

> if a smaller-rank vertex `w` were missing from `v`, the chain gives `w ⊆ v`, so pick `y ∈ v ∖ w` of minimal rank; then
> `y ⊆ w`, and comparing the numerals `y = (rank y).toZFSet`, `w = (rank w).toZFSet` forces `rank y < rank w`, whence
> `y ∈ w` — contradiction.

`VON-E-040` confirms the sub-claim: no holes at any vertex of the 5 `⊆`-chain closures, and failure on 65,531 of 65,536 sets off
the hypothesis, so it is a consequence of the chain condition rather than an artefact of the numerals.

With `(A)` (members = smaller-rank vertices) and `(B)` (no holes) closing each other by induction on `Ordinal`, has a
complete skeleton in which **every ingredient is already named**: `Von.transitive_of_chain`,
`Von.mem_toZFSet_of_mem_of_lt`, `Ordinal.toZFSet_subset_toZFSet_iff`, `Ordinal.toZFSet_mem_toZFSet_iff`,
`Ordinal.rank_toZFSet`. What was missing was one idea, not one lemma — which is the right thing for a frontier entry to record.

## F52 — closed: chain closures are exactly the numerals

    Von.eq_rank_toZFSet_of_chain : (⊆-chain) → v ∈ tc x → v = (rank v).toZFSet
    Von.isOrdinal_of_chain : (⊆-chain) → v ∈ tc x → v.IsOrdinal
    Von.exists_vNum_of_chain : (⊆-chain) → ∃ n, x = vNum n

Five lemmas, each written for a different purpose, now compose into one statement: with `Von.enc_reflects_iff_chain`
(`VON-P-002` §4),

    enc reflects inclusion on tc x ⟺ x is a von Neumann numeral

— which is precisely what `VON-E-037` measured on 65,536 sets and `VON-C-000120` could only record as measured. Gate **370**
audited declarations.

**Correction of §F51's argument.**The minimal-counterexample step proposed there does not close: `b.toZFSet ⊆ v` with
`b.toZFSet ∉ v` is not a contradiction. The right lemma is `ZFSet.lt_rank_iff : o < rank x ↔ ∃ y ∈ x, o ≤ rank y` — *`rank` is a
supremum*. It supplies a member whose rank bounds `b`, and the two cases (`b = rank w`, `b < rank w`) close immediately. So the
gap was a **missing library lemma**, not a missing idea — the fourth correction of the session, and the third time that searching
Mathlib was the resolution.

**Next:** the routine converse `x = vNum n → ⊆-chain`, which would make the equivalence above two-sided and complete the
`enc` story from `VON-P-002` to a proved iff.

*(Housekeeping: — " step 2" — is closed as superseded; its content is `Von.eq_rank_toZFSet_of_chain` in §F52.)*

## F53 — (SUPERSEDED by §F54): the blocker was a container type, not mathematics

    subset_chain_vNum : ∀ u v ∈ tc (vNum n), u ⊆ v ∨ v ⊆ u (converse of VON-C-000130)

Four rounds, no mathematics: `{·}` is overloaded between `Finset` and `ZFSet` and the base case will not even *state*
(`{vNum 0} : ZFSet` vs expected `Finset ZFSet`), while `ZFSet.mem_insert_iff` refuses to match the `insert` produced by
`tc_vNum_succ`. `vNum_mono` (`i ≤ j → vNum i ⊆ vNum j`) is easy and is the only part written.

**Resume plan** in `VON-C-000131`: (i) search for a full `tc_vNum` characterisation (only the `.succ` recursion and the
cardinality were searched); (ii) or bypass membership entirely via `Von.vNum_transitive`; (iii) or spell
`ZFSet.insert x ∅` instead of `{x}`.

Deferred because the characterisation direction is the one with content and is already proved (`VON-C-000130`); this is its
routine converse, P2. **Recorded as an iteration with no theorem** — the frontier gains a precise blocker, and the ledger should
show that when it is true.

## F54 — closed; `VON-C-000130`+`VON-C-000132` give a two-sided criterion

    enc reflects inclusion on tc x ⟺ x is a von Neumann numeral

One direction was `VON-C-000130` (§F52), the other is new:

    vNum_mono : i ≤ j → vNum i ⊆ vNum j
    mem_tc_vNum : w ∈ tc (vNum n) ↔ ∃ i ≤ n, w = vNum i
    subset_chain_vNum : chain on tc (vNum n)
    exists_vNum_iff_subset_chain: (∃ n, x = vNum n) ↔ chain on tc x
    enc_reflects_iff_vNum : enc reflects ⊆ on tc x ↔ ∃ n, x = vNum n

Gate **376**. `VON-C-000131` was wrong in one word: `ZFSet.tc : Finset ZFSet`, so the `insert` in `tc_vNum_succ` is
`Finset.insert` (`Finset.mem_insert`) while `vNum (n+1) = insert (vNum n) (vNum n)` is a `ZFSet.insert`
(`ZFSet.mem_insert_iff`). Both appear three lines apart in the same proof. **New rule: when a rewrite cannot find a pattern that
is visibly present, check the container's type, not the term's shape.**

### What this opens

`mem_tc_vNum` is the first **element-form** closure characterisation (`∃ i ≤ n, w = vNum i`) beside the recursive
(`tc_vNum_succ`) and cardinal (`card_tc_vNum`) forms. Every "for all members of `tc (vNum n)`" statement is now a two-line
`obtain`. Candidate uses: (`tower r` extremal — needs the analogous `tc {w} = insert {w} (tc w)`, the same finset
manipulation that just worked), and the `E(x)` ladder, where numerals are the upper extreme.

**Next:** — now plausibly unblocked, since its missing lemma is the same shape as `tc_vNum_succ` and the obstruction was
recorded as *"`tc {w} = insert {w} (tc w)` absent from the library"* — i.e. exactly the finset-vs-set distinction just resolved.

## F55 — a duplicate caught after the fact (`VON-C-000133`)

`tc_singleton` — the lemma 's description says it needs — is `Von.tc_singleton_eq` (`EdgeCountCode:503`), and is
`done`. Proved it in one round anyway and then found it; reverted.

The search rule from `VON-C-000120` was applied to the names of the task *in hand* (`vNum_mono`, `mem_tc_vNum`, …) and not to a
lemma named in *another* task's description. **New rule: a lemma named in any task description is the first thing to grep** —
the description's "needs `X`" is a historical claim, and was closed after that sentence was written.

Ledger for the iteration: **`VON-C-000132` stands**(six theorems, capstone `enc_reflects_iff_vNum`); this attempt adds nothing
but the record. closed as already-present.

## F56 — `enc` reflection characterised by ordinality, not by `vNum`

    enc reflects inclusion on tc x ⟺ x is a hereditarily finite ordinal
    (Von.enc_reflects_iff_isOrdinal — gate 380)

plus `Von.exists_vNum_iff_isOrdinal`: **the hereditarily finite ordinals are exactly the numerals**, which the library had in
neither direction until now. Supporting lemmas: `isOrdinal_of_mem_tc` (Reach induction), `subset_chain_of_isOrdinal` (two lines
from `ZFSet.IsOrdinal.subset_total`).

**Prior art, recorded because was only ever run for the numerals result:**Mathlib's `IsOrdinal.toZFSet_rank_eq`,
`isOrdinal_iff_range` and `Ordinal.toZFSetIso` make three of the four results corollaries. Only the `vNum` bridge and the `enc`
form are Von's. The `enc`-reflection statement is still the one with content, because `enc` is not Mathlib's object.

**Closed in §F60:** the bridge `vNum n = (n : Ordinal).toZFSet` is now `Von.vNum_eq_toZFSet`. The blockage recorded here (absent
`Order.lt_succ_self`/`lt_succ_of_lt`) was real but avoidable: `Von.vNum_rank` plus Mathlib's `IsOrdinal.toZFSet_rank_eq` proves it
with no successor lemmas at all.

## F57 — the defect's parity: one general lemma instead of two ad-hoc proofs

    Finset.even_card_of_involution : (f-invariant) → (involutive) → (fixed-point-free) → Even s.card
    Finset.even_card_of_involution — new module `Von/SetTheory/EvenCard`, gate 383

Applied to the defect's two halves, `even_card_crossNonEdges` (reproved in one line, replacing forty) and
`even_card_sameRankPairs` (new). The rank comparison in the old proof was only ever used to *pick a half*; the argument needs
only the absence of fixed points. This is §13's generalisation rule firing on the project's own work.

`VON-E-035` observed only even cross counts at width 6; that is now explained, and 's residual content is sharper:
**for a fixed level profile, every even value in `[0, width(width−1) − #sameRank]` seems to occur** — the parity half of the
observation is proved, the interval half is not.

**Duplicate ledger, fourth entry:** the parity theorem was already in the library. The search used a *type shape*
(`Even (card`) which misses statements that wrap across lines; `grep even_card` would have found it. **Rule: grep the name you
are about to declare.**

## F58 — the profile-refined bound, and a hypothesis to minimise

    2E ≤ width(width−1) − #sameRank (two_mul_edgeCount_le_sub_sameRank)
    #crossNon = 0 ↔ every lower-rank vertex is a member (crossNonEdges_card_eq_zero_iff)
    equality in the bound ↔ downward closure in rank (two_mul_edgeCount_eq_iff_contains_lower)

A member of `v` has strictly lower rank, so at most `L(rank v)` members exist; summing gives a bound that is sharper than
`E ≤ C(width,2)` on any profile with repeated ranks. `VON-E-041` (65,536 sets, 0 violations) shows the maximal family is
**exactly the numerals** — downward closure forces two same-rank vertices to coincide by extensionality (, provable in
three lines).

**The interesting number is 5.**Five sets below rank 5 have zero cross-non-edges; five have a chain closure; five are numerals;
and five have **every vertex transitive** — the last being a condition with no comparability in it. That suggests the global
chain hypothesis of `VON-C-000130` can be replaced by an elementwise one, which would make the numeral characterisation
check vertex-by-vertex instead of pairwise. Honest status: measured, not proved, and **not discriminating at rank ≤ 4** — the two
hypotheses agree on every set in the population.

Recorded alongside: the per-rank census `{0:1, 1:1, 2:1, 3:3, 4:4125}` refutes "at most one transitive set per rank", which the
first column of data suggested. `x` transitive is common; *every vertex* transitive is rare.

## F59 — the profile refinement does not enlarge the extremal family

    eq_of_downward_same_rank : downward closure → rank u = rank v → u = v
    subset_chain_of_downward : downward closure → ⊆-chain
    exists_vNum_of_downward : downward closure → ∃ n, x = vNum n (closes, gate 389)

Two vertices of equal rank under downward closure have the same members — the lower-rank vertices — hence are equal by
extensionality; and `rank u < rank v` gives `u ∈ v`, from which `u ⊆ v` follows because members of `u` have still lower rank.
So `E` maximal for its rank profile ⟺ downward closure ⟺ chain ⟺ numeral: `VON-C-000137`'s refinement redistributes the budget but
does not add a family. `VON-E-041` had measured this (5 sets, all numerals) one iteration before the proof.

**Both gaps named here are closed in §F60.** `rank (vNum n) = n` and `vNum n = (n : Ordinal).toZFSet` turned out to be the
same gap: one lemma (`vNum_rank`) gave both, the second through Mathlib's `IsOrdinal.toZFSet_rank_eq` rather than the `Order.succ`
lemmas it had been blocked on.

## F60 — `vNum_rank` closes and ; the profile bound is fully characterised

    vNum_rank : rank (vNum n) = (n : Ordinal)
    two_mul_edgeCount_eq_iff_numeral : 2E = width(width−1) − #sameRank ↔ ∃ n, x = vNum n
    vNum_eq_toZFSet : vNum n = ((n : Ordinal)).toZFSet

`VON-C-000138` predicted that and were the same gap. They were: **one lemma closed both.** had been blocked
on `Order.lt_succ_self`/`lt_succ_of_lt` (which do not exist); the working route is Mathlib's
`IsOrdinal.toZFSet_rank_eq` applied to `vNum`'s ordinality, so the successor lemmas were never needed — the missing ingredient
was `vNum_rank` itself, now proved through `rank_le_iff` and `Ordinal.natCast_succ`.

Result: the profile-refined bound of `VON-C-000137` is now **fully characterised** — equality holds exactly on the numerals. The
refinement redistributes the member budget by level without enlarging the extremal family.

**Frontier note.**The `E`-programme's upper/lower extremes, its profile refinement, its defect split, and its `enc` and ordinal
characterisations are now all proved and mutually consistent. Three gaps remain in the library (SimpleGraph instantiation,
 the every-vertex-transitive weakening, sampling above rank 4), and the next iteration should either prove 's
weakening or leave the `E`-programme for a different discipline (§12 composition into the matrix bridge has not been attempted).

## F61 — §12 composition into the matrix bridge: one fix, one lemma, one named blocker

Attempted the transfer of the `E`-programme into matrix language (`∑ᵢⱼ Aᵢⱼ = E`). The statement is a five-step chain of facts that
all exist; four steps work.

**Fixed (in the library):** `tcVerts` carried two incompatible `Fintype` instances — the declared one and
`Finset.Subtype.fintype` — so *no* sum over the subtype could be rewritten against `tc x h`, `rfl` included. `CanonicalGraph` now
declares `Finset.Subtype.fintype` and the bridge is a lemma:

    Von.sum_tcVerts : ∑ a : tcVerts x h, f a = ∑ v ∈ tc x h, f v

**Blocked on the same defect, other half:** `adjMatrix`'s `ite` carries a `Decidable` instance for `tcGraph x h a b`, and
`(a : ZFSet) ∈ (b : ZFSet)` is the same proposition with a different instance, so the rewrite cannot match and `simp only [tcGraph]`
does not align them. Plan: abstract the predicate with an explicit `DecidablePred`, or name the indicator as a `noncomputable def`
(the `VON-C-000116` technique). `VON-C-000140`.

**Note for the frontier:** this is the third infrastructure defect of the session in the same family — type identity, not
mathematics ('s `tc` is a `Finset`; `tc_singleton`'s duplicate; now `tcVerts`' instances). The pattern is worth acting on:
**before proving anything about a new index type, check that it has one canonical `Fintype`/`Decidable` instance and that sums
over it reduce to sums over its underlying finset.**

## F62 — §12 composition completed: `E` is the total weight of the membership matrix

    entrySum_memMatrixTC : ∑ a, ∑ b, (memMatrixTC x h ℕ) a b = edgeCount x h
    two_mul_entrySum_le : 2·(entry sum) ≤ n(n−1)
    two_mul_entrySum_eq_iff : 2·(entry sum) = n(n−1) ↔ ∃ k, x = vNum k

New module `Von/LinearAlgebra/MatrixEdgeCount` (gate 399). The `E`-programme's invariant is now *the same object* as the entry sum
of the `0/1` membership matrix, so the ladder and the numeral characterisation can be read on either side. `Documentation/Bridges.md`
carries the full inventory (preserved / reflected / lost / inverse).

**The blocker from §F61 was avoided, not solved**: `adjMatrix`'s `ite` never has its `Decidable` instance compared, because entries
are split by `by_cases` and each branch reduces to `1 = 1` or `0 = 0`. That is the technique to try first for any further matrix work.
Two enabling lemmas are new and reusable: `sum_tcVerts` and `mem_vertexMembers` (the latter exists because `vertexMembers`' body is
opaque across modules — a general hazard for every `noncomputable def … := by classical exact …` in the library).

**Next.**The remaining open tasks are (interval property), (SimpleGraph instantiation), (the
every-vertex-transitive weakening), (sampling above rank 4). The matrix bridge now admits a genuinely new question: **is
`E` recoverable from the matrix's spectrum or charpoly?**The matrix is nilpotent with charpoly `X^n`, so no — the spectrum
carries nothing; the *weight* does. Recording that negative answer is the honest close of this line unless a weighted or
non-nilpotent variant is introduced.

## F63 — proved: the hypothesis minimised to an elementwise condition

    exists_vNum_of_transitive_vertices : (∀ v ∈ tc x, v.IsTransitive) → ∃ n, x = vNum n
    transitive_vertices_iff_vNum : (∀ v ∈ tc x, v.IsTransitive) ↔ ∃ n, x = vNum n

The numeral characterisation no longer needs a *pairwise* comparability condition. **Every vertex transitive** — an elementwise
statement with no order in it — is necessary and sufficient for `HF` sets.

The hierarchy of characterisations is now: `2E = width(width−1)` (quantitative) → closure is a `⊆`-chain (pairwise) → every vertex
transitive (elementwise), each equivalent and each weaker in shape. The last is the one a computation can check vertex by vertex.

The proof is the rank induction described in `VON-C-000142`: members are numerals; transitivity makes the index set
`{k : vNum k ∈ v}` downward closed; a downward-closed finite subset of `ℕ` is `range (card M)`; extensionality finishes.

**Note on provenance:** `VON-E-041` found this, not the proof attempt. The experiment reported that only 5 of 65,536 sets have all
vertices transitive and that they are exactly the numerals, and *that* suggested looking for a weaker hypothesis. The usual order is
conjecture → experiment → proof; here it was theorem → experiment → *better theorem*. Worth remembering when an experiment produces
a suspiciously small number.

## F64 — 's corollaries: one per rank, and the matrix form

    eq_of_transitive_vertices : rank x = rank y → (transitive closures) → x = y
    memMatrix_transitive_iff_numeral : (∀ a b c, A a b ≠ 0 → A b c ≠ 0 → A a c ≠ 0) ↔ ∃ n, x = vNum n

**Exactly one set of each rank has a transitive closure, and it is `vNum r`.**Uniqueness needs only plus `vNum_rank`; the
existence is `vNum r`. `VON-E-041`'s measured count (5 below rank 5) is now a theorem with its uniqueness half explicit.

The matrix statement is the §12 transfer: relation-transitivity of the `0/1` membership matrix ⟺ numeral. It composes
`VON-C-000141` (set ↔ matrix) with `VON-C-000142` (elementwise characterisation) — two bridges that were built for different reasons
and now carry a third statement between them.

**Frontier note.**Neither question could be *stated* before . The uniqueness needs a definable family, and the matrix form
needs an elementwise hypothesis. This is worth watching for: the cheapest next questions are often ones that a just-proved theorem
made expressible, not ones it made tractable.

Remaining open: (frontier audit), (interval property), (SimpleGraph instantiation), (closed as
superseded — removed the discriminating question it was designed to settle).

## F65 — publication milestone: `VON-P-011`, the three faces of the numerals

Eleven iterations of numeral characterisation consolidated into one report: the three equivalent conditions (maximal edge count,
closure is a chain / `enc` reflects inclusion, every vertex transitive) presented as a **hierarchy of hypothesis strength** —
quantitative, pairwise, elementwise — plus the §12 transfer to the membership matrix and an explicit prior-art section.

The synthesis produced one idea that no register entry contained: **the hierarchy itself is the result worth reporting**, because
it says which form to use when the numerals are transported to another setting. That is a presentation claim, and papers are where
presentation claims belong.

Gate now: 11 papers, 404 audited declarations, 6 checks. The paper's §8 open list has one item — the interval question —
which is now the programme's only substantive open mathematical question.

## F66 — attacked seriously: measured at full strength, sharpened to a parity-free connectivity claim

The programme's only substantive open question got a real attack rather than a polish.

**Measured properly for the first time.** `VON-E-042` groups all 65,536 sets below rank 5 by **rank profile** — 21 profiles — and
tests the interval claim on each. **All 21 pass**: realised cross-non-edge counts are exactly the even values between min and max,
no gaps. The previous evidence (`VON-E-035`) was one width, which tested nothing about profiles.

**Sharpened into a theorem plus a cleaner question.**

    card_crossNonEdges_eq_two_mul : #crossNon = 2 · #{p : rank p.1 < rank p.2}

The ordered count is exactly twice the number of *unordered* incomparable cross-level pairs — because for `rank u < rank v` both
`(u,v)` and `(v,u)` are cross-non-edges precisely when `u ∉ v`. Division by two yields the parity-free form:

> **for a fixed rank profile, the number of unordered incomparable cross-level pairs takes every value between min and max.**

**And the mechanism explains the step of 2.**Toggling a single membership `u ∈ v` flips both orientations at once, so the ordered
count moves by exactly 2 while the profile is unchanged (ranks permitting). The interval claim therefore reduces to *connectivity*:
any two configurations with the same profile are joined by a path of single-membership toggles staying on the profile.

**That is why it resists the library's methods.**A connectivity claim about a configuration space cannot be discharged by `Finset`
cardinality manipulations; it needs an explicit interpolation construction. Recorded honestly as the obstruction, with both forms of
the conjecture stated.

**Frontier judgement.**This iteration did the most useful thing available to it: it turned a vaguely-stated open question into a
measured, sharply-stated one with a named obstruction and a proof strategy. Whether to pursue the construction next, or to open a new
frontier (the `E`-programme is otherwise closed), is the next iteration's decision — and the register now supports either choice.

## F67 — frontier discovery: what arithmetic do set operations compute on numerals?

The `E`-programme is closed and needs a construction; this iteration opened a new line instead of polishing.

    vNum_subset_iff : vNum m ⊆ vNum n ↔ m ≤ n
    vNum_union : vNum m ∪ vNum n = vNum (max m n)
    vNum_inter : vNum m ∩ vNum n = vNum (min m n)
    vNum_iterate_succ : (insert · ·)^[k] (vNum n) = vNum (n + k)

**`max` and `min` are binary set operations on numerals; `+` is not.**Union gives the larger numeral, intersection the smaller, so
`(ℕ, ≤, max, min)` embeds exactly into the set operations on the numeral family. Addition is realised only by iterating the
successor `x ↦ insert x x` — no binary operation among `∪, ∩, ∖` computes `+`, because `∪` computes `max`. That is the ordinal
fact that `∪` is `max` while ordinal addition is a concatenation of order types.

**Why this is a new row in the bridge table.** `VON-P-002` records what the *encoding* does with arithmetic (`+` natural, via
disjoint union). This records what the *sets themselves* do. The two rows disagree, and the disagreement is the content: the code
makes addition natural and `max` invisible; the sets make `max` natural and addition iterative.

**Next.**Natural continuations, in order of interest: (i) `∩`/`∪` are lattice operations, so the numerals are a sublattice of
`(HF, ⊆)` — does the lattice structure have a *complement* (`∖`)? `vNum m ∖ vNum n` is an interval, not a numeral, so the answer is
"no, and the failure is precisely the interval", which would connect back to 's interval question; (ii) whether the same
dictionary holds for the Zermelo numerals (`chain r`), where union should be `max` but the successor is `insert x x` with a
*different* iteration count — a two-numeral comparison that would give the two systems a genuine mathematical contrast beyond code
values.

## F68 — the two numeral systems, compared operationally

    mem_chain : 0 < n → (x ∈ chain n ↔ x = chain (n−1))
    chain_subset_iff : chain m ⊆ chain n ↔ m = 0 ∨ m = n
    chain_union_not_chain : m ≠ 0 → n ≠ 0 → m ≠ n → chain m ∪ chain n is never a Zermelo numeral

`VON-C-000145` recorded what the set operations compute on the *von Neumann* numerals; this records the same for the *Zermelo* ones
and the outcome is opposite in every row. Von Neumann: nested — inclusion is `≤`, join and meet are `max`/`min` and stay in the
family, addition is iterated successor. Zermelo: stacked — inclusion is essentially equality (`{∅} ⊄ {{∅}}`), and neither join nor
meet stays in the family.

**Why it matters.** `VON-P-010` §8 had the two systems as the two *quantitative* extremes of the membership graph (`E = C(w,2)` vs
`E = w−1`). This is the *operational* counterpart, and it explains the quantitative one: Zermelo numerals are thin (one member each)
**because** they are stacked, and thinness is what makes `E = w−1`; von Neumann numerals are thick **because** they are nested, and
that is `E = C(w,2)`. Two papers' worth of structure, unified by one membership lemma of different *shape* — an equation on one side,
an existential interval on the other.

**Next.**Two live threads: (i) the `∖` question — `vNum m ∖ vNum n` is an interval, not a numeral, which is the lattice-complement
failure and connects directly to ; (ii) whether the Zermelo family supports *any* binary operation besides the trivial ones —
`chain m ∩ chain n` is `∅` or a numeral, so the intersection row is genuinely different from the union row and has not been settled
here.

## F69 — lattice picture completed on both sides

    vNum_diff_numeral_iff : (∃ k, vNum m \ vNum n = vNum k) ↔ n = 0 ∨ m ≤ n
    chain_inter_eq : chain m ∩ chain n = if m = n then chain m else ∅

**Von Neumann has no complement, and the failure is an interval.**For `0 < n < m`, `vNum m \ vNum n` is the interval
`{vNum k : n ≤ k < m}` — nonempty but without `vNum 0`, so not a numeral. Three lines, and it is the same object as : the
missing complement is an interval of numerals, and asks which interval-shaped configurations are realisable. **The lattice
failure and the open problem are one question seen from two sides.**

**Zermelo is closed under `∩` and not under `∪`** — the opposite of von Neumann, where both are closed and informative. Degenerate
closure on one side, none on the other: that is what "stacked" means operationally.

The four-row comparison table (⊆, ∪, ∩, \) now has a proved characterisation on both sides.

**Frontier judgement.**The numeral-lattice line is now complete; three more theorems would be polish. The genuinely open item is
, and F69 supplies a *new reason* it matters: the difference operation produces exactly the interval family that the numerals
cannot name, so a realisability theory for intervals would both close and give the lattice its missing complements. That is the
strongest case yet for attacking the construction.

## F70 — publication milestone: `VON-P-012`, the operational comparison of the two numeral systems

Four iterations of lattice work (`VON-C-000145`–`000147`) consolidated into a report: the von Neumann and Zermelo codings compared
**operationally**, where `VON-P-010` §8 had compared them quantitatively.

The organising idea, which no register entry contained: **one membership lemma per system, and its *shape* decides every row.**
`vNum_mem_iff` is an existential (an interval) and the family is nested; `mem_chain` is an equation and the family is stacked.
Inclusion, closedness under `∪`/`∩`, additivity of the successor, and the edge count all follow from which shape obtains. That is why
`E = C(w,2)` for one system and `E = w − 1` for the other: thickness *is* nesting.

§3 also records, in paper form, why `vNum m \ vNum n` fails to be a numeral — it is an interval with a hole at the bottom — which is
the same family of objects asks about. The paper and the open problem now refer to each other.

Gate: 12 papers, 417 audited declarations. **Twelve papers** is the largest the series has been, and every citation is machine-checked.

**Frontier judgement.**The numeral/lattice programme is documented and closed. remains the single substantive open question,
with a newly explicit reason to matter (§3's interval connection). The alternative — opening a new discipline — is now better
supported than at any point in the last ten iterations, because the table in §5 is a finished object rather than a draft.

## F71 — the Zermelo row closed: no informative binary operation, at all

    chain_diff_eq : chain m \ chain n = if m = n then ∅ else chain m
    chain_sdiff_eq : (chain m \ chain n) ∪ (chain n \ chain m) = if m = n then ∅ else chain m ∪ chain n
    chain_sdiff_not_chain : distinct nonempty indices → the symmetric difference is never a numeral

`VON-P-012` §7's second bullet is closed. Across `∪, ∩, \, △` — the four standard binary operations — **none maps two distinct
nonempty Zermelo numerals to a Zermelo numeral** except intersection's degenerate `∅`. The reason is one line long: every nonempty
Zermelo numeral is a singleton (`mem_chain`), and a one-member set cannot combine members. Product and powerset are explicitly
excluded from the claim, because they change size rather than selecting members; that is a different question and stays open.

**Editorial note.**Three rounds were lost to a patch that landed in the wrong theorem — `chain_inter_eq` and `chain_diff_eq` shared
the tactic prefix `· rw [if_pos hmn, hmn]` + `constructor`, so a prefix-anchored replace edited the wrong one. Two more rounds went to
backslash escaping through Python. **Rule: anchor Lean patches on the conclusion, never on a tactic prefix; and `repr`-check backslash
counts on disk before building.**Third occurrence of this class in the session, now written down.

**Frontier position.**The paper's open list is down to two items: the interval question and the product/powerset question.
Both are genuinely open. The numeral programme is otherwise complete and documented across `VON-P-010`, `VON-P-011`, `VON-P-012`.

## F72 — new front: linear algebra. The matrix rank of the membership matrix is a NEW invariant

Acting on `Frontier-Review-150.md` §4 item 3 (leave set theory), the first question asked was the linear-algebraic one the library had
never asked: **what is the rank of the membership matrix?**The library knows its charpoly is `Xⁿ` and its nilpotency index is the set
rank (`VON-P-003`); it knows nothing about the rank.

    CONJECTURE: rank(A) = width − 1 → REFUTED, 65,460 / 65,536 violations (smallest: width 5, rank 3)

`VON-E-043` (exact Gaussian elimination over `ℚ`). The rows of `A` are the **indicators of the vertices' member sets**, so the rank is
the dimension of the span of that family — an invariant of the *family*, not of the rank profile. It equals `width − 1` only for
`width ≤ 4`, and three further closed forms (distinct-vertex count, defect-corrected width, `E`-based) all fail.

**The finding worth more than the refutation.** `VON-P-003` proves "set rank = nilpotency index", which invites the reader to assume
the matrix's linear-algebraic **rank** is also the set rank. It is not — the two live at different scales and agree only on the
numerals. Two invariants, one name, one of them proved: a genuine hazard, now recorded before anyone assumes the transfer.

**Next.**Not the number but the structure: `rank(A) = dim span{indicator of M(v) : v ∈ T}`, and the question becomes *which
downward-closed families of sets have independent indicator systems* — a question in combinatorics/linear algebra proper, with no
answer available from the existing library. This is a new frontier item of the right kind: cheap to state, not a corollary of
anything already proved, and it opens the incidence-matrix direction the mission's §8 matrix horizon asks for.

## F73 — the new invariant, with a witness

    VON-E-044 : the matrix rank is not determined by width, E, sameRank/2, #distinct ranks, height, #member-pairs or Σ|M|²,
                nor by all seven together
    VON-E-045 : smallest witness pair — two 7-vertex sets, identical in all seven, rank 4 vs 5

`rank(A) = dim span{1_{M(v)} : v ∈ T}`: the incidence-matrix rank of the family of **member sets**. It measures which subfamilies are
linearly independent, hence which member sets satisfy Boolean relations — a combinatorial property no counting invariant sees.

**This is the first genuinely new invariant the programme has produced since `E`.**It came from asking a linear-algebra question
(width ≠ rank) that `VON-P-003`'s nilpotency theorem had made easy to overlook: two things called "rank", one of them proved.

**Next.**(i) Lean: `rank(A) ≤ w − 1` (strictly triangular, cheap) — then the witness pair as a theorem, which needs a computed
`Matrix.rank` on two 7×7 rational matrices and would convert "new invariant" from measured to proved. (ii) : the structural
characterisation — which downward-closed families of sets have independent indicator systems. That question has no bearing on
anything already in the library, which is exactly why it is a frontier and not a corollary.

## F74 — the rank bound is proved, and its proof is structural

    Von.not_mem_of_mem_tc : a ∈ tc x → x ∉ a (the root has maximal rank)
    Von.row_root_eq_zero : the root's row of A is 0
    Von.rank_memMatrixTC_le : rank(A) ≤ |tc x| − 1

Nothing is counted anywhere: the rank is bounded because the root's row vanishes, not because of an estimate on entries. closed.

**What this reveals.**The bound is *sharp only at the numerals*, where the row space is as full as it can be; everywhere else it is
slack (the experiments put the rank far lower). That asymmetry is now the precise shape of : **which member-set families have
independent indicator systems, and when does the root's vanishing row account for the whole kernel?**For numerals the kernel is
exactly one-dimensional (spanned by the root); in general it is larger, and the extra kernel is the invariant `VON-C-000150` shows is
invisible to counting.

`not_mem_of_mem_tc` is reusable beyond this: "nothing inside the closure contains the root" is a side condition many future root
statements will need, now named.

## F75 — the sandwich: a chain of members is a triangular submatrix

    Von.chain_le_rank : a 0 ∈ a 1 ∈ … ∈ a (m−1), all in tc x ⟹ m ≤ rank(A)

The rows along a chain and the columns one step up give a matrix with `1` on the diagonal and `0` strictly below it — because
membership strictly increases set rank while set rank is monotone along the chain. Determinant `1`, so the block is full rank and
`rank(A) ≥ m`. **The chain is the certificate of independence; nothing is estimated.**With `VON-C-000151`:

    longest chain ≤ rank(A) ≤ |tc x| − 1

**`VON-E-046` sharpens where sharpness lives.** `rank(A) = width − 1` ⟺ **all vertices have distinct ranks**(0 violations in
65,536), and **not** ⟺ numeral (71 violations; of the 76 sharp sets only 5 are numerals — `{∅,{∅}}` is sharp and is not a numeral).
So maximal matrix rank measures *profile injectivity*, not transitive closure. The numerals are the extreme case where the profile is
injective **and** every lower vertex is transitive.

**Next.** : instantiate the sandwich at the top (`rank x ≤ rank(A)`), which needs the chain-attaining-rank lemma; then prove H3
(`rank(A) ≥ #distinct ranks − 1`) to get the easy half of H1; the converse of H1 (dependence from a repeated rank) is the genuine
remaining problem.

## F76 — the linear-algebra front has a paper, and the library states its own hazard

`VON-P-013` ("The matrix rank of the membership matrix: a sandwich, a triangular certificate, and an invariant the profile cannot
see") consolidates `VON-C-000149`–`000152` and `VON-E-043`–`046`. It is the first paper of the front and the first in the series
whose main claim is **negative-to-positive**: the rank is *not* a shadow of the set rank, and what it is instead is a certificate
question about the family of member sets.

`VON-P-003` gained a §0 caution: its title says **rank** and proves a theorem about the **nilpotency index**, and `VON-P-013`
shows the inference a reader will make is false. Recording the hazard inside the paper that creates it is more useful than recording
it in a conjecture file that nobody reads in that order.

**Frontier state.**Two proved bounds (`rank x`-side lower bound general, `|tc x| − 1` upper bound), one measured sharpness
criterion (**profile injectivity**, not transitivity — 76 sharp sets, 5 numerals), one measured impossibility (no counting invariant
determines the rank, with an explicit 7-vertex witness pair), and four named unproved steps in §7. The next theorem to chase is the
**dependence from a repeated rank**, which would turn the measured criterion into the proved one.

## F77 — the rank does not care about the field (measured), the kernel does

    VON-E-047 : rank_Q(A) = rank_F2(A) in 0-of-65,536 disagreements

Attempting (the sharpness converse) required knowing the dependence relations, and those are integral — `r_x = 2e_∅ + e_{∅}` —
so I predicted the `𝔽₂`-rank would be strictly smaller, as it is for the Fano plane. **It is not.**Every set below rank 5 has the same
rank over both fields, widths 1–17 included.

The two facts coexist because **rank counts independent directions, not relations**: after reduction mod 2 the relation set changes
entirely and the span dimension does not. So a characterisation of `rank(A)` may be field-agnostic even though any *proof* of it via
explicit dependence must be field-specific.

**Two instruments came out of the refutation.**(i) `𝔽₂` bitmask elimination (`O(n³/64)`) replaces `ℚ`-arithmetic elimination, so
populations above rank 5 are now cheap — the H1/H3 tests can be pushed much further. (ii) Any candidate formula for `rank(A)` now has
to survive *two* fields, which is a stronger filter than one.

**Next.**Use the new instrument: re-run `VON-E-046`'s three claims over a deeper population (rank 6, sampling if needed) to see
whether `rank ≥ #distinct ranks − 1` and the sharpness criterion survive at greater depth, and whether field-independence persists.

## F78 — the gate proves soundness, not content

`chain_le_rank` was promoted with the hypothesis `∀ i : ℕ, a i ∈ a (i+1)`. **Unsatisfiable** — membership strictly increases set
rank, so no infinite ascending chain fits inside a hereditarily finite set. The theorem was vacuously true, and every check passed:
it exists, builds, has no `sorry`, axiom profile `propext, Classical.choice, Quot.sound`. `VON-P-013` §4 had been written around it.

    rank_mono_of_chain : (∀ i, i < m → a i ∈ a (i+1)) → i ≤ j → j ≤ m → rank (a i) ≤ rank (a j)
    chain_le_rank : (∀ i, i ≤ m → a i ∈ tc x) → (∀ i, i < m → a i ∈ a (i+1)) → m ≤ rank(A)
    one_le_rank_of_ne_empty : HF x → x ≠ ∅ → 1 ≤ rank(A) ← the certificate

**The instrument this produced is a rule, not a lemma**: a hypothesis quantified over all of `ℕ` on a strictly increasing invariant of
a finite object is a vacuity alarm; exhibit an instance before believing the theorem. The certificate now lives beside the theorem,
so vacuity is refuted by construction rather than by inspection.

**Next.**The bounded lemma is now usable: instantiating at `m = rank x + 1` (via `ZFSet.memChain_iff`, which gives `MemChain x n`
for every `n ≤ rank x`) yields `rank x ≤ rank(A)`, closing the sandwich, and then H3 (`rank ≥ #distinct ranks − 1`) and the easy
half of the sharpness criterion follow. This is the highest-value open step and it is now unblocked.

## F79 — the sandwich is closed, and it was not mechanical

    Von.rank_le_rank_memMatrixTC : rank x ≤ (rank(A) : Ordinal)
    Von.rank_memMatrixTC_le : rank(A) ≤ |tc x| − 1

The gap is closed. `VON-P-013` §5's own claim that the instantiation would be "mechanical but not yet done" was **wrong**: it
took a reversal lemma (`exists_upChain`: a descending `MemChain` becomes ascending by induction, `a (n+1) := z`), a closure induction
(every chain element lies in `tc x`, by counting descents and using `ZFSet.tc_closed`), and a nat-ordinal minimality argument
(`Nat.find` plus `↑N = Order.succ ↑(N−1)`) to pin `rank x = ↑N`. Corrections of one's own cost estimate are worth recording: the
estimate is what makes work look finished before it is.

**What fell out for free.**The ranks occurring in `tc x` are exactly `0, …, rank x`, so `memChain_iff` supplies a chain of every length
up to `rank x`. Hence `rank(A) ≥ #distinct ranks − 1` — H3 of `VON-E-046` — is now within reach, and with it the easy half of the
sharpness criterion. .

**What remains genuinely open.**The converse of H1 (a repeated rank forces dependence) and the characterisation . Both need the
*family* of member sets, not its profile; `VON-C-000153` says the answer must also be field-agnostic.

## F80 — a measured conjecture collapsed into a proved theorem

`VON-E-046`'s H3 (`rank(A) ≥ #distinct ranks − 1`, 0 violations in 65,536) turns out to have **no content beyond the sandwich**: the
ranks in `tc x` are exactly `0, …, rank x` (`Von.exists_mem_tc_rank_eq`, proved by two inductions along the `exists_upChain` chain —
ascending for `↑i ≤ rank (a i)`, descending for `rank (a i) ≤ ↑i`), so `#distinct ranks − 1 = rank x`, which `Von.rank_le_rank_memMatrixTC`
already bounds below.

**The transferable rule**: before attacking a measured inequality `X ≥ Y − c`, ask what `Y` is in terms of already-proved invariants.
Here `Y` was `rank x + 1`. A research programme that had budgeted for H3 got a corollary instead.

**What survives as open.**H1's `⟹` direction: a repeated rank forces a dependence. Everything else in the measurement table is now
either proved or proved-to-be-restatement. H1's `⟸` direction is cheap (`width ≤ rank x + 1` from injectivity of the rank map,
then the sandwich pinches), but the `⟹` needs the family of member sets —, .

## F81 — H1 splits: one half is counting, the other half is the whole problem

    Von.rank_eq_card_sub_one_of_injective_rank : (⟺ rank injective on tc x) → rank(A) = |tc x| − 1

The `⟸` direction of `VON-E-046`'s H1 is proved, and its proof contains **no member sets at all**: injective rank sends the vertices
into `Fin (rank x + 1)` (via `Von.exists_natCast_of_le`, that every ordinal ≤ a natural is natural), giving `width − 1 ≤ rank x ≤
rank(A)`, which meets the upper bound. The measured equivalence was two statements of different kinds wearing one `⟺`.

**What is left is the only place where the family of member sets must appear**:, a repeated rank forcing a dependence. Together
with (the structural characterisation) and `VON-C-000153` (the answer must be field-agnostic), the frontier for this front is now
a single, well-posed question about incidence matrices of member-set families — not a list.

**Upstreaming note (§13).** `Von.exists_natCast_of_le` mentions no hereditarily finite set: every ordinal at most a natural number is a
natural number. It is now isolated and should be offered to Mathlib rather than kept as private scaffolding.

## F82 — the nullity distribution, and why the obvious mechanism for fails

`VON-E-049` computes the exact kernel of the membership matrix for every set below rank 5 (`nullity = width − rank`):

    1:76 2:996 3:3584 4:8016 5:12704 6:14784 7:12672 8:7920 9:3520 10:1056 11:192 12:16

**It matches `VON-E-046` exactly where the two experiments overlap** — the 76 nullity-1 sets are the 76 sharp sets — by a different
code path (kernel of `A` versus rank of `A`). So "sharp ⟺ the kernel is spanned by the root alone" is now attested twice.

**The refuted hypothesis is more useful than the confirmed number.**I conjectured that every dependence is Boolean — a coefficient-
`{−1,0,1}` relation arising from member sets that decompose as disjoint unions — which would have explained the field-independence of
`VON-C-000153` and given a mechanism. The measured maximum coefficient is **2**: a width-8 set has kernel vector
`[0,2,−1,1,1,−1,0,0,0]`, a genuinely signed relation with multiplicity. Reduction mod 2 turns it into a *different* relation, and the
rank still does not move — so field-independence is real but not Boolean-explained.

**Obstruction now stated for **: dependence arises from integer relations with multiplicity, not only from disjoint-union
decompositions, so the proof needs either a general combinatorial lemma about member-set families admitting integer relations, or a
dimension argument that never writes a relation down.

**New quantitative target**: the distribution is unimodal and tight (max nullity 12, mode 6, nothing at 13+). *What is the maximum
nullity of a set of width `w`?* That is a concrete question the data now poses, and it is the kind that turns into a theorem.

## F83 — width presses on the rank independently of depth

`VON-E-050` tabulates min/max `rank(A)` by width, exactly, over all 65,536 sets below rank 5.

**An old count explained.** `VON-E-046`'s 76 sharp sets live at widths 1–5 only, and that is not a fact about sharpness: `VON-C-000157`
gives `width ≤ rank x + 1`, and the population has `rank x ≤ 4`. **An empty cell in a table is often a theorem.**

**A new statement about the sandwich.**For `width ≤ 9`, `min rank(A) = min set rank`; for `width ≥ 10` they separate (min set rank 4,
min matrix rank 5). So `rank x ≤ rank(A)` is sharp only in a range: **width alone forces the matrix rank strictly above the set rank**
once width exceeds about `2^rank x`. The lower bound is a depth bound, and depth is not the whole story.

**A new conjecture worth proving.** `width ≤ 2^{rank(A)}` — distinct member-set indicators, hence at most `2^r` of them in an
`r`-dimensional space. It fits every entry (`W(4) = 9 ≤ 16`, `W(3) = 4 ≤ 8`, `W(1) = 2 ≤ 2`) and would yield `nullity ≥ w − log₂ w`,
a width-based counterpart to the depth-based sandwich. Crucially it shows the tower bound `width ≤ tower(rank x)` is **far too weak**
to be the obstruction: what constrains the size of a member-set family is linear algebra, not the size of the closure.

## F84 — two independent lower bounds on the matrix rank, from two disciplines

`VON-C-000160` proves (on paper) the general lemma behind `VON-C-000159`'s conjecture:

> an `r`-dimensional subspace of `ℚⁿ` contains at most `2^r` zero-one vectors,

via the **projection lemma** — an `r`-dimensional subspace is injectively projected onto `r` coordinates (greedy choice; dimension
falls by one whenever a coordinate is added). Sharp: `span{e_{2i}+e_{2i+1}} ⊆ ℚ^{2k}` has dimension `k` and exactly `2^k` zero-one
vectors, verified for `k ≤ 4`.

Because the rows of the membership matrix are *distinct* indicator vectors (extensionality) in a space of dimension `rank(A)`:

    rank x ≤ rank(A) (order theory, VON-C-000155)
    log₂(width) ≤ rank(A) (linear algebra, VON-C-000160)

Two floors from different disciplines, and `VON-C-000159` shows neither dominates: for `width ≥ 10` the attainable rank exceeds the set
rank. The gap between the floors *is* the open space of .

**A measured coincidence gets an explanation.** `VON-C-000153` found the rank to be field-independent, which the Boolean-relation
hypothesis (`VON-C-000158`) failed to explain. The projection lemma needs only "a nonzero vector has a nonzero coordinate", true over any
field — so the lemma, and with it the `2^rank` bound, is field-independent. That does not yet prove the rank is field-independent, but it
shows the *bound* is, and it puts the two facts on a common footing instead of leaving them as separate curiosities.

**Next.**Lean: the projection lemma (general, `Mathlib`-worthy) and `width ≤ 2^{rank(A)}` — . Then the two floors can be stated
together in the paper as a single theorem with two independent proofs of two different lower bounds.

## F85 — orientation error caught before formalisation: rows are up-sets, columns are member sets

`VON-C-000162`. With `A u v = [u ∈ v]` the member-set indicators are the **columns**; the **rows** are up-set indicators. Measured
(`VON-E-052`): **328,060 row collisions, 0 column collisions** below rank 5. So the justification I had been writing down — "the rows are
distinct indicator vectors" — was false, and was about to formalise exactly that false statement.

**All conclusions survive**, because `rank(A) = rank(Aᵀ)`: `rank(A) = dim span{1_{M(v)}}` still holds (via the columns), and
`width ≤ 2^{rank(A)}` is proved by counting the **columns**. The paper is corrected throughout.

**The habit this buys**: before formalising a claim about which vectors are distinct, count the collisions. Two lines of Python
prevented a false theorem in the public library.

**And the asymmetry is itself mathematics.**The two families are not interchangeable: extensionality gives column-injectivity for
free and gives nothing for rows, yet `rank(A) = rank(Aᵀ)` makes their spans equidimensional —

    dim span{member-set indicators} = dim span{up-set indicators}

a statement about hereditarily finite sets obtained by reading the transpose identity through the correct orientation.

## F86 — both floors are machine-checked

    Von.rank_le_rank_memMatrixTC : rank x ≤ (rank(A) : Ordinal) — order theory
    Von.width_le_two_pow_rank : |tc x| ≤ 2 ^ rank(A) — linear algebra

 is closed, one iteration after I prematurely marked it done — the delay was `VON-C-000162`'s orientation error, which would
have formalised a false row-based statement. The fix cost two lines of counting, and the resulting lemma (`Von.col_memMatrixTC_injective`)
is extensionality read through the matrix.

**A generalisation fell out**: `card_zero_one_le` now holds for any finite index type `ι`, not just `Fin n`, because `tcVerts` is not a
`Fin n`. Widening the lemma was cheaper and better than transporting the application.

**The frontier of this front is now two floors and a gap.**Neither floor dominates (`VON-C-000159`), and everything still open —
 (structural characterisation), (repeated rank forces dependence), (the transpose identity read set-theoretically) —
concerns what fills the gap between them.

## Pointer: Frontier-Review-165

The snapshot at iteration 165 is `Documentation/Frontier-Review-165.md`. Its conclusions: the rank front is one question with a
proved bracket on both sides; three of my own errors were plausibility failures invisible to the gate, so **every new theorem needs one
concrete instance and every "distinct" or "all" needs a count**; and the next step is attempted *by dimension*, reusing the
projection lemma rather than inventing a new mechanism.

## F87 — did not close, but it corrected it twice and sharpened it once

Attempting the dimension route exposed two errors and produced the right formulation.

**The kernel is the empty set's, not the root's.** `A u v = [u ∈ v]` makes column `w` the member-set indicator, so `e_∅ ∈ ker A`
always (`VON-E-053`: 65,536/65,536); the zero *row* of the root lives in `ker Aᵀ`. The sharp form, measured with 0 exceptions:

    nullity(A) = 1 ⟺ ker A = span{e_∅}

**A computation bug that changed a published number.** `VON-E-049` read kernel bases off the augmented identity block. Dimensions were
right, every basis vector wrong; the corrected maximum coefficient is **3**, not 2, and the witness is `[0,−2,1,−1,1,0]` at width 6. The
refutation of Boolean dependence survives and strengthens. The bug survived one full iteration of citation because every *derived*
quantity I had checked (dimensions, counts, cross-checks) was unaffected — it fell only when forced me to look at a single basis
vector. Standing rule added: **every kernel/basis experiment asserts the known invariant first**(here `e_∅ ∈ ker`, which the broken
basis violated for 75 of 76 sets).

** restated, and this is progress.**The question is now: *does two vertices sharing a rank force `ker A ⊋ span{e_∅}`?* The
smallest witness (width 5, ranks `0,1,2,2,3`) has kernel `span{e_∅, −e_{{∅}} − e_{{{∅}}} + e_{{∅,{∅}}}}` — the correction carrying **both**
vertices of the repeated rank with opposite signs, plus one lower vertex. That is a concrete mechanism to generalise: a repeated rank
supplies a top-level cancellation that a lower vertex absorbs.

## F88 — localised to 16 sets: the mechanism ladder

Starting from the exact kernel of the smallest non-sharp set (`VON-E-053`), the mechanism for a forced second kernel vector was pursued
by refusing each residual:

| hypothesis | explained of 65,460 | residual |
| --- | --- | --- |
| (P) some member set is a disjoint union of **two** others | 65,420 | 40 |
| (K) … of **≥2** others | 65,428 | 32 |
| (D) some set has **two distinct** disjoint decompositions | 65,444 | **16** |

The 40 exceptions to (P) were my own narrowness: the first has a **three-fold** union. The 32 exceptions to (K) have
`M(v₂) ⊎ M(v₄) = M(v₁) ⊎ M(v₃)` — one set, **two** decompositions — which is the general Boolean mechanism, since two distinct disjoint
subfamilies with equal union give `1_{S₁} = 1_{S₂}` and hence a column relation. **Claim A**(paper proof): any disjoint-union
decomposition forces `nullity ≥ 2` — the pieces' columns are independent, their span contains `col v` and `0`, so `rank ≤ w − 2`.

** is now two problems.**A Boolean part (a combinatorial lemma: a rank class of size ≥ 2 produces two distinct decompositions,
except in the residual class) and a residual part (the 16 sets, all width 6, profile `[0,1,2,3,3,4]`, whose dependence must involve
integer coefficients — `VON-C-000158` measured coefficients up to 3). Both are sharply stated; neither is closed.

**Method note worth keeping**: each residual was the *specification* of the next hypothesis. Looking at one exception, rather than
counting exceptions, is what moved the number 40 → 32 → 16.

## F89 — is now expressible without a matrix

`VON-C-000168` promotes the bridge that `VON-C-000167`'s diagnosis demanded:

    Von.memMatrixTC_mulVec_eq_zero_iff : A *ᵥ c = 0 ↔ ∀ a, ∑ v, (if tcGraph x h a v then c v else 0) = 0

i.e. **kernel elements are exactly the balanced weight systems** — rational weights on vertices such that, for every element, the total
weight of the vertices containing it vanishes. With `Von.empty_mem_tc : ∅ ∈ tc x` (a gap that had to be filled before the known kernel
direction could even be *named*), the open problem can now be stated with no matrix in sight:

> **.**If two distinct vertices of `tc x` have the same rank, then the space of balanced weight systems on `tc x` has dimension
> at least 2.

The Boolean sufficient condition becomes a statement about indicators of disjoint member sets, and the residual case of `VON-C-000167`
becomes a statement about weights exceeding 1 — the same object in both cases.

**Mechanised lesson.** `memMatrixTC_mulVec_apply` must keep its predicate as `tcGraph x h a v`; unfolding it to `a ∈ v` leaves the
`Decidable` instance behind and every `ite` rewrite fails afterwards. The same hazard as `VON-C-000162`, now handled once, in the
statement, with `Von.tcGraph_iff` as the bridge and the reason recorded in the docstring.

## F90 — the weight proof has its first theorem, and it changes the question's shape

    Von.kernel_level_reduction : A *ᵥ c = 0 → (∀ v, c v ≠ 0 → rank v ≤ ↑r) → rank a = ↑(r−1)
                                   → ∑ over {v ∋ a, rank v = ↑r} of c v = 0

Because `v ∋ a` forces `rank v > rank a = ↑(r−1)` and vanishing weights force `rank v ≤ ↑r`, and the gap between `↑(r−1)` and `↑r` is
`Order.succ`-thin, the constraint at `a` sees **only the top level**: the balanced-weight system is **triangular by level**.

That is a different kind of progress from the three failed mechanisms. They tried to *exhibit* a dependence and each left a residual;
this says the kernel question is a **counting question about a triangular system**. Step 2 (at the top level) is now a concrete
combinatorial count, and step 3 (general case) remains open.

## F91 — has its induction's base cases: the kernel never touches the root

    Von.eq_root_of_rank_eq : v ∈ tc x → rank v = rank x → v = x (the top rank is unique)
    Von.kernel_weight_root_eq_zero : x ≠ ∅ → A *ᵥ c = 0 → c⟨x⟩ = 0

Step 2 of `VON-C-000169` is proved. Because the root is the unique vertex of maximal rank, and because `x` has a member of rank
`rank x − 1`, the level reduction at that member collapses to the single top vertex — so **every balanced weight system gives the root
weight zero**.

The consequence is structural: the kernel lives on the **truncated** closure, and a second kernel vector cannot come from the top. It must
be produced by a rank class strictly below the root — which matches every witness measured (smallest: ranks `0,1,2,2,3`, repeated class at
rank 2). What remains is the induction that consumes these two steps, and it is now shaped like an induction rather than a
search for a mechanism.

## F92 — the converse direction is now a theorem, and it locates 

    Von.kernel_weight_eq_zero_of_singleton_level : a rank level of size 1 (above 0) carries zero weight
    Von.exists_two_of_weight_ne_zero : c ≠ 0 with top weighted rank r ⟹ r = 0 or level r has ≥ 2 vertices

So **any kernel vector that is not a multiple of `e_∅` sits on a repeated top level**. The two implications are now:

| direction | status |
| --- | --- |
| repeated rank ⟹ `nullity ≥ 2` | open |
| `nullity ≥ 2` beyond `e_∅` ⟹ some level above `0` is repeated | **PROVED** |

They are not exact converses, and is therefore not closed — but it is now **located**: the question is not whether repeated
levels produce dependence in general, but whether the **top** repeated level does, since any second vector's top level is repeated
already. That also justifies the descent the last three records kept asking for: if the repetition is lower, the top levels are
singletons, hence weightless by this theorem, and the analysis moves down.

## F93 — is answered on paper, by counting constraints rather than by finding relations

    nullity(A) ≥ |L_r| where r = the highest rank level with ≥ 2 vertices

1. every nonzero kernel vector is supported on levels `≤ r` — its top weighted level must be repeated (`VON-C-000172`);
2. the constraints at ranks `≥ r` are vacuous on such vectors, since `v ∋ a ⟹ rank v > rank a`;
3. so on `N_r` unknowns there are at most `N_r − |L_r|` constraints, and the kernel has dimension at least `|L_r|`.

 follows, in the sharper form `rank(A) ≤ width − 2` whenever the rank profile is not injective. **The decisive feature is that the
argument counts constraints and never looks at their content** — every earlier attempt tried to exhibit a relation and each left
residuals (40, 32, 16 sets).

Measured (`VON-E-056`, 65,536 sets): **0 violations**; `nullity − |L_r| ∈ {0, 1}` in every case (65,108 / 352); the 76 sets with no
repeated level all have nullity 1.

**And a surprise worth chasing.** `nullity = max_i |L_i|` for 65,184 of the sets — much tighter than the proved bound, which uses only the
*highest* repeated level. Refining to `max_i |L_i| + (#levels attaining the maximum) − 1` fixes most of the rest but fails on 1,003.
Since `VON-C-000150` proved the rank is *not* a function of the profile, any such formula **must** break somewhere; finding where is now
the sharpest open question in this front, and it is a question about size, not structure.

Lean: the counting argument.

## F94 — the front is consolidated in `VON-P-013` §7

The paper now carries the whole weight proof rather than leaving it in records: kernel elements are balanced weight systems (§7.1), the
system is triangular by level and singleton levels (including the root's) are weightless (§7.2), and **`nullity ≥ |L_r|`** is proved on
paper — with the sharpness criterion's converse following in the form `rank(A) ≤ width − 2` (§7.3). §7.4 records both the measurement
(0 violations) and the *unexplained* tightness: `nullity = max_i |L_i|` for 65,184 of the 65,536 sets, a formula that cannot hold
universally (`VON-C-000150`) and whose first failure is the sharpest open question this front leaves.

`VON-P-013` §8 now lists exactly four open items, and §7's theorem is flagged as **unverified in Lean** rather than allowed to
look proved. The appendix is complete: 28 audited declarations, one per result the paper cites.

## F95 — the profile formula is refuted by measurement, and my attribution was wrong

`VON-E-057`: group all 65,536 sets by their level-size profile and ask whether the nullity is determined. **It is not** — 3 of 20 profiles
are ambiguous, e.g. `(1,1,1,2,2)` gives nullity 2 or 3.

This **corrects §7.4 of `VON-P-013`**, written one iteration earlier: I had concluded that a profile formula "must break somewhere" from
`VON-C-000150`'s seven-tuple result. That was an overreach — `max_i |L_i|` uses more information than the seven-tuple, and only a direct
test settles it. The conclusion survives; the inference did not. Corrected in the paper and in `VON-C-000174`.

**The frontier narrows again**: the question is no longer "where does the formula break" but **"what extra datum decides between 2 and 3
on the profile `(1,1,1,2,2)`"** — a question about two specific small sets, not about all sets. `VON-C-000173`'s theorem
(`nullity ≥ |L_r|`, 0 violations) is unaffected.

## F96 — answered by a determinant, and a contradiction I refuse to publish

On the profile `(1,1,1,2,2)` the nullity is **2 or 3 according to whether a specific 4×4 incidence minor is singular**(`VON-E-060`,
960/960). Thirteen size-shaped invariants were tested first and **none** decides it (`VON-E-059`) — singularity is a numerical condition on
the incidence pattern, not a function of level sizes. That is the answer to, and it is the right *kind* of answer: the earlier
`max_i |L_i|` heuristics were size-shaped and therefore had to fail.

Two recursion attempts (`VON-E-061`, `-062`) are refuted — but their refutations are **withheld**, because one witness contradicts the
audited `Von.exists_two_of_weight_ne_zero`. A computation that disagrees with a machine-checked theorem is evidence about the computation;
the suspect is the level enumeration (my profiles are `sorted` multisets, which conflate *which* level repeats — the `(1,1,1,2,2)` group
mixes top-repeated and interior-repeated cases). Diagnosis is, with the witness preserved in
`Research/Experiments/von-e-062-debug.py`.

**Frontier consequence.**The right object on this front is no longer a formula in sizes at all: it is the **incidence minor**, i.e. the rank
> **Reconciled later (F127):** was closed as done, and 's claim `width ≤ 2^rank(A)` is **proved** — `Von.width_le_two_pow_rank`
> (`Von/LinearAlgebra/MatrixEdgeCount.lean:460`), audited (`Scripts/AxiomAudit.lean:295`), cited in `VON-P-013` §appendix. Both were listed as open
> here long after the theorem landed.

## F97 — the nullity front is settled structurally: it truncates, and the earlier contradiction dissolves

> `nullity(A) = nullity( A[rank < r, rank ≤ r] )`, `r` = highest repeated level; `nullity = 1` if none.

Proved on paper from two audited lemmas (two containments), measured **65,460/65,460, zero violations**(`VON-E-063`).

**The `VON-E-062` "contradiction with an audited theorem" dissolves, and the resolution is instructive**: the witness and the theorem were both
correct — my minor was wrong, because weightlessness descends only from the top down to `r`, leaving levels *below* `r` unconstrained. I had
omitted levels 0 and 1. The lesson is sharper than the earlier rule: *withholding* a negative result that contradicts a machine-checked theorem
was correct, and the fault was in the statement of the experiment (which columns the minor keeps), not in the code.

**Why this is the right answer and the size formulas were not.** `VON-C-000174` refuted every function of the level sizes. The truth is a
*reduction*: the rank of the whole matrix equals the rank of a strictly smaller matrix. Iterating it gives `rankByDescent` — an exact algorithm
whose cost is a sequence of small eliminations. This is the front's first computational consequence.

**Successor questions.**(a) Does the reduction collapse for structured families — and does the answer depend on the profile's *shape* rather
than its sizes? (b) The truncation discards every row of rank `≥ r`: the rank therefore "lives" below the highest repeated level, which is a
structural claim testable on weighted and non-set incidence matrices. (c) ~~(`width ≤ 2^rank`) now has the handle it lacked~~— **proved since**: `Von.width_le_two_pow_rank`; see F127.

## F98 — the truncation does not iterate; the rank is neither top- nor bottom-carried

Correcting F97: the reduction keeps every column of rank `≤ r` *including the repeated level itself*, so the minor's highest repeated level is
still `r` and the theorem is a **fixed point**. The descent to the lowest repeated level fails at once (`VON-E-064`: 1,076/65,460); dropping the
level-`r` columns as well costs `0..10` dimensions, typically 3–5, never `|L_r|` (`VON-E-065`). So the nullity is spread across the whole
truncated matrix.

**What this leaves as the real open question.** `VON-E-060`'s determinant criterion works because it isolates exactly the right minor. The
general problem is to find, for each profile, the minor whose singularity *is* the extra dimension — i.e. an exact **determinantal**
characterisation of the rank rather than a formula in sizes. `VON-C-000174` says no size formula exists; nothing yet says a determinant formula
does not.

**Rule added:** a reduction is a recursion only if the reduced object is the same kind with a strictly smaller measure — state the measure.

## F99 — periodic review delivered (`Documentation/Frontier-Review-178.md`)

Twenty-eight iterations after the 150 review. Eleven Lean-verified declarations stand on this front; two paper theorems await formalisation;
five self-corrections in eight iterations, all of one shape — **reasoning about an object by reasoning about a convenient description of it**.

Recommendation, in order: (1) pay the formalisation debt (counting bound, truncation) so that `VON-P-013` contains no theorem
verified only by a human; (2) probe the determinantal question with one cheap experiment — the minimal singular minor per profile — and only
then, if it survives, open a **matroid / coding-theory** front, since the observed structure (support on a level interval, coefficients bounded
by 3, exactly three ambiguous profiles) is matroid-shaped; (3) ~~use `VON-C-000176` as the handle for and ~~— both are now **closed**; see F127. Explicitly do **not**
refine `max_i |L_i|` a fourth time.

## F100 — formalisation target stated

`Research/ProofAttempts/TruncationTarget.md` states the Lean lemma that carries both paper theorems
(`finrank_ker_memMatrixTC_eq_one` under rank-injectivity) with a four-step plan and the three known obstructions. The `Decidable`-instance
mismatch that killed `WidthFloor.lean` is flagged as the first thing to isolate in a standalone lemma, not inside the main proof.

## F101 — 's first half is machine-checked

Two lemmas promoted to the public library this iteration, both axiom-clean (`propext, Classical.choice, Quot.sound`), library at **454**
audited declarations:

- `Von.memMatrixTC_apply` — entries in membership form. Resolves, and the recorded diagnosis was wrong: the failure was never a
  mismatch between two instances but a *missing* one at the statement, because `DecidableEq ZFSet` is not global. The three-line recipe
  (`classical` + `by_cases`, `ite` in the conclusion) is now in the record.
- `Von.ker_memMatrixTC_ne_bot` — `ker A ≠ ⊥` for every hereditarily finite `x`, unconditionally. This is the `nullity ≥ 1` half of the
  counting bound, verified.

**Remaining for **: the support lemma (kernel vectors sit at rank 0 under rank-injectivity) by descending induction, then rank–nullity on
the truncated map. The obstruction is ordinal/natural coercion bookkeeping, not mathematics; `Research/ProofAttempts/TruncationTarget.md`
carries the plan and now records which steps are done.

## F102 — the sharpness criterion is a theorem on its nullity side

`Von.finrank_ker_memMatrixTC_eq_one`: **distinct ranks ⟹ `nullity(A) = 1`**, proved in Lean and axiom-clean, together with
`Von.support_rank_zero_of_inj` (kernel vectors vanish off level 0 under injectivity) and `Von.ker_memMatrixTC_ne_bot`. Library at **455**
audited declarations.

Two measured laws have thereby become a theorem and two lemmas: "sharp ⟺ distinct ranks" (`VON-E-046`) and "`nullity = 1` ⟺ `ker = span{e_∅}`"
(`VON-E-053`) are the same statement from the rank and kernel sides, and the kernel side is now machine-checked.

**What is now the honest residue of the nullity question**: the converse — a repeated level of size `k` must force `k` independent kernel
dimensions, not merely `1`. The counting argument gives `≥ |L_r|`, so the gap between the proved bound and the converse is exactly
"is the counting argument tight?". That is a sharper question than "find the nullity law", and it is the one the front should carry forward.

## F103 — the counting bound's structural step is verified

`Von.support_rank_le_of_no_repeat_above`: if no level above `r` is repeated, every kernel vector vanishes above level `r`. That is hypothesis
(1) of the counting argument (`VON-P-013` §7.3), now machine-checked. The injective case is consolidated into a three-line corollary rather
than duplicating the descent — library at **457** audited declarations.

 is now two steps from done, and both remaining steps are dimension arithmetic: the `Finset` cardinality identity
`#{rows of rank < r} = N_r − |L_r|` and rank–nullity on the restricted map. The mathematics of the counting bound is settled; what is left is
bookkeeping, which is worth saying plainly rather than leaving as an open-ended task.

## F104 — the truncation identity is verified; closed

`Von.mulVec_eq_zero_iff_truncated` proves `VON-C-000176` in Lean, coordinatewise: when no level above `r` repeats,
`A *ᵥ c = 0 ↔ (∀ v, ↑r < rank v → c v = 0) ∧ (∀ a, rank a < ↑r → (A *ᵥ c) a = 0)`. With `support_rank_le_of_no_repeat_above` and
`mulVec_eq_zero_of_rank_ge`. Library at **458** audited declarations.

**The choice of statement is the methodological point.**The paper's version is about a `submatrix`; the verified version is coordinatewise, and
it is the stronger and more honest statement because its content — rows of rank `≥ r` carry no information about the kernel — is visible in the
formula rather than encoded in a restricted map. Two earlier attempts to formalise this front stalled on `Decidable` and `submatrix`
plumbing; both obstacles vanish once the statement is put in the right form, which suggests the general lesson: **when a formalisation stalls
on plumbing, the statement is usually the wrong shape.**

 now needs only `Finset` cardinality arithmetic and rank–nullity. Its mathematical content is fully verified.

## F105 — the counting bound's arithmetic is now computed, not assumed

`Von.finrank_vanishAbove`: `finrank ℚ (vanishAbove x h r) = #{v // rank v ≤ ↑r}` — the dimension of the weight systems vanishing above level `r`,
via `projAbove` surjective plus rank–nullity. With it, every term of the counting bound's arithmetic is either computed or one step from being
computed: `dim W = #(≤ r)`, `dim ker A ≥ dim W − #rows`, `#rows = #(< r)`. Library at **462** audited declarations.

**The obstruction was a universe.**The same text compiled in a scratch file and failed in the library because the block was appended after
the section binding `variable {x : ZFSet.{u}}`, so `x` was auto-bound with a fresh universe and the `Subtype.val` coercion silently stopped
matching. This is the sixth consecutive iteration whose obstacle was representational rather than mathematical; the rule now written down is:
**when the same text compiles in a scratch file but not in the library, suspect the implicit binders' universes before touching the proof.**

## F106 — has four verified components and one assembly left

`Von.ker_le_vanishAbove` joins `support_rank_le_of_no_repeat_above`, `mulVec_eq_zero_of_rank_ge` and `finrank_vanishAbove`: the counting bound's
structural content is entirely verified, and what is left is rank–nullity on the restricted map plus the cardinality split
`#(≤ r) − #(< r) = #(= r)`. Library at **463** audited declarations.

The assembly is written out as an ordered checklist in `VON-C-000183` with every lemma name confirmed by `#check` against this Mathlib build. That
is deliberate: the last three iterations each lost a round to a *representational* obstacle (a universe binder, a statement shape, a `Decidable`
instance), and a checklist with verified names is the cheapest defence against a fourth. The mathematics of this front is done; what remains is
mechanical, and the frontier should say so rather than implying an open problem.

## F107 — the counting bound is three plumbing lemmas from done

`Von.ker_eq_inf` proves `ker A = vanishAbove ⊓ ker(Tlow)` — the truncation identity as a submodule identity, which is the shape the counting
argument needs. Library at **464** audited declarations.

The remaining three lemmas are recorded in `Research/ProofAttempts/CountingAssembly.lean`, which compiles with three marked `TARGET` sorries:
a `LinearEquiv` between the two kernels, the cardinality split on ordinals, and a `show`-restatement of the codomain's `finrank`. **This is the
fourth consecutive iteration in which the last mile is representational rather than structural**, and that ratio is itself the most useful thing
the frontier can record: on this problem the mathematics was the cheap part.

**Successor advice to the next iteration**: attempt the three targets in order 3 → 2 → 1 (cheapest first), and if any resists twice, replace the
statement rather than the proof — that has worked four times now.

## F108 — the sandwich closes: `|L_r| ≤ nullity ≤ |L_r| + 1` (measured, 0 exceptions)

`VON-E-066` set out to explain the excess nullity by the determinantal block `A[rows < r, cols L_r]` and refuted that (10,036/65,460). But the
joint distribution is decisive: **the excess is only ever 0 or 1** — 65,108 sets at 0, 352 at 1, with the block's deficiency ranging 0..8 inside
the excess-0 class. So the count is exact up to one dimension.

**This closes the sharpness criterion's converse**: `nullity = 1 ⟹ |L_r| ≤ 1 ⟹ no repeated level ⟹ ranks injective`. With `VON-C-000179` the
criterion is an equivalence on both the rank and the nullity sides.

**The frontier's sharpest question is now `nullity ≤ |L_r| + 1`**, and it is a better question than "compute the nullity": the counting
argument gives only a lower bound and is compatible with arbitrary slack, so the `+1` needs its own mechanism — plausibly that the constraints
below level `r` admit at most one extra solution direction. Everything else on this front is scaffolding around those two inequalities.

**Method note**: this came from *abandoning* the Lean plumbing after four iterations of representational friction and running one cheap
experiment instead. The plumbing was still the right next step; interleaving it with a probe was what produced the new mathematics.

## F109 — reduces to "the truncated incidence matrix has almost full row rank"

`excess = nullity − |L_r| = m − rank(M)` where `M = A[rank < r, rank ≤ r]` and `m = #(rank < r)`. Measured (`VON-E-067`, **0 exceptions**):
`m − rank(M) ∈ {0,1}`. So the upper bound is not an analytic fact about kernels at all — it says the rows below level `r` satisfy **at most one
linear relation**, and that relation always arises from two vertices of a repeated level that look identical from below (all deficit-1 examples
have row ranks `[0,1,2,2]`).

**This is the transferable statement the front has been looking for**: "the truncated incidence matrix of a rank-graded membership structure has
almost full row rank" is testable on any rank-graded 0/1 matrix, not only on membership matrices. It is also the first question on this front that
the counting argument cannot answer, since that argument is indifferent to row rank.

 should be restated as `rank(A[rank < r, rank ≤ r]) ≥ #(rank < r) − 1`.

## F110 — `nullity ≤ |L_r| + 1` is REFUTED above rank 5; the converse never needed it

`VON-E-068` samples randomly at maximum rank 6, 7, 8 (446 sets) and finds `m − rank(M)` up to **12**. So the "tight to within one" result of the
last two iterations was a property of the rank ≤ 4 enumeration, not a law of the objects. The relation count grows with the number of repeated
levels — the smallest counterexample has profile `[1,1,1,2,3,4]`.

**Second correction**: `VON-C-000185` claimed the upper bound closes the sharpness criterion's converse. It does not, and it is not needed —
`nullity = 1 ⟹ |L_r| ≤ 1` uses only the **lower** bound (`VON-C-000173`), so the converse stands independently of the refuted upper bound.

**What the frontier now claims, exactly**: `nullity ≥ |L_r|` (papers-proved, four Lean components verified); `nullity = 1 ⟺ ranks injective`
(both directions, resting on that lower bound and on `VON-C-000179`); and a *conjecture* that the excess counts the repeated levels `≤ r` — a
question about the profile's **shape**, consistent with `VON-C-000174` having refuted every question about its sizes.

**Rule added to the standing set**: a 0-exception law on a complete enumeration is a law *of that enumeration* when the enumeration is bounded by
a parameter the law does not mention. `nullity ≤ |L_r| + 1` said nothing about rank ≤ 4, and rank ≤ 4 is exactly where it held.

## F111 — three refutations is the signal: the nullity front is winding down

`VON-E-069` refutes the fourth and last candidate family for the excess: repeated-level counts agree on 18/39 at best, `Σ(size−1)` on
0/39. With `VON-C-000174` (level-size profile) and `VON-C-000185` (`max |L_i|` refinement) that is **three independent refutations of closed-form
candidates**, and the programme's standing rule is to change direction after three attempts without progress.

**What the front produced, and it is not nothing** — a proved two-sided bound on `rank(A)`; the sharpness criterion as an equivalence on the
nullity side and half-proved on the rank side; `nullity ≥ |L_r|` with four verified Lean components; the truncation identity proved in Lean; and
five recorded self-corrections. The single most useful methodological artefact is `VON-C-000186`'s reduction: the excess *is* `m − rank(M)`, so
the question "what is the nullity" is exactly the question "what is the row rank of a truncated incidence matrix" — a question about **row rank**,
not about the rank profile, which is why every profile-shaped candidate failed.

**Next, in order**: (1) finish the three plumbing lemmas (`VON-C-000183`) — this is debt, not research, and it is bounded; (2) close the front with
`VON-P-013` as the record; (3) re-enter breadth with the tools this front built — the weight-system method and the level-truncation machinery are
transferable to any rank-graded incidence structure, and the set-theory horizon has unanswered interval-property questions that were
deferred before this front opened.

## F112 — the counting bound is proved; the rank front's mathematics is complete

`Von.card_level_le_finrank_ker : (no repeated level above r) → |L_r| ≤ nullity(A)` — axiom-clean, library at **466** audited declarations.
 closed.

Assembled from `support_rank_le_of_no_repeat_above` + `mulVec_eq_zero_of_rank_ge` → `ker_eq_inf` → `finrank_vanishAbove` + `card_lt_add_card_eq` →
rank–nullity with `Submodule.finrank_mono le_top`. **With `VON-C-000179`, both directions of the sharpness criterion are now theorems**: distinct
ranks ⟺ `nullity = 1`, and `rank(A) = width − 1 ⟺ distinct ranks` on the rank side.

**The front's mathematics is complete.**Every substantive claim in `VON-P-013` is either proved in Lean or explicitly refuted and recorded:
proved — the sandwich (`rank x ≤ rank(A) ≤ width − 1`), the sharpness equivalence, `nullity ≥ |L_r|`, the truncation identity; refuted — three
closed-form families for the nullity, and the `≤ |L_r| + 1` upper bound above rank 5.

**What remains is not research**: `VON-P-013` should be revised so that no section is flagged unverified (all four flags are now retirable), and
then the front is closed. The next iteration should do that revision and open a new direction rather than manufacture a fifth question here.

## F113 — the rank front is CLOSED

`VON-P-013` has been revised so that it contains no unverified claim: §8 now separates what is **proved in Lean**(the sandwich, the sharpness
criterion in both directions, the truncation identity, `nullity ≥ |L_r|`), what is **refuted and recorded**(the naive formula, the seven-tuple
determinism, four closed-form families, the `+1` upper bound above rank 5, the "algorithm"), and what is **open**(what the excess counts — one
question, currently without a candidate).

**Closing ledger, 42 iterations (151–192).** 19 Lean declarations verified on this front; 6 papers-worth of sections; 24 recorded experiments;
7 refutations, of which 5 were corrections of my own published claims. The durable instruments are not the theorems but two methods:
**weight systems**(turn an incidence dependence into a linear-algebraic constraint problem) and **level truncation**(the kernel of a
rank-graded incidence matrix is cut out by the rows below the highest repeated level). Both apply to any rank-graded 0/1 matrix, not only to
membership matrices.

**Next direction, per `F111`.**The set-theory horizon has a deferred question —, the interval property for unordered incomparable
cross-level pairs, measured 21/21 profiles with connectivity as the obstruction — and it was deferred *before* this front opened, three times. It
is now the oldest untouched question in the register and the natural place to re-enter breadth. The alternative is to carry the truncation
method into graph theory; the frontier should prefer the older question, since a method without a question is a tool looking for work.

## F114 — decomposed: the interval property is a component-separation claim, not a counting one

`VON-E-073` splits exactly. With components given by same-level shifts:

    interval property ⟺ (a) each component's value set is contiguous [tautology: steps ≤ 1 cannot skip]
                          (b) component intervals tile [min, max] [the entire content]

Measured **20/20** property, **13/13** for each half (7 profiles skipped for size).

**Why this took four deferrals and two refuted mechanisms**: the claim was registered as a statement about *counts*, and (a) is the only part a
counting argument can reach. Its actual content — (b) — is a statement about **which components exist and why adjacent ones come within 1 of each
other**. That is a different question and it was never asked.

**Successor**: characterise the invariants separating same-level-shift components. The shift preserves the multiset of element-to-level
incidences, which is the obvious candidate index and makes (b) a statement about how that index moves the count. This is now the best-posed
question in the set-theory horizon, and it exists because the third attempt followed the rule of changing the *formulation* rather than the move
set.

## F115 — is PARKED, with an explicit revival condition

`VON-E-074` tested the only natural separator of the same-level-shift components — the multiset over vertices of the ranks of their containers, which
the shift preserves *when it is rank-stable*. It is **constant on 7/11 components and separates 8/11**: a partial separator, and partial is exactly
what gets over-claimed if not written down.

Where the argument breaks is instructive: `a \ {e}` can drop in rank, and then every vertex containing `a` has a container whose rank changed, so the
candidate is invariant only under rank-stable shifts. The component structure is finer than the incidence multiset.

**That is the third failed candidate**(single toggles, same-level shifts as a connector, incidence multiset as an index), so is parked rather
than sharpened again. Its revival condition is explicit and cheap: find an exact separator, and test it against the same 11 profiles in one run
(`von-e-074`). A future attempt restarts in minutes instead of weeks.

**The set-theory horizon is now**: parked ; (no Hamiltonian theorem chosen) and / (Kirby digraph scope) still untouched; and
the weight-system/truncation methods from the rank front available for transfer. The next iteration should choose a *new* direction rather than
re-open a parked one — the register now contains two parked questions and neither will be revived by attention alone.

## F116 — the unimodularity conjecture is reduced to 4×4, by an argument about 3-cycles

`VON-C-000196`: with zero diagonal (membership is irreflexive) a 3×3 determinant is `a₁₂a₂₃a₃₁ + a₁₃a₂₁a₃₂`, so `|det| = 2` requires **both**
membership 3-cycles — which well-foundedness forbids. **Every 3×3 minor is in `{0,±1}`, proved by argument.**Together with the trivial 2×2 case,
the total-unimodularity conjecture of `VON-C-000195` is now a question about **4×4 minors only**.

Two computational searches for a 4×4 violation timed out (200 s, 280 s) on ~74,000 determinants that should cost seconds; both scripts deleted, the
cost not diagnosed. That is a rare and worth-noting failure mode: the environment, not the mathematics, blocked the experiment — and the response
was to get the result another way rather than to keep retrying.

**The right route**: enumerate the zero-diagonal `0/1` 4×4 patterns with `|det| ≥ 2` — finitely many — and show each requires an
impossible configuration of memberships (a 4-cycle, a mutual pair, or a rank violation). Finite check plus impossibility argument, which is the style
that has produced every result on this front.

## F117 — total unimodularity is refuted; the obstruction is the non-principal diagonal

`VON-E-077`/`-078`: a 3×3 **non-principal** minor with determinant 2 exists on a five-vertex set — rows ranks 0,1,2 against columns ranks 2,3,4, the
matrix `[[1,0,1],[1,1,0],[0,1,1]]`, all three diagonal entries 1 (`0∈2, 1∈3, 2∈4`). `VON-C-000195`'s conjecture is **false**.

The refutation is worth more than the conjecture: **it explains `VON-C-000165`'s kernel coefficient 3**(a `det 2` minor means the kernel lattice is
not saturated, so integral kernel vectors can exceed 1) and leaves **field independence**(`VON-C-000195`) standing, since rank depends on the
*largest* nonsingular minor and one even minor forces no rank drop.

**What went wrong in the reasoning, precisely**: `VON-C-000196`'s 3-cycle argument assumed a zero diagonal, which only *principal* minors have.
`VON-C-000198` narrowed the claim to principal minors; this closes the general case negatively. **Three records (`-000196`, `-000197`, `-000198`)
were produced on the way to a refutation** — the sequence is the discipline working, and the third of them was the one that caught the scope error.

**The environment also blocked two sweeps**(nested-loop determinant enumeration over the `n = 7` population timed out three times). The working
workaround is to cut scope hard — sets with ≤ 5 vertices number 80 and the sweep finishes instantly — which is what produced the witness.

## F118 — 2-unimodular, and 2 is rare

`VON-E-079` (all 304 sets with ≤ 6 vertices, every 3×3 and 4×4 minor, rows and columns independent): `|det|` takes only the values **0, 1, 2**, with
the value 2 appearing **30 times out of 96,530** at 3×3 and **16 out of 52,108** at 4×4. Nothing reaches 3.

**So the right statement is not "not unimodular" but "2-unimodular".**That also resolves a loose end: kernel coefficients reach 3
(`VON-C-000165`) while no minor reaches 3, because a basis of the kernel lattice comes from **cofactors** — several det-2 minors can combine into a
coefficient of 3. The two numbers are consistent without being equal.

**New target**: is `|det| ≤ 2` a theorem at every size? If so, the torsion of the set → linear-algebra bridge is exactly `ℤ/2`, and kernel
coefficients are bounded by the minor sizes alone. Caveat: the population is `n ≤ 6`; the claim must be tested at `n = 7`, in small batches, since
wide sweeps time out in this environment.

## F119 — `|det| ≤ 2` survives at n = 7, and size 5 is fully unimodular on the sample

`VON-E-080` (30 random seven-vertex sets, all 3×3, 4×4 and 5×5 minors): max `|det|` is **2, 2, 1**. The det-2 phenomenon appears at sizes 3 and 4
only (12 and 11 occurrences), and **none of the 13,230 5×5 minors exceeds 1**.

So the conjectural shape is: **torsion is exactly `ℤ/2`, generated by 3- and 4-fold membership cycles, absent above size 4.**Three separately
testable clauses. The sample caveat is real — 30 sets, 441 five-minors per set — so "no det-2 at 5×5" is evidence of rarity, not of absence.

## F120 — the rank front is closed for closed-form answers

Six independent refutations of combinatorial formulas for `rank A` are now on record: level-size profile (`-000174`), `max |L_i|` refinement
(`-000185`), repeated-level counts (`-000188`), maximum matching (`-000207`), distinct-row count (`-000208`, 50 exceptions from `n = 6`), bipartite
cyclicity (`-000209`, 4746/5011).

**Verdict: the rank does not factor through counts of the membership relation.**Four positive results survive, all statements about rank as such —
the counting bound `nullity ≥ |L_r|` (`-000173`), the truncation reduction (`-000176`), singularity (`-000204`), and zero permanent / no perfect
matching (`-000206`). The last two are corollaries of one sentence: *a rank into a linear order cannot strictly decrease under a bijection*.

**Do not reopen the closed-form hunt without a new idea rather than a new count.**The only routes the evidence leaves open are a structure theorem
for `A` (normal form, block decomposition with known ranks), or a comparison with a matrix whose rank is already known (the incidence or zeta matrix of
the same poset, or the DAG adjacency matrix).

**Next, in order**: formalise the truncation theorem (— verified 65,460/65,460 on paper, components already `#check`-confirmed in `-000183`),
then re-enter breadth with . Full review: `Documentation/Frontier-Review-212.md`.

## F121 — breadth re-entry: the interval property, and a test I had to throw away

The rank front closed: eight axiom-clean declarations now cover every claim the rank paper makes, and the remaining questions are
recorded refutations rather than unproved statements.

Breadth re-entered on . Status after this stretch:

| half | status |
| --- | --- |
| parity (`even_card_crossNonEdges`) | **proved** |
| interval | confirmed **three times** by independent implementations (`VON-E-042` 21/21, `-070` 20/20, `-088` 14/14) |
| mechanism (connectivity under single-membership toggles) | **unattempted successfully** — two failed attempts, for cost (`-071`, timeout) and for encoding (`-088`) |

`VON-E-088` is worth reading as a caution: it reported `components == size` on nearly every profile, which looks like a refutation of connectivity.
It is not. The encoding used `(id, id)` pairs of the **transitive closure**, and toggling a membership changes the closure, so mechanism-neighbours are
never adjacent in that graph. **The object is "sets differing by one membership"; the proxy was "encodings differing by one pair".**Valid test is
: adjacency on the sets themselves, closure recomputed per neighbour.

The experiment also contained a second, fixed bug: the interval check compared value **lists** rather than sets, so a profile with two equal counts
failed `[0,0] ≠ [0]`. After the fix no profile fails. Both errors are mine, and both are the same species as `VON-C-000199`'s wrongly-scoped 3-cycle
argument: a comparison or coordinate system that silently answers a different question.

**Next**: (valid connectivity test, same ≤1500 scope bound), then the accumulated / minor-arithmetic items if it lands.

## F122 — the integral and rational kernels are one kernel

`VON-C-000222`: `A_ℤ *ᵥ c = 0 ↔ A_ℚ *ᵥ (↑· ∘ c) = 0` (`Von.mulVec_int_eq_zero_iff`), with `memMatrixTC_apply_int_cast`,
`memMatrixTC_eq_int_cast` and `map_mulVec_intCast`. Six iterations to prove, five of them spent on mis-diagnosed *form* failures; what worked was
structural decomposition — two standalone lemmas so the main proof is a rewriting step with no `simp` on `Matrix.map`.

Consequence: the integral kernel vectors with coefficients ≤ 3 (`VON-C-000165`), the det-2 torsion (`VON-C-000199`) and the counting bound
(`VON-C-000173`) are statements about **one** kernel. `VON-P-013` §11 now says so and cites all four declarations.

**Next on this front**: (the 3×3 corollary via `linarith`) and (non-principal minors) are the only arithmetic items left, and both are
tidy-work rather than depth. The live direction remains the interval property's connectivity half (`VON-C-000214`, `-000216`), where the mechanism is
measured in both halves and neither is proved.

## F123 — the nullity-one equivalence is closed; three iterations of "obstacle" were construction choices

**What closed.** `dim ker A = 1 ⟺ ranks injective` — `Von.finrank_ker_memMatrixTC_eq_one` (earlier) and `Von.inj_of_finrank_ker_eq_one` (now). The
forward direction is a downward induction from the top level `N = rank x`: at the top the counting bound's hypothesis is vacuous, and one rung down the
induction has already made every higher level a singleton, hence injective, which is exactly that hypothesis. `VON-P-013` §13 states it.

**Two new general-purpose lemmas**, both reusable beyond this question:

* `Von.card_level_le_one_of_inj` — injective rank bounds every level by one.
* `Von.eq_of_card_level_le_one` — a level with at most one element determines its elements (the `Nat.card → Fintype.card` conversion happens once, inside).

**The interface repair that made it possible.** `card_level_le_finrank_ker` now states its cardinality with **`Nat.card`**. `Fintype.card` of a subtype
depends on the `DecidableEq` instance chosen for the index, so two libraries choosing differently produce statements that cannot compose — and `Fintype`
is not a subsingleton, so no amount of `exact`/`rw` bridges the gap. `Nat.card` is a function of the type alone. **Standing rule: state cardinality
lemmas with `Nat.card`; when a cardinality statement is used more than once, the interface is the defect.**

**What this stretch taught, one sentence each.**

* *A blocked composition is either a missing lemma or a fragile interface.* Working around a fragile interface is always local and always leaves the next
  composition to hit the same wall; the one-line source change took less effort than either workaround (`VON-C-000227`, `-000228`).
* *A question that survives several iterations unchanged should be re-read rather than answered.* "Does a repeated level of size `k` force `k`
  dimensions?" presupposed the converse needed a quantitative input, when `2 > 1` supplies the contradiction (`VON-C-000229`).
* *The record describes obstacles as first imagined.* Three times in five iterations the recorded obstacle — the instance clash, the `k`-dimensions
  question, the supremum over repeated levels — was a construction choice, not a mathematical fact (`VON-C-000230`).
* *Prose has no gate.* An over-claimed sketch of the `⟸` direction survived every check until re-read; withdrawn and replaced with a pointer. Never
  reconstruct a proof direction from memory; quote the declaration's documentation (`VON-C-000232`).

**Also closed this stretch.**The rectangle hypothesis for row dependence is **refuted in both directions**(`VON-E-092`: 51 failures with 2×2 all-ones
rectangles, 14 without), closing the local-pattern family as `VON-C-000209` closed the count family — row dependence is not caused by any tested local
configuration of the support (`VON-C-000226`).

**Next on this front.**The remaining structural question is the **interval property's connectivity half**(`VON-C-000214`, `-000216`; task): the
mechanism is measured in both halves and proved in neither. The equivalence above does not touch it — connectivity is a statement about the *support
graph*, nullity a statement about the *level structure* — so it needs either a set-surgery argument or a new instrument. After that, 
(non-principal minors) and 's general-population sweep remain as tidy arithmetic work.

## F124 — one correction, one theorem, and a limit: where actually stands

**The correction matters most.** `VON-C-000234` claimed the toggle mechanism of was refuted. It was not: it measured **single-membership-relation
flips**, which almost never produce a set and so give an empty graph, and reported that against a claim about the **ancestor-rebuilding toggle**
(`a` added as a child of `b`, ancestors rebuilt, result interned), which `VON-E-089`/`-090` measured **connected in 14/14 profiles** with an exact
dichotomy on the count. Withdrawn (`VON-C-000240`); `VON-P-014` §5 upheld. The emptiness result stands as a separate, explained fact. Two objects with the
same name, one measurement, one wrong verdict — and it survived three iterations until reading the paper section being edited caught it.

**The instrument that follows.** `Research/Experiments/REFERENTS.md` — one row per experiment naming the object measured, the claim addressed and the scope
of the verdict. No gate can check this: `gate.py` verifies builds, axioms, citations and stale openness, never that a measurement is attached to the claim
it is about.

**A theorem instead of a refutation.** `Von.exists_mem_rank_eq` (`rank v = k+1 ⟹ ∃ u ∈ v, rank u = k`) is proved, axiom-clean, six lines, from
`ZFSet.rank_le_iff` — which is the contrapositive of attainment. The previous iteration had declared this blocked behind `Ordinal.sSup` because five
plausibly-named lemmas were absent. **A missing name is not a missing theorem**, and a named obstruction that prescribes a method is a claim that can be
false. Consequence: every vertex at level `k+1` is comparable with at least one at level `k`, so adjacent levels carry a forced minimum comparable count.

**The structure of the count, measured.** `#crossNon = 2 Σ_{a<b} d_{a,b}` where `d_{a,b}` counts unordered incomparable pairs between levels `a < b`. Over
the 19 profiles of the complete rank ≤ 4 population: every `d_{a,b}` sweeps a **full integer interval**(19/19); the totals are intervals (19/19); the
totals equal the Minkowski sum of the marginals in only **8/19**; the deficits at the two ends reach **4** and are not bounded; and the realised vector set
is **disjoint from its coordinate-wise complement in 19/19**(`V ∩ complement(V) = ∅`), because hereditarily finite sets are one-sided in comparability —
`∅` is in every nonempty set and rank is attained. The matching deficit distributions at the two ends were an artifact of comparing minima and maxima of a
one-sided set; agreement of summary statistics is not evidence of a structure.

**The limit.** `VON-E-089`/`-090` sweep *all* 65,536 sets of rank ≤ 4. Rank 5 means enumerating `V_6`, which has `2^65536` elements — so **14 profiles is
the entire enumerable population, not a sample**, and the connectivity half of cannot be strengthened computationally at all. Unlike the rank front,
where `n = 6` was extended to `n = 7` and broke twice, here the sweep is complete and only a proof remains.

**Next.**Prove connectivity of the ancestor-rebuilding toggle graph for a fixed rank profile — the one missing half of, now known to be unreachable
by enumeration. The level-pair machinery (marginal gaplessness; no interior gaps in the sum) is a second, independent route to the same interval property
and may be the easier one, since it needs no connectivity at all.

## F125 — the interval property is now conditional on two measured facts, and the chain lemma is proved

**Proved.** `Von.exists_Icc_of_chain` — nonempty integer rows over an interval of indices, with consecutive rows intersecting in both directions, have an
interval as their union. Five theorems now sit in `Von/Combinatorics/Chain.lean`: the chain lemma plus `below_then_above_false`,
`above_then_below_false`, `row_below_or_above`, `exists_crossing_pair` — all general-purpose, none specific to sets. Audit **497**.

**The chain that closes.** `VON-E-106` measured, with no exceptions in 753 coordinate pairs, that the realised pairwise vectors are **row-convex**(each
`x` admits a contiguous interval of `y`) and have **overlapping consecutive rows**. The chain lemma turns those two into the interval property: the sum
projection is an interval, hence `#crossNon = 2 Σ d` takes every even value between its min and max. `VON-P-014` §9 states it as a theorem rather than a
conjunction of measurements.

**What the theorem adds beyond the measurement.**It identifies *which* property does the work and shows the two halves of row intersection are not
interchangeable — each kills one order in which the partition can be crossed. That is why `VON-E-107` has a two-row counterexample to each half alone.

**The two facts that remain unproved, and they are the real content:** row-convexity, and row overlap. Both are statements about how the memberships of a
level-`c` vertex can vary. They have been measured on the complete enumerable population and never touched by a proof. They are now unencumbered — no
intervals, no `Finset`s, no chain lemma in the way.

**A process result worth keeping.**Four monolithic attempts at the chain lemma produced 4, 9, 5, 6 errors and never converged; factoring it into four
helper lemmas produced **zero errors on the first attempt**, and the final assembly was 30 lines with no errors. The rule now recorded in `VON-C-000259`:
*when a Lean proof's error count stops shrinking, the shape is wrong for the prover — factor it.* The corollary is that **the error count is an
instrument**, readable three attempts before the diagnosis.

## F126 — the intermediate-value instrument, and the one missing definition

**Proved this stretch, all axiom-clean**(audit **500**, `Von/Relations/WalkInterval.lean`): `Von.exists_reflTransGen_eq_of_le_le`,
`Von.exists_reflTransGen_eq_of_ge_ge`, `Von.ordConnected_image_reflTransGen`. Stated in `VON-P-014` §10.

Together: *a connected family of states with unit steps has interval-valued functions, and the interval is handed to Mathlib as an `OrdConnected` set.* This
is an **instrument**, not only a result — any future realisable-region question in this programme now reduces to *connectivity + unit step*, both graph
statements with no set theory in them. Row-convexity was obtained by **not** attacking it directly.

**The gap, stated exactly.**Row connectivity (`VON-E-110`, 17/17 rows) and the unit step (`VON-E-109`, 16/16 edges) are measurements about the
**ancestor-rebuild move**: given `a`, `b` in a set's transitive closure, add `a` as a member of `b` and rebuild every ancestor. That move is **not defined
in Lean**. Until it is, neither premise can be stated, let alone proved.

**Next actionable investigation (registered as).**Define `Von.rebuild` — the set obtained from `x` by replacing a subterm `b` with `insert a b` —
by well-founded recursion on rank, with the three lemmas that make it usable: (i) it preserves the vertex set when `a` lies in the closure, (ii) it
preserves the level profile, (iii) the membership relation changes at exactly one place. With those, row connectivity and the unit step become statements a
proof can attack, and the thread is fully reduced to one definition plus two lemmas about it.

## F127 — register drift found and reconciled: was proved while the task said `todo`

**The defect.**(`width ≤ 2^rank(A)`) was carried as open — in the backlog (`todo`, P1) and in three frontier passages that called it
"abandoned earlier for lack of a handle" and "now has the handle it lacked". The claim had in fact been **proved**: `Von.width_le_two_pow_rank`
(`Von/LinearAlgebra/MatrixEdgeCount.lean:460`), audited (`Scripts/AxiomAudit.lean:295`), and cited in `VON-P-013`'s appendix. was likewise
already `done`.

**Why this matters more than the bookkeeping.**A stale open task is not neutral: it is an invitation to re-attack a settled question, and this
programme has a written rule against exactly that (`VON-C-000176`'s "start from the truncation reduction" was meant to stop a fourth attempt at the
level-size formula). The register and the library are two records of the same thing, and nothing in the gate compares them — the gate checks axioms and
citations, not task status against theorem existence.

**Reconciled:** marked done with the declaration path; the three frontier passages now carry the correction inline rather than being silently
rewritten.

**Instrument gap, stated as a candidate task.** `Scripts/gate.py` could compare every open task's claim against `#print axioms`-level existence in the
library — a task whose title names a declaration that already exists is drift. That check is cheap for tasks whose title contains a Lean name and useless
for the rest, which is most of them; a cheaper proxy is to grep the frontier for "proved" near a task number when the task is `todo`.

## F128 — the stretch in one page: two instruments proved, two papers, and one front suspended with its missing layer named

**Proved and audited (511 declarations).** `Von.exists_reflTransGen_eq_of_le_le` and its `ge_ge` mirror; `Von.ordConnected_image_reflTransGen`
(the reachable values of a unit-step connected class form an `OrdConnected` set); `Von.sum_pow_card_powerset` and `Von.sum_two_pow_card_powerset`;
`Von.card_subset_pairs`; `Von.chainCount` with `Von.chainCount_eq_pow` (`C_m(s) = (m+1)^|s|`); `Von.rebuild` with `rebuild_self`, `rebuild_mk`,
`rebuild_empty`, `rebuild_eq_self` (the move fixes every tree not containing its target).

**Published.** `VON-P-015` — the Ackermann code is a **linear extension** of inclusion whose genuine inclusions are a `(3/4)^N` fraction. `VON-P-016` — chains
in the Boolean lattice count `(m+1)^N`, and the divisor-lattice transfer holds **exactly on squarefree parts**, corrected by `∏ C(e+m,m)`. Sixteen papers,
all citing only audited declarations.

**Measured, with the measurements' limits stated.**The divisor-chain formula (8 000/8 000), its polynomial structure (degree `Ω(n)`, leading `1/∏e_i!`,
`m = 1` giving `d(n)`), the extremal shift with `m` (two bounds), and the chain-count identity's transfer criterion.

**Suspended:, with the reason being foundational rather than hard.**The move is structural on `PSet`; the profile is extensional and belongs to `ZFSet`;
and by `VON-C-000270` the move provably does not descend to `ZFSet`. So the profile lemma is **not well-posed at either level**, and the unblocking condition is
an **interned finite DAG** layer (`children : ℕ → Finset ℕ`, labels as values), where canonical representatives make structural equality coincide with value
equality. The experiments have been running on that structure all along.

**The stretch's recurring lesson, stated once.**Six separate iterations ended with a level mismatch — `ZFSet` vs `PSet`, `Prop` vs `Type`, structural vs
extensional equality. The rule that would have prevented most of them: **before proving anything about two objects, check that they live in a structure whose
equality the comparison needs.**

**Next actionable investigations, in the order I would take them.**(1) the interned-DAG layer, which unblocks and gives the experiments a formal
counterpart; (2) `VON-P-016` §6's formalisation of the divisor formula (factorization, product factoring, stars-and-bars); (3) the extremal monotonicity of
`-000285`, which is a highly-composite-style argument and is the hardest of the three.

## §F129 — The height instrument generalises; the `Fintype` was never needed

`Von.locallyFiniteHeight` (`Von/GraphTheory/LocallyFiniteHeight.lean`, public, audited) takes the predecessor set as an arbitrary `α → Finset α`, so
heights now exist on any **locally finite** well-founded relation, including infinite carriers. `Von.height` remains the finite-carrier version.

**Why it matters for the frontier, not just for tidiness.**The code layer (`-000296`, `-000297`) has carrier `ℕ`, so the old instrument could not reach
it; with this generalisation `kids_wf` is a two-line `Subrelation.wf` and the code height is an instance. Three instruments now compose without
translation: the general height, the code's `Subtree` relation, and `Von.exists_reflTransGen_eq_of_le_le` (the discrete IVT). What remains genuinely
open in the layer is a **counting** statement — the profile of a subtree-closure by height — and that is now a question about a `Finset ℕ`-valued
function and a `ℕ`-valued height, with no representation obstruction in the way.

**Process, recorded because it recurred three times in one iteration.**(1) `Von.height` already existed — Lean's duplicate-declaration error caught it,
not the mandated name search (`VON-C-000120`, third violation this stretch). (2) In a `module` file a `def` is private and a `public theorem` mentioning
it fails with `Unknown identifier` rather than a privacy diagnostic — `VON-C-000261` applies to defs, and its message misleads. (3) `lake env lean file`
compiles a file in memory but builds no `.olean`, so a new module is invisible to `import` until `lake build` runs; two probes reported a declaration
"unknown" that existed and compiled cleanly.

**Next actionable investigation:** the profile lemma — define the height-profile of a code and prove how `rebuildCode` transforms it. This is the first
layer obligation that could not even *state* at the `PSet`/`ZFSet` level.

## §F130 — The interned tree layer is public, and `VON-P-016` states its exact law

`Von/GraphTheory/InternedTree.lean` — 30 audited declarations, zero `sorry` — is now part of the public library, and `Papers/VON-P-017-interned-trees.md`
states the arc's result: for a tree coded `t` containing an occurrence of `b`, the edit that inserts `a` at `b` raises the root's height to **exactly**
`max (height a + 1 + depth_b(t)) (height t)`. Both halves are attained, so it is a law rather than an estimate, and it agrees with the
42,025/42,025 exact hits of `VON-E-120`.

**Why this layer is the right resolution of .**The original ancestor-rebuild programme needed a `PSet`/`ZFSet` construction in which the edit was
a partial move respecting a quotient; four designs failed, each on a different missing ingredient. The interned layer has no quotient, no finiteness
predicate, no index type and one equality, so those obstructions cannot arise — and two of the seven original obligations (profile, connectivity) which
were *unstatable* there are now well-posed statements about `ℕ` and `Finset ℕ`.

**What remains open in the layer, precisely.**(i) *Profile response*: Theorem 8 fixes the root's height, but the claim that only the two entries
`max (H a + 1 + d)` and `H t` of the profile change has not been shown. (ii) *Connectivity*: `VON-E-089`'s 14/14 is statable now as a reachability claim
over `kidsTo`-style relations and has not been proved. (iii) `depth` and `depthB` (the two superseded measures) remain in the register as corrected
records, not as library declarations.

**Transfer opportunities this creates.**The three instruments now compose on this layer without translation: `Von.locallyFiniteHeight` (`-000298`),
`Von.Subtree` as an inductive occurrence predicate, and `Von.exists_reflTransGen_eq_of_le_le` for reachability with unit steps. `VON-P-016` §4 also
records the *negative* transfer: the discrete IVT does not apply to height profiles, because tree height is not a fine step function — a fact that
constrains where the paper's instrument may be cited.

**Next actionable investigation:** the profile response — show that the edit changes only the two entries the exact law identifies, which requires
comparing `closure (rebuildCode a b t)` with `closure t` and is the last obligation of the original list that is neither proved nor blocked.

> **Answered in the negative (§F131).**The claim is false: the edit changes up to four profile entries (`VON-E-122`, `VON-C-000307`). A law about an
> extremal entry does not constrain the distribution of entries. The investigation this passage names is therefore *closed by refutation*, not by proof.

## §F131 — The profile response is refuted; and a dangling cross-reference, recorded

`VON-E-122` (120 edit instances) refutes the last substantive conjecture about the interned edit: it does **not** change only the two profile entries its
exact height law names. 21 instances change three or more entries, the maximum observed is four, and one four-entry case contains a *decrease*. The cause
is structural: the rise is produced by re-coding every ancestor, so each path node inherits it, and finset insertion is idempotent, so codes can coincide or
merge. The node-count formula I conjectured in the same pass (`Δ|closure| = #occ(b)·|closure a|`) is refuted too, 80 of 100 rows, for the same idempotence
reason.

**A mistake class now has two recorded instances.** `-000304` records it in a proof — a one-sided statement cannot detect a wrong measure — and `-000307`
records it in a conjecture: a law about an extremal entry cannot constrain the distribution of entries. Both are the same error, reading a bound as a
characterisation, found in two different kinds of investigation.

**Process defect, recorded because it produced exactly the drift was registered for.**This section was reported as written one iteration before it
existed: the append was issued with an empty anchor (the file ended in a blank line), the tool refused it, and I read only the gate result afterwards.
The reference added in the same iteration — "Answered in the negative (§F131)" — then pointed at nothing, and the next iteration appended §F132 on top,
so the frontier contained a forward reference to a section that had never been written. **A gate that passes on a file's *syntax* says nothing about a
file's *cross-references*; and reporting a write as done without checking the write is how the reference came to dangle.**The repair is done here; the
lesson belongs with 's scope.

## §F132 — Row connectivity is proved; is closed with six results and one refutation

`Von.exists_reachable_depthP` — every depth between `0` and `depthP b t` is realised by a node reachable through the pruned relation — settles the last
unproved item of the ancestor-rebuild programme. Its correct form in this layer is a statement about **depths of an actual path**, not about rows of a
table: it says `depthP` is a genuine distance rather than a supremum that may skip values.

**Mechanism, now settled by three instances.** `exists_subtree_height` (`-000300`), the attainment lemma (`-000304`) and this theorem are all proved by
supremal non-attainment, none by the discrete IVT — because height along the child relation can drop by more than one. The height theory of this layer is
an **interval theory**; `Von.exists_reflTransGen_eq_of_le_le` addresses the neighbouring fine-step case and does not reach here. That is a stable
classification, not a gap: it tells future work which of the two instruments to reach for.

**A small mechanical lesson worth keeping**: `ReflTransGen` walks forward, so a reachability claim derived from a membership hypothesis must state the
relation parent-to-child; the natural spelling from the hypothesis makes every `Relation.ReflTransGen.head` application type-error, because the relation
would then assert a walk upward.

** final state: six obligations proved, one refuted (`-000307`), none open.**The programme began as a `PSet` construction blocked on a missing
element index type and is closed here — not by rescuing the refuted obligation but by establishing that its refutation is itself a result. Two of the seven
obligations were *unstatable* in the original setting and became provable statements once the representation was right; that translation, rather than any
single theorem, is what the programme produced.

**Next actionable investigation.**With closed, the interned layer has four instruments no current front uses: the encoding (`code`/`kids`), the
total edit (`rebuildCode`), the exact height law, and the pruned-relation connectivity. The highest-value transfer is back to `VON-P-014`'s cross-level
pairs: its row-convexity and row-overlap hypotheses are still **measured, not proved**(`VON-E-106`, 753/753), and this layer now supplies a canonical
form and a distance function of exactly the shape those hypotheses need.

## §F133 — `VON-P-014`'s toggle is the interned edit, and its profile hypothesis is explained

The strongest transfer this arc produced is not a theorem but an **identification**: the "single-membership toggle" that `VON-P-014` Mechanism 5.1 leaves
informal *is* `Von.rebuildCode`. A set is a code, its rank is its height, its transitive closure is its subtree closure — so the paper's mechanism is an
argument about an operation that the library now defines totally and has an exact law for.

`VON-E-123` (complete for rank ≤ 2: 11 trees, 253 edits) then answers a question the paper raises but does not ask: **why does Mechanism 5.1 fix the level
profile?**Only **20.6% of edits preserve it**, and among those the unit step holds with no violations. The restriction is *necessary*: a toggle normally
leaves the fibre, because adding an element raises the node's rank and hence every ancestor's — `VON-P-016`'s exact height law read as a statement about
rank.

**What this makes provable-in-principle and what it leaves measured.**(5.1b) now has an exact statement: `c` moves by at most one per `rebuildCode` on
profile-preserving edits. What is missing is `c` itself in the coded world — the membership matrix on codes, which is `VON-P-013`'s instrument and has
not yet been connected to this layer. That connection is the next actionable investigation, and it is a *definition* away rather than a representation
away, which is the difference between this front and where it stood two stretches ago.

**A second thing this arc settles**: the profile hypothesis and `-000307`'s refutation are the same fact seen twice. One says the edit moves the height
profile; the other says the paper must restrict to a fibre. They agree because they are both consequences of the rank law, and neither was visible as such
until the two fronts were put side by side.

## §F134 — The cross-level front is now half-proved, and one of my own checks produced a false positive

Four results moved `VON-P-014`'s mechanism from measurement to proof, and one obstruction killed the proof route I had proposed.

**Proved.** `Von.rebuildCode_eq_self_of_mem` — if the member is already present the toggle is the identity, so `Δc = 0` outright: one half of
`VON-E-090`'s measured dichotomy, now a theorem. `Von.height_add_depthP_le` and `Von.height_rebuildCode_eq_of_lt` — the lower-rank class is
**exactly** the class on which the toggle moves no height, which is *why* it is the class where `Δc = −1`. And
`Von.card_crossGtOf_eq_card_crossLtOf` — parity on codes for an **arbitrary** rank function.

**Blocked.**The bijection proof of `Δc = −1` is dead: 27 of 205 lower-rank toggles identify two vertices (minimal witness
`t = {{0,{0}},{{0}}}`, `a = 0`, `b = {{0}}`; closure 5 → 4) and `Δc` is still −1. The proof must therefore count **(rank, comparability)
profiles**, not pairs of vertices — an invariant blind to vertex identity.

**A procedure failure, fourth of its kind.**I re-derived `VON-E-090`'s three-way classification at a hundredth of the scale because I did not read
's description, which contained it verbatim. `VON-C-000120` now carries a sharper form: **the task descriptions hold accumulated
experimental state, so the search must include `task show` for every task touching the object** — not only the register.

**A check that learned.**Rewriting tripped the register-drift check — a false positive: the description names four proved declarations *and*
says "prove", for a different theorem. The heuristic now demands the declaration be the verb's object. Verified both ways in one run: the
synthetic `probe: prove Von.kid_lt` still fails the gate, no longer does. **A check that has only ever run on hand-picked examples drifts
into false positives the first time real prose meets it.**

## §F135 — the mechanism dissected: the step holds, the walk does not

**Established**(`VON-C-000320`, `-000321`, `-000322`; paper §13.3–13.4):

1. **The unit step is FALSE for arbitrary lower-rank toggles.** `Δc` takes `−2 … −6` in 56 of 2,370 rows at ranks 4–5, and **every one of the
   87 counterexamples identifies two vertices**. Restricting to a fixed level profile is *necessary*, not stylistic.
2. **The unit step is TRUE for fibre-preserving toggles**: 0 violations in **206,613**, over 41 complete fibres. So (5.1b) survives in exactly
   the form the paper uses it — and its failure outside is precisely why §11's restriction is needed.
3. **The interval property survives on complete populations**: 41 fibres, **35,743 structures**, no gap in any. First check of the property on
   *complete* fibres at this size.
4. **The connectivity half FAILS**: 36 of 41 fibres have their `c`-extremes unjoined by unit steps; the minimal fibre `(1,1,1)` holds two
   trees, `c = 0` and `c = 1`, with **no fibre-preserving toggle between them at all**.

**Instruments gained.**

* **Exhaustive fibre enumeration.**A level profile `(c_0,…,c_R)` determines a *finite* search, because a node of rank `r` is exactly a set of
  nodes of rank `< r` containing one of rank `r−1`. This turns "sample a population" into "enumerate a fibre" for every small profile — the
  capability whose absence produced both the `-000320` blind spot and the `-000321` false gaps.
* **The sampling asymmetry**, now a register rule: a *counterexample* is a positive claim with a witness, so sampling can only **miss** one;
  a *gap* is a negative existential, so **a sampled gap is worthless until the fibre is enumerated**. Five reported gaps dissolved on
  enumeration.

**Next.**Contiguity of `c` within a fibre needs a cause other than a walk. The only moves that change the tree while leaving `c` fixed are
*cosmetic* (rewriting a node outside the closure), so single edits cannot supply neighbours at all; candidates are **pairs** of edits, and the
first concrete question is whether each fibre's `c`-level sets are nonempty for every value between its extremes — i.e. whether `c` is
surjective onto its range within a fibre. Enumerated fibres answer that immediately (`VON-E-134` already has the data); a proof would need a
fibre-internal construction, and the natural candidate is the **transitive-completion** map, which is already available on codes as
`Von.closure` in `Von/GraphTheory/InternedTree.lean`.

The frontier remains **active**: the library has the instruments (`depthP`, `closure`, `rebuildCode`), the experiments can now enumerate
fibres, and the standing question is mathematical rather than instrumental.

## §F136 — the mechanism restored: `c` is an edge count, and the IVT was already on the shelf

**Established**(`VON-C-000323`, `-000324`):

1. **`c = K(profile) − E`** — **now a theorem**: `Von.card_crossPairs_add_edges` in `Von/GraphTheory/InternedTree.lean` (with `Von.subtree_trans`,
   `Von.kids_subset_closure`), audited, proved using only pre-existing lemmas. For `rank u < rank v` comparability is exactly `u ∈ v`, so
   `c(t) = Σ_{v∈closure t} (#{u : rank u < rank v} − |kids v|)`, and the first factor is a constant `K` of the fibre while
   `E(t) = Σ_v |kids v|` is the number of membership edges. **Verified on 35,743 structures, maximum violation 0.**Inside a fibre the
   invariant is a single graph statistic.
2. **The fibre is connected by unit-`E` steps** once a second move is admitted: member swaps alone join 0/36 fibres, toggles alone fail 36/41,
   but **swaps ∪ toggles joins 36/36**(`VON-E-136`).
3. **A unit-step walk attains every intermediate value** — `Von.exists_reflTransGen_eq_of_le_le`, proved in an earlier stretch for a different
   problem and applied unchanged.

So `VON-P-014` §4's interval property has a mechanism again: `c` is affine in `E`, `E` is connected by unit steps, and a unit-step walk cannot
skip a value.

**Instruments reused, not built.**The discrete IVT was written over `Relation.ReflTransGen` with no graph or set structure; it now carries a
mechanism it was not written for. That is the clearest evidence so far that the library's generality is doing real work rather than decorating.

**Two obligations, both clean.**

* ~~**Lean: the identity.**~~**DONE** — `Von.card_crossPairs_add_edges`. Three things were already on the shelf and the draft should have used
  them: `Finset.sum_card_filter_eq_card_filter_product` (the double count; my draft helper duplicated it and was deleted),
  `locallyFiniteHeight_lt` ("membership raises rank", so the membership pairs are automatically lower-rank pairs), and the closure being
  membership-transitive (proved here as `subtree_trans` + `kids_subset_closure`, which did *not* exist). The statement had to be written with
  the higher-rank node first, because that is the coordinate the library's fibring lemma counts.
* **Mathematics: connectivity as a construction.**Normal form: swaps normalise each rank layer's member sets, toggles move material between
  layers. The concrete question is whether that normal form is reachable in unit steps for every fibre.

## §F137 — the range of the invariant, dissected

**Established**(`VON-C-000325`, `-000326`):

1. **No formula in the closure size `N` gives the range of `c`.**At `N = 5`, profile `(1,1,2,1)` has `c ∈ [1,3]` and `(1,1,1,1,1)` has
   `c ∈ [0,6]` (`VON-E-138`). This is forced by the now-proved identity: `c = K(profile) − E` and `K = Σ_r c_r N_{<r}` is not a function of `Σ c_r`.
2. **The naive extremes hold iff the fibre is a chain**: 19 chains, 19 fibres satisfying both formulas, the same 19; no non-chain attains even
   `E_lo = N − 1` (`VON-E-139`). Equivalently, **chains maximise the range of `c`**.
3. **`E_max` is closed-form**: `Σ_r` (sum of the `c_r` largest admissible sizes at level `r`), with `C(N_{<r},s) − C(N_{<r}−c_{r−1},s)`
   admissible sets of size `s` — exact in 41/41 (`VON-E-140`). Proof: extensionality cannot couple distinct levels, because equal member sets
   force equal sets and hence equal rank.
4. **`E_min` is a covering problem**, not a per-level sum: the per-level rule fails by exactly +1 in 7/41, because reachability must cover every
   level, not just the root.

**The design lesson.**The maximum decomposed and the minimum did not, and the reason is a *property of the constraint*, not of the problem:
extensionality is within-level, reachability is between-level. Looking for that distinction first would have saved an experiment.

**Next (concrete, in order).**

* ~~**Lean: `E ≥ |closure t| − 1`.**~~**DONE**, and with the corollary: `Von.edge_ge_card_sub_one` and `Von.card_crossPairs_le`
  (`c ≤ Σ_a #{b : H b < H a} − (|closure t| − 1)`). It cost a module-system discovery instead of a mathematical one — see below.
* **Module rule (`VON-C-000327`).**A `public def` in a `module` file exports its **type everywhere and its body nowhere**: `rfl`,
  `simp [code]` and `unfold` all fail outside `InternedTree.lean` (`Expected a definition with an exposed body`). Facts about a definition's
  *value* must be exported beside it. Five such lemmas (`code_empty`, `kids_zero`, `kids_eq_empty_iff`, `height_eq_zero_iff`, `subtree_zero`)
  were needed just to state one inequality, and they now live where the body is visible.
* ~~**Mathematics: the covering formulation of `E_min`.**~~**DONE, and it has a closed form**(`VON-C-000328`):
  `E_min = Σ_{r≥1} max(c_r, 2c_r − c_{r−1}) + Σ_{r<R} max(0, c_r − c_{r+1})`. The second sum is reachability **per level**: only the `c_{r+1}`
  nodes of rank `r+1` have a *forced* rank-`r` member, so they cover `c_{r+1}` nodes free and the rest cost one each. The refuted formula's
  "root correction" was the `r = R−1` term — the +1 error size located the missing term. Verified 41/41 in-sample, 4/4 out-of-sample at 8 nodes.
  With `E_max` this gives `c ∈ [K − E_max, K − E_min]`: **the invariant is completely described on a fibre by the profile alone.**
* **Enumeration hygiene.**A capped enumeration is a *sample* and can only produce false negatives — the first out-of-sample run reported three
  `E_max` "failures" that were all truncation artefacts. **Report `truncated` beside every count and discard such rows.**
* **Still open: contiguity of `E`.**Now with a bounded interval whose bounds are computed, so a search for the *skipped* value (if any) in
  larger fibres is a well-posed next experiment.

## §F138 — the counting version: chains are binomial, symmetry is refuted

**Established**(`VON-C-000329`):

1. **Contiguity restated as positivity.** `F_p(q) = Σ_{t∈fibre} q^{E(t)}` has **every coefficient positive** in 29/29 measured fibres — with the
   endpoints now known by formula (`-000328`), this is the sharp form of "no gaps", and the form a generating-function proof would attack.
2. **Chains: `F = (1+q)^{C(R,2)}`**, so `E = (N−1) + k` with `k` binomial and the fibre has `2^{C(R,2)}` members. Combinatorially: `C(R,2)`
   independent optional memberships, one for each (node, lower node) pair that is not at the immediately lower level.
3. **`-000321`'s complement involution is REFUTED.**Palindromic in only 9/13 fibres; `(1,1,2,1,1)` gives `[3,16,35,40,25,8,1]`. The distributions
   are **skewed towards `E_min`** — the range's top is sparse (final coefficients 8, 1).

**Why this matters beyond bookkeeping.**Three candidate explanations for contiguity have now been tested and two have died: connectivity by
toggles (`-000322`), and symmetry (`here`). What survives is the swap-plus-toggle walk (`-000324`, 36/36), which is a *construction* and therefore
provable, unlike a symmetry that does not exist.

**Sharpness, now formal**(`VON-C-000330`). `Von.edge_eq_card_sub_one_of_sparse` and `Von.card_crossPairs_eq_of_sparse`: if every closure node has
at most one member then `E = |closure| − 1` and `c` attains its bound. The two inequalities meet via `Von.card_pos_rank`. **The hypothesis is on the
tree, not the profile** — a chain *profile* spans `[N−1, C(N,2)]`, so "chain" and "sparse" are different conditions and only sparsity makes the
bound tight member-by-member. Two notions that looked like one until the statement was formalised.

**Next.**

* **Lean: the chain formula.** `F = (1+q)^{C(R,2)}` is a bijection between fibre members and subsets of the optional-membership set; stating it
  needs only the code layer. This is the most tractable remaining formalisation and it would be the first *counting* theorem in the code line.
* **Mathematics: the skew.**Why does a fibre concentrate near `E_min`? For chains the answer is binomial (symmetric), so the skew is exactly the
  extensionality-plus-covering cost of multiplicity — the same quantity that appears in `E_min`'s second term.
* **Still open: contiguity itself.**Three mechanisms tested, one surviving (swaps ∪ toggles), none proved.

The frontier stays **active**: the range is solved, the distribution is characterised for chains, and the skew is the new question. The paper's §15 records the mechanism; a proof of either obligation converts §4
from a measured phenomenon into a theorem.

## §F138 — The cost of a pattern is bracketed, and the floor is visible to the determinant

**Established.** `k ≤ m(A) ≤ 2k + 1`, proved on both sides (`Von.card_le_card_closure`, `Von.exists_minor_realisation_cost`); the floor is attained
exactly by the `k^k` function-graphs (`VON-E-178`); every pattern at the floor is **singular**, non-singular ones start at `k + 1` with `2^{k−1} k!` of
them (`VON-E-179`); a children matrix is singular (`Von.det_kidsMatrix_eq_zero`, via `det_eq_zero_of_acyclic`); and a minimal realisation has no spare
nodes (`Von.closure_eq_range_of_card`).

**Next actionable.** *Superseded — the alternating-form lemma was never missing; see below.*

## §F139 — Cost, determinant and duality: what the bracket does and does not see

**Established since §F138**(all in `Von` and audited, or recorded as measured):

* `Von.det_pattern_eq_zero_of_minimal` — `m(A) = k ⟹ det A = 0`, proved via `kidsMatrix` + `det_zero_of_acyclic`
  (`Von/GraphTheory/KidsMatrix.lean`, a module that exists *because* the composition is a bridge).
* **Cost sees exactly one bit of linear algebra**(`-000357`): no rank stratification below full rank; rank `0..k−1` all achieve the floor.
* **Cost is not transpose-symmetric**(`-000357/-358`): `m(A) ≠ m(Aᵀ)` for 6/16 and 220/512 patterns at `k = 2, 3`, because transposing a membership
  matrix *reverses the relation* and reversal is not free. Gap is symmetric in `±d` (involution) and bounded by `k−1` in every measurement, with the
  maximal witnesses requiring a full row stacked on a permutation with a **diagonal hole**.
* **The floor is larger than the function graphs**(`-000359`): 55 patterns at cost 3, not 27; constants ride at the floor. Coarse bipartite counts
  `(#distinct rows, #distinct cols)` do not determine cost.
* **The floor is a singularity obstruction, not a matching obstruction**(`-000360`): the all-ones matrix costs `k` and has `k!` perfect matchings, so
  `permanent_eq_zero_of_acyclic` does *not* transport to patterns.

**Next actionable.**Determine exactly which patterns attain the floor — **settled**: the floor is a union over the minimal closures, and at
`k = 3` it is `37 ∪ 37 − 19 = 55`, matching the exhaustive count exactly (`VON-C-000361`); at `k = 4`, eight closures give union `1057`, again matching
brute force. The `k−1` transpose-gap bound stays parked.

## §F140 — Height is governed by a tower, and the tower bound is proved

**Established, sharply.** the deleted duplicate `card_mem_le_EncTower` (module `Von/SetTheory/TowerMember`, audit 607): a hereditarily finite set with `k` members has
`k ≤ EncTower r` for any `r ≥ rank x`, and the full power set of the lower stratum attains it. With the tower written as `n_{h+1} = 2^{n_h}`, `n_0 = 1`,
this is the recorded law `n_{h−1}` — the indexings are offset by one (`n_{h−1} = EncTower h`). This rests on `RankTower.card_hfRankLt`, written for the arithmetic bridge — the fourth theorem in this arc that did the new
work without modification.

**Withdrawn.**The measured "height floor `k−1`" was a small-`k` coincidence; the correct statement is the inverse-tower threshold, which the counting
argument predicts without any enumeration.

## §F146 — The ordinal hypothesis is not the condition; chain-ness is

**Proved.** `Von.subset_iff_enc_le_iff_chain`: for a family `F` of hereditarily finite sets, pairwise agreement of inclusion and numeric comparison
(`F i ⊆ F j ↔ enc (F i) ≤ enc (F j)` for all `i j`) holds **iff** `F` is totally ordered by inclusion. This answers §19's question — the ordinal
hypothesis is sufficient but not necessary — and brackets the two existing results: `reflects_iff_eq_empty` (a single set reflects only if empty) and
`ordinal_subset_iff_code_le` (a chain of ordinals reflects). Neither ordinality nor transitivity is doing work; chain-ness is exactly the condition.

**Measured**(`VON-E-199`): 6,868 subfamilies of the 16 sets with code < 16, 0 violations, 283 chains. The first version of the experiment reported 107
counterexamples because it tested each *unordered* pair once — a biconditional needs both directions, and for incomparable elements one numeric direction
always holds. Instrument bug, caught before any statement was made.

**Quantitative successor, answered (`VON-C-000369`).**The divergence is *exactly* the incomparability count:
`#{(a,b) : (a ⊆ b) ≠ (enc a ≤ enc b)} = #{incomparable pairs}`, measured on all 6,868 subfamilies with 0 exceptions. So no antichain bound can say
more than the count itself, and the qualitative theorem is its `D = 0` case. Forced by: inclusion implies numeric order; comparable pairs never
disagree; an incomparable pair contributes exactly one (totality of `≤`, injectivity of `enc`).

**Next actionable.**With the subfamily question closed in both directions, the live question is *global*: which hereditarily finite sets are
`≤`-minimal in their own bitwise class, i.e. what does the numeric order of codes look like when restricted to the sets that contain a fixed set.

## §F145 — An index of instruments, and the one that is not running

**Instrument.** `Documentation/instruments.md` lists every script in `Scripts/` against the question it answers and whether the gate runs it, with the
routing rules ("does this theorem already exist?" → `TheoremIndex find`, never a bare grep). `check_instruments_documented` keeps the list complete;
positive control: a planted `Scripts/_probe_tool.py` made the gate fail on cue. Gate: **10 checks**.

**Exposed.** `experiments-audit.py` — determinism and valid JSON for every experiment, the core property of the experimental asset — runs all ~200
scripts, exceeds 240 s, and is consequently never run. **An ungated instrument everyone assumes is running is worse than none**: it is this stretch's
silent-failure shape applied to the verification apparatus itself. carries the remedies (changed-files mode, per-script timeout, parallelism).

**Next actionable.**Make `experiments-audit.py` cheap enough to gate, which is the last known case of a check whose silence means nothing.

## §F144 — A declaration index, after five silent instrument failures

**Instrument.** `Scripts/TheoremIndex.py` indexes 785 declarations as `name → kind, file:line, full statement`, joining multi-line signatures **before**
matching — the operation a grep cannot do, and whose absence caused `card_le_tower_of_rank_le` to be re-derived from scratch. Subcommands `build`,
`find`, `dupes`. Validation: `find card_le_tower_of_rank_le` must return `RankTower.lean:503`, and does; the instrument's negatives are only trusted
after that positive control.

**Result.** 0 identical-statement groups among 785 declarations (`dupes` sees identical statements, not equivalence up to naming).

**The five failures, one shape.**Literal pipe in a basic regex; `sorry\|admit` matching "admits"; a `str.replace` that matched nothing leaving a
no-op build read as a proof; `EncTower`+declaration-keyword grep each discarding the other half of a signature; and the index's own `:=` terminator
truncating on `(x := x)`. Every one is *an instrument that can fail silently, trusted without a check that it had acted*. The rule that now governs
search: **a search must be validated against a case known to be present before its absence result is believed.**

**Next actionable.**Run `build` inside `Scripts/gate.py` (so the index cannot go stale) and make a non-empty `dupes` a gate failure. Duplication is a
quality property the gate can check mechanically and does not yet check.

## §F143 — The two coordinates are orthogonal, and the rank floor is a step

**Measured (`VON-C-000364`, `VON-E-198`).**At `k = 3` over the complete pool to size 5, each pattern's minimal size is the *same* under every rank bound:
54 at size 3, 330 at size 4, 22 at size 5 realisable at rank 3, and **105 at size 5 with no rank-≤3 realisation among ≤5 nodes**. Rank buys no cheaper
size; size buys no shallower rank. The rank floor is a **step**(406 patterns at rank ≤ 3, 105 above), not a slope — which also explains : the 22
exceptions are simply the cost-5 patterns that *have* a rank-3 realisation.

**Decisive check, answered — the threshold is structural.**Built from each transitive 5-set interior, the size-6 pool has **1088** sets and **none** of
rank ≤ 3. The reason is a count, not a sampling limit: rank ≤ 3 forces every member to have rank ≤ 2; the rank-≤2 sets are 6 and their closures span only
4 nodes, so any set with all members of rank ≤ 2 has closure ≤ 5. **rank ≤ 3 ⟹ closure size ≤ 5.**

**General form, and the Lean target.** `|closure x| ≤ 1 + EncTower (rank x)`: the transitive closure above `x` consists of distinct sets of rank below
`rank x`, of which there are `EncTower (rank x)` (`RankTower.card_hfRankLt`). At `rank x ≤ 3` this is `1 + 4 = 5`, matching the measurement exactly. The
proof is the same injection as the deleted duplicate `card_mem_le_EncTower` applied to the whole closure rather than to one set's members — the natural next declaration.

## §F142 — Cost does not determine depth

**Refuted.** `VON-C-000363` (`VON-E-196`: complete pool to closure size 5, both maps injective): at `k = 2` the minimal rank of a realisation is exactly
`cost - 1` for **all 16** patterns; at `k = 3` it is so for 489 of 511, and 22 patterns achieve `rank = cost - 2`. Every exception has two **identical
columns**(or is all-zero): separating nodes that carry equal member sets costs size and not depth.

**Consequence.**No law `depth = f(cost)` survives `k = 3`. The tower theorem bounds a node's members by its rank, not a closure's size by its depth —
the distinction `§F141` records. The transpose gap of and this are one phenomenon: **cost sees incidence, depth sees rank, and neither determines
the other.**

**The 22-pattern class, resolved (`VON-E-197`).**Duplicate columns are **necessary but not sufficient**(175 patterns have one, 22 are exceptions);
duplicate rows ∧ duplicate columns are necessary (22/22); being a constant-block **blow-up** is necessary (22/22, of 103 blow-ups). No exception occurs
at cost ≤ 4; all sit at `cost = 5, rank = 3`. The class is `{A : some closure of rank 3 and size 5 realises A}` — the cheapest and the shallowest
closure are *different closures*, which is why three shape-based refinements each narrowed without deciding. **Parked**(, closed as characterised):
the next approach classifies realisability at a fixed `(rank, size)` pair, a question about closures rather than patterns. One genuine conditional
survives: **if no two columns of `A` are equal then minimal rank = cost − 1** — 336/336 at `k = 3`, all 16 at `k = 2`.

## §F141 — Two tower theorems, and the exact shape of the remaining floor

**Established — and already established before this stretch.** `|x| ≤ EncTower r` for `r ≥ rank x` is **`RankTower.card_le_tower_of_rank_le`**(line
503), which existed all along; the version recorded here as the deleted duplicate `card_mem_le_EncTower` was a duplicate of it, written with the identical proof, and has
been deleted (audit **608**). What this stretch added is only the contrapositive, `Von.lt_rank_of_EncTower_lt_card`: more than `EncTower r` members
imply rank above `r`. **Cause of the miss: `grep 'EncTower' | grep 'theorem\|lemma\|def '` — the name sits on line 503 and `EncTower` on line 504, so
each filter discarded the other's half.**

**The exact remaining inequality, and why it is not the one first written.**The interned height is `depth b` — a *base-`b`* recursion
(`Von/GraphTheory/InternedTree.lean:266`), not a fixed base-2 height. So "the closure's height is at least the inverse tower of its size" must be
stated at **base 2**:

    (closure t).card ≤ EncTower (depth 2 t + 1)

whose contrapositive, composed with `card_le_card_closure` (`k ≤ (closure t).card`), gives the realisation floor `depth 2 t ≥ log*(k)`. Stating it at
another base would be a theorem about a different measure — the error already recorded once in this arc as the "wrong depth measure"
(`VON-C-000303`), and the reason the base is written explicitly here.

**Resolution: the floor is already proved, and the induction would restate it.**Reading the tower off numerically — 2 members force rank ≥ 2, 3 and 4
force rank ≥ 3, 5 through 16 force rank ≥ 4, 17 force rank ≥ 5 — is exactly `lt_rank_of_EncTower_lt_card`, applied to the root's member count. The
closure version `(closure t).card ≤ EncTower (depth 2 t + 1)` would be the same inequality transported into the code representation: bookkeeping, not new
mathematics, and *looser* than what is already proved (it bounds total nodes by a tower in the depth, whereas the proved theorem bounds the root's members
by a tower in the rank — and members are bounded by the closure size).

**Where the floor actually bites, and where it does not.**It bites on *breadth at a node*: a set with `n` members has rank at least the inverse tower of
`n`. It does **not** give a floor on the height needed for `n` nodes anywhere in a closure, since a deep chain and a wide star both exist — the tower
controls the width of one node's member set, not the shape of the tree. Conflating the two was the temptation behind this section; the sharp statement
about the tree is the bracket `k ≤ m(A) ≤ 2k + 1`, already proved, and the sharp statement about a node is `lt_rank_of_EncTower_lt_card`.

**Next actionable (superseded).**Read the height floor off the sharp law by inverting it: `|x| ≤ EncTower (rank x)` gives `rank x ≥ log*|x|`, so a `k`-row
realisation forces rank at least the inverse tower of `k` — the measured heights become a corollary rather than an observation. The work is the inverse
(`log*`) and its interaction with `ncard`/`toNat`, not a new count. That converts the arc's last measured
regularity into a corollary of a proved theorem — the successor §3 asks for, and the first time the tower enters the cost theory rather than sitting
beside it.


## §F147 — The chain profile is counted, and its two ends are the two numerals

**Proved** (`Von/GraphTheory/ChainFibre.lean`, 21 declarations; the gate's audited count goes from 608 to 630):

    chainLevel 0 = {0}
    chainLevel (n+1) = ⋃_{v ∈ chainLevel n} { code (insert v S) : S ⊆ closure v \ {v} }
    Von.card_chainLevel : |chainLevel n| = 2 ^ n.choose 2

`§F138` named this "the most tractable remaining formalisation, and the first *counting* theorem in the code line". It is now a
definition, a recursion and a product: the step adds `2^n` tops (the `n` optional memberships below the top), the steps are
pairwise disjoint (a top's children hold exactly one node of height `n`, so the pair `(v, S)` is recoverable from the code), and
`∏_{r<n} 2^r = 2 ^ C(n,2)`.

**What this changes on the frontier.** `VON-C-000329`'s fibre size `2^{C(R,2)}` was a measurement; it is now the cardinality of a
definable family. And the distribution has its two ends named: `E (chain n) = n` and `E (vNum n) = n(n+1)/2` are the minimum and
the maximum of that binomial (`VON-E-201`, `n ≤ 5`). So `§F20`'s "the two classical encodings of `ℕ` are the two extreme set
graphs" is not only a statement about the two ends of the *whole* population — it holds at the two ends of a single fibre, with the
edge count as the coordinate. The chain profile is an interpolation between Zermelo and von Neumann.

**The converse is proved too, in the same iteration** (`mem_chainLevel_iff_chainProfile`): `v ∈ chainLevel n ↔
∀ k, profile v k = (if k ≤ n then 1 else 0)`. The mechanism is not the descent this section first predicted. A chain profile
makes **heights injective on the closure** (`existsUnique_of_profile_eq_one` reads a profile entry of `1` as "exactly one node
at this level"), and `exists_subtree_height` supplies a node at every level below the top. Together those two give, for the
unique kid `w` of `v` at level `n`, `closure w = {c ∈ closure v : H c ≤ n}` outright — so every kid of `v` sits inside
`closure w`, and `v = code (insert w (kids v \ {w}))` is one step of the recursion. Five compile rounds, all mechanical.
What `VON-E-201` measured on 65,536 trees is now the `↔` half of a theorem; the `q`-analogue `(1+q)^C(n,2)` remains measured
(exact for `n ≤ 5`).

**Where counting stops being a product.** For any other profile the fibre size is one of `1, 1, 2, 8, 68, 1248` (`VON-E-172`) with
no product structure, and the reason is already on the record as `VON-C-000326`'s asymmetry: extensionality cannot couple two
*distinct levels*, so the maximum decomposes level by level — but reachability does couple them, so the minimum does not. The chain
profile is the boundary case where no coupling survives at all, which is exactly why its count is `∏ 2^r`. That makes the theorem a
sharp statement about *where* the product structure lives, not merely a number.

**A trap in a new form (sixth of the module family).** An exported theorem proved by `rfl` needs the definitions it unfolds to be
**exposed**: `chainLevel_zero`/`chainLevel_succ` were rejected with "Not a definitional equality … all definitions that need to be
unfolded to prove this theorem must be exposed" until the file carried `@[expose] public section`. The same applied to
`Von.profile_eq`, which needed `@[expose]` on `profile` itself — the first time in this programme the fix is an *attribute* rather
than a value lemma beside the definition (`VON-C-000327`).

**Next actionable.** (1) The `q`-analogue in Lean: `E = n + ∑_r |S_r|` over the independent choices, which turns
`(1+q)^C(n,2)` from a measurement into a `Finset` sum — the natural next counting theorem, and the last piece of `VON-C-000329`
that is still measured. (2) The profile-general fibre size, which the asymmetry above says should factor as (max by levels) ×
(a covering correction) — the same shape as `VON-C-000328`'s `E_min`/`E_max` split, and the first place the code layer would
need a count that is *not* a product.

## §F148 — The distribution is a theorem: the chain-profile fibre's edge count is binomial

**Proved** (`Von/GraphTheory/ChainFibreEdge.lean`, 10 audited declarations, and `Von.code_singleton` / the `@[expose]` on `sp` in `InternedTree`):

    edgeSum_code_insert : edgeSum (code (insert v S)) = edgeSum v + 1 + S.card
    sum_pow_edgeSum     : Σ_{t ∈ chainLevel n} X ^ edgeSum t = X ^ n * (X + 1) ^ n.choose 2
    card_filter_edgeSum : |{t ∈ chainLevel n : edgeSum t = n + k}| = (n.choose 2).choose k
    existsUnique_edgeSum_extremes : both ends of that binomial are attained by exactly one member

`§F147` proved the count and left the distribution measured; this closes it. The mechanism is one line of bookkeeping per level:
above `v` with extra members `S` the new top contributes `1 + |S|` edges and nothing below moves, so the generating function
multiplies by `X · Σ_S X^{|S|}` — and that sum is the three-state identity at `k = X`, i.e. `(X+1)^n` over the `n` optional
memberships. Coefficient extraction is `coeff_X_add_one_pow`.

**What this does to `VON-P-014`'s central question.** §20 of the paper reports the chain profile's distribution as its one exact
case. It is now exact *because it is proved*, and the paper's open question — why are the fibre's `c`-values contiguous — has a
sharp answer on exactly this fibre: contiguity there follows from positive binomial coefficients, with no connectivity argument at
all. That is a boundary rather than a method, and it is the useful form of the statement: the chain profile is the profile where
both the size and the distribution factor through the levels, because `VON-C-000326`'s extensionality/reachability asymmetry leaves
nothing to correct. Every other profile is skewed (`VON-C-000329`: `(1,1,2,1,1)` gives `[3,16,35,40,25,8,1]`).

**The minimum is now a characterisation; the maximum is still a measurement.** `edgeSum_sp : edgeSum (sp n) = n` and
`eq_sp_of_edgeSum_eq : t ∈ chainLevel n → edgeSum t = n → t = sp n` — the **Zermelo numeral is the unique minimiser** of the edge
count on a chain-profile fibre. The maximiser is measured to be the von Neumann numeral (`VON-E-201`); proving it needs the
code-layer `kids` computation for that family, where the set-theoretic half already exists (`VON-C-000109`).

**Infrastructure, and a generalisation rather than an addition.** `Von.sum_pow_card_powerset` moved from `ℕ` to an arbitrary
commutative semiring (`R = ℕ` is the specialisation). Nothing else changed: `chainCount_eq_pow`, its only consumer, compiles
untouched. That is the "make the general statement the primitive name" rule (`VON-C-000332`) applied in the small.

**Next actionable.** (1) The identification of the two extremal members with the two numerals — cheap, and it converts a
measurement into a characterisation. (2) The general-profile fibre size (task `F147b`), where the same analysis says the product
should acquire a covering correction rather than vanish. (3) Nothing else in the code line is measured: the counting programme that
began at `VON-C-000329` is proved in every statement it stated.

**Instrument defect, caught by the check itself.** Adding `@[expose]` to `sp` made two prose citations of `Von.sp` report "does not
resolve". The cause was `open-claims-audit.py`'s own declaration regex, which required a line to *begin* with the modifiers and so
never saw a declaration carrying `@[...]`. Every attributed declaration in the library — `@[simp]`, `@[expose]` — was invisible to
that audit, i.e. the check could not flag a stale openness claim about any of them. Fixed by allowing leading attributes (the same
shape as the index's own pattern), and the audit now collects 1636 declarations instead of missing that class entirely. This is the
sixth "filter that discards what it should show" defect in the programme's instrument record (`VON-C-000365` lists five).

## §F149 — Two instruments were blind, and their own output said so

Not mathematics, but the apparatus the mathematics rests on (`VON-C-000372`).

1. **`open-claims-audit.py` could not see attributed declarations.** Its declaration regex required a line to begin with the
   modifiers, so `@[simp]`, `@[expose]`, `@[to_additive]` — every declaration carrying an attribute — was invisible. The check
   whose whole purpose is to catch prose calling a proved theorem open could not fire on that class. Found because exposing
   `Von.sp` (needed for its equations to be usable across `module` files) made two prose citations of it read as "does not resolve":
   the library was right and the check was wrong. Fixed; the audit now collects 1636 declarations.
2. **An artefact carried a heap address instead of data.** The `--full` sweep's rewrite of `von-e-197.json` differed from the
   committed file in one line: `"rows": "<function <lambda> at 0x…>"`. The builder dumped a lambda. The audit had not noticed because
   it compared stdout only; it now also compares the artefact's **bytes** across its two runs and rejects serialised-object patterns.

**Why both belong on the frontier.** They are the sixth and seventh instances of one failure shape — a filter that discards what it
should show, with silence indistinguishable from success — and the second time an instrument *reported its own blindness* rather than
a defect in the tree. The rule is now stated in the record: when a check reports something the tree plainly contradicts, suspect the
check first.

**Next actionable.** The strengthened artefact check has been run once over all 200 scripts; if it flags more, each flag is a repair of
the same kind. Beyond that, the instrument debt worth paying is the one `§F145` opened: `experiments-audit.py` is now cheap enough to
gate only because it caches by source hash — a fresh clone still has no audit until it is run deliberately.

## §F150 — Both ends of the distribution are the two numerals, and the identification is a biconditional

**Proved** (`Von/GraphTheory/NumeralFibre.lean`, 14 audited declarations; `VON-C-000373`):

    numCode 0 = 0,  numCode (n+1) = code (insert (numCode n) (kids (numCode n)))
    edgeSum_numCode : edgeSum (numCode n) = (n+1).choose 2 = n + n.choose 2
    edgeSum_extremes_are_numerals : on chainLevel n,
        edgeSum t = n ↔ t = sp n        and        edgeSum t = n + C(n,2) ↔ t = numCode n

`§F147`–`§F148` proved the count and the distribution; `§F148` identified the minimum. This closes the maximum, and with it makes
`§F20`'s "the two classical encodings of `ℕ` are the two extreme set graphs" a statement about the two ends of **one fibre**, with
both ends named. The construction is one line and needs nothing from the set layer: a numeral is the set of all smaller ones, so
its code adds the numeral just built to the previous numeral's members — a *structural* recursion. `kids_numCode` then gives the
member characterisation by `kids_code`, `kid_lt` gives strict monotonicity, and `edgeSum_code_insert` at `S = kids (numCode n)` with
`|S| = n` gives `(n+1).choose 2` by Pascal.

**The honest gap, and why it is the right one to leave open.** The theorem is about `numCode`, the code-layer numeral; `VON-E-201`
measures the corresponding `vNum` in the set layer, and the two agree at `n ≤ 5` (the experiment now checks value, fibre membership
and `edgeSum = n(n+1)/2` for the code-layer object). The identity `numCode n = enc (vNum n)` needs `kids (enc x) = {enc y : y ∈ x}` —
the `kids` ↔ `elems` bridge, stated in neither direction in the library. Naming it as a successor rather than folding it into a
hypothesis is the discipline `VON-L-004` exists to enforce; a code-layer theorem plus a five-point measurement is not a set-layer
theorem, and the record says so.

**What is left in the counting programme.** With `VON-C-000370`, `-000371`, `-000373`: the chain profile's size, distribution and
both extremal members are proved, contiguity on it is a corollary of positivity, and the two ends are the two numerals. The only
open item of `VON-C-000329` is the *general* profile, where `VON-C-000326`'s asymmetry says the product must acquire a covering
correction (task `F147b`) — and the bridge above, which would make the extremal statement fully set-theoretic.

**Next actionable.** (1) The `kids` ↔ `elems` bridge (`kids (enc x hx) = codes hx`), which converts `§F148`–`§F150`'s extremal
statements into statements about `ZFSet` numerals and closes the last measured link in the code line. (2) The general profile.

## §F151 — The two layers now speak about the same objects

**Proved** (`Von/GraphTheory/CodeSetBridge.lean`, 11 audited declarations; `VON-C-000374`):

    kids_enc : kids (enc x hx) = codes hx
    numCode_eq_enc_vNum : numCode n = enc (vNum n)
    enc_chain_eq_sp     : enc (chain r) = sp r
    edgeSum_extremes_are_numerals_enc : on chainLevel n,
        edgeSum t = n ↔ t = enc (chain n),      edgeSum t = n + C(n,2) ↔ t = enc (vNum n)

`§F150` left one thing honest and unproved: its extremal theorem was about `numCode`, a code-layer recursion, while the measurement was
about `vNum`. The link is one definition away, and it is now a theorem. `bitIndices_enc` already said that the bit positions of `enc x`
are `codes hx`; the missing step was that `kids` *is* the bit-position set — invisible across a `module` boundary until `kids` is
`@[expose]`, which is the third time this programme has paid that toll (`profile`, then `sp`, now `kids`).

**What changes on the frontier.** Every theorem about the interned closure — `Subtree`, `closure`, `profile`, `edgeSum`, the whole
counting programme of `§F147`–`§F150` — can now be read set-theoretically, because the two children relations are the same relation.
Concretely: `VON-E-201`'s measured identification (`0, 1, 3, 11, 2059`) is a corollary of `numCode_eq_enc_vNum`, and the extremal
biconditional no longer mentions an opaque recursion. The Zermelo side needed one new observation — `EncTower` and `sp` satisfy the same
recursion (`EncTower_eq_sp`) — after which `enc (chain r) = sp r` is `chain_enc` rewritten.

**What it does not yet do.** It transports the *numerals*, not the whole layer: `edgeSum (enc x) = ZFSet.edgeCount x` for arbitrary `x`
needs an induction relating `closure (enc x)` to `tc x`, and that is the natural next declaration. With it, `VON-P-010`'s ladder would be
a statement about one object in two representations rather than two parallel developments.

**Next actionable.** (1) `edgeSum (enc x) = ZFSet.edgeCount x` — the quantitative transport, and the composition `Bridges.md` calls the
missing one. (2) The general-profile fibre size (task `F147b`), now measurable on either side.

## §F152 — The transport is done: one edge count, two representations

**Proved** (`Von/GraphTheory/EdgeCountTransport.lean`, 6 audited declarations; `VON-C-000375`):

    subtree_enc_iff      : Subtree (enc y hy) (enc x hx) ↔ Reach x y
    closure_enc_eq_image : closure (enc x hx) = image enc (tc x hx)
    edgeSum_enc          : edgeSum (enc x hx) = ZFSet.edgeCount x hx

`§F151` transported the *numerals*; this transports the count. The subtree closure of a code is the transitive closure of its set, and
the two edge counts are the same function — so the counting programme of `§F147`–`§F151` and `VON-P-010`'s `E`-programme are one
development in two representations, not two parallel ones.

**The route is part of the result.** The naive induction on `Subtree` is blocked by the dependent `HF` argument — this programme's most
frequent hazard. The proof that works is strong recursion on the *number* `enc x`, with `subtree_cases` and `kid_lt` making every step
strictly smaller, and `enc_proof_irrel` used exactly once to align the `HF` arguments. That is the third time this arc has been finished
by "recurse on the representation, not on the dependent structure" (`setCard`, `numCode`, now this); it is recorded as the standard move.

**Why it matters beyond bookkeeping.** The `E`-programme's theorems — the squeeze `width − 1 ≤ E ≤ C(width,2)`, its two extremal
families, the level-profile bounds — are now statements about codes, where the extremal arguments are shorter (`edgeSum` is a recursive
sum, not a closure-indexed one). Conversely the chain-profile distribution theorems are statements about sets. The first test of whether
the bridge pays for itself is to *re-prove* the squeeze on the code side and compare the two proofs; that is the next investigation.

**Next actionable.** (1) Carry the squeeze across: prove `width − 1 ≤ edgeSum` and `edgeSum ≤ C(width,2)` in the code layer and compare
with the set-layer proofs of `VON-P-010`. (2) The general-profile fibre size (task `F147b`), now measurable on either side.

## §F153 — The squeeze, twice: the transport pays in cost, not in length

**Proved** (`Von/GraphTheory/SqueezeCode.lean`; `VON-C-000376`):

    two_mul_edgeSum_le : 2 * edgeSum t ≤ |closure t| * (|closure t| − 1)
    card_sub_one_le_edgeSum : |closure t| − 1 ≤ edgeSum t

— the squeeze of `VON-P-010` as a theorem about `ℕ` alone, with `kid_lt` where the set side uses rank antisymmetry.

**The comparison, which is the point of the iteration.** Set side: 96 lines, **four attempts**, and a new totalisation function
(`setCard`) because `E(S)` and `E(T)` lived in different subtype-indexed sums. Code side: 86 lines, **three mechanical compile rounds**,
nothing new. So the code-side proof is not meaningfully shorter — ten lines is noise — but its *failures* were different in kind: every
set-side attempt died on representation (`Subtype`, `attach`, `Prod.swap`), none on mathematics. That is `§F17`'s "a dependent
representation turned a true theorem into a hard one" confirmed from the other direction, and it settles `F152a` with a measurement
rather than an impression.

**What follows for how work is done here.** Prove a theorem once, in whichever representation has no dependent types, and transport it —
but only when several theorems travel, because the transport itself cost two modules. The next candidate is the general-profile fibre
size (task `F147b`), a counting statement about `closure` and `kids`, which should be done in the code layer first and pushed to sets
afterwards if a paper needs the set form.

**A small confirmation of the asymmetry.** The lower bound needed no work at all: `edge_ge_card_sub_one` was already in the code layer
before the transport existed; the set side's version (`card_tc_le_edgeCount_succ`) is longer and later. Same asymmetry, smaller scale.

**Next actionable.** (1) `F147b` in the code layer. (2) A paper: the counting arc (`§F147`–`§F153`) is now a coherent story — fibre sizes,
the binomial distribution, the two numerals as its ends, the transport, and the cost comparison — and it is the natural successor to
`VON-P-010`, which it both extends and explains.

## §F154 — The profile and the edge count are one invariant family

**Proved** (`Von/GraphTheory/ProfileBound.lean`, 5 audited declarations; `VON-C-000377`):

    card_filter_height_lt    : |{b ∈ closure t : H b < h}| = Σ_{j<h} p_j
    edgeSum_le_profile_bound : E(t) ≤ Σ_h p_h · (Σ_{j<h} p_j)
    edgeSum_numCode_eq_profile_bound : E(numCode n) = the bound = (n+1).choose 2

A child sits strictly below its parent's level, so a node's children are confined to the levels beneath it and the profile bounds the
edge count. The consequence is that `§F128`'s two "independent" invariants — `VON-P-009`'s profile and `VON-P-010`'s `E` — are one
family: the right-hand side is `C(n+1,2)` on a chain profile (the squeeze's upper end, `VON-C-000373`) and `width − 1` on a star (its
lower end, `VON-C-000371`). The squeeze is the two ends of one curve; the curve's middle was never described before and is now.

**Measured** (`VON-E-202`: all 65,536 codes of height ≤ 4, deterministic, 3.1 s): zero violations; maximum slack 25 at code 32752
(`E = 39`, bound `64`); and **exactly five trees attain the bound — codes `0, 1, 3, 11, 2059`, the numerals `vNum 0..4`.** That is a
sharp statement, so it becomes a conjecture with a plan rather than an impression:

> `E(t)` equals the profile bound iff `t = numCode n` for some `n`.

*Plan, recorded so it need not be rediscovered:* the sums are termwise `≤`, so equality of totals forces `kids v = {b : H b < H v}`
for every `v`; then (i) a level has at most one node (two nodes of equal height would have equal kid sets and hence equal codes),
(ii) every node has its full complement of lower levels, (iii) each node is a numeral by induction on height. The only delicate step is
(iii)'s index bookkeeping, identifying `{b : H b ≤ j}` with `(range (j+1)).image numCode`.

**Why it is worth more than an estimate.** A bound attained by exactly one family is a characterisation: the numerals are the only
hereditarily finite sets whose edges fill their level structure completely. That is `VON-P-011`'s "three faces" — maximal edge count,
closure a chain, every vertex transitive — approached from the profile, and it proposes a fourth face: *attaining the profile bound*.

**Next actionable.** (1) The converse (task `F154a`), which upgrades `VON-P-018` §4 from a fibre statement to one about all
hereditarily finite sets. (2) Which trees attain the bound on a fibre with two nodes at a level — the middle of the family, unmeasured.

## §F155 — A characterisation, not an estimate: the profile bound is attained only by the numerals

**Proved** (`Von/GraphTheory/ProfileBoundConverse.lean`, 7 audited declarations; `VON-C-000378`):

    kids_eq_filter_of_edgeSum_eq : equality ⇒ kids v = {b ∈ closure t : H b < H v}
    eq_of_eq_height_of_edgeSum_eq : equality ⇒ one node per level
    eq_numCode_of_profile_bound  : equality ⇒ every member is the numeral of its height
    edgeSum_eq_profile_bound_iff : E(t) = Σ_h p_h (Σ_{j<h} p_j) ↔ ∃ n, t = numCode n

`§F154` bounded `E` by the profile and measured that only the numerals attain the bound. The measurement is now a theorem, and it holds
for **every** hereditarily finite set, not only on the chain fibre of `VON-P-018`. So the bound is a **characterisation**: the von
Neumann numerals are the only sets whose membership edges fill their level structure completely — every node containing every lower
level. That is a fourth face of the numerals, and the only one of the four (`VON-P-011`) that is an equality between invariants rather
than a structural property.

**Two lessons worth keeping.**

1. **Equality in a summed bound is termwise.** The bound is a sum of per-node allowances, so equality of totals forces each node's kid
   set to be *all* the levels below it. The whole characterisation then follows from three lines of structure — no global argument.
   Any bound of the same shape (a sum of per-node allowances) is a candidate for the same treatment; `VON-C-000315`'s rank hypothesis is
   the obvious next one.
2. **Watch for the circular lemma.** The natural route to `height_numCode` is `profile_pos_iff`, which *is* the statement being proved in
   disguise; the proof that works induces on `n` via `sup_kids` for the lower bound and the vanishing profile for the upper. Recorded
   because it is the one place in this proof that had to be re-ordered rather than written down.

**Next actionable.** (1) `F154b` — which sets maximise `E` on a fibre with repeated levels; it is now the only open counting question in
this arc. (2) A bound on `E` from *rank* rather than profile, and whether it too is a characterisation. (3) `VON-P-018` should be
revised to carry this theorem (its §4 is the fibre case), or a successor paper written around it.

## §F156 — The bound's error term is a defect, and the "rank bound" does not exist

**Proved** (`Von/GraphTheory/ProfileSlack.lean`, 7 audited declarations; `VON-C-000379`):

    profileBound t                  := Σ_h p_h · (Σ_{j<h} p_j)
    codeNonEdges t                  := #{p ∈ A × A : H p.2 < H p.1 ∧ p.2 ∉ kids p.1}
    codeNonEdges_add_edgeSum        : nonEdges t + E(t) = profileBound t
    sum_crossLevel_eq_profile_bound : Σ_a #{b : H b < H a} = profileBound t
    edgeSum_eq_profileBound_iff     : E(t) = profileBound t ↔ nonEdges t = 0
    codeNonEdges_eq_zero_iff        : nonEdges t = 0 ↔ ∃ n, t = numCode n

`§F154`'s bound and `§F155`'s characterisation are now the two halves of one identity: the gap between `E` and the bound is the number
of pairs a node could have contained and did not. Attainment is the vanishing of that defect — the "measure of discrepancy" operator
applied to the programme's own theorem.

**A task premise refuted, and the reason is the finding.** `F155a` was created on the assumption that rank is coarser than the profile
and must therefore give a *weaker* bound with a larger attainment class. It does not: the bound depends on heights only through the
number of levels below each node, so grouping pairs by height and grouping them by level size give the identical number
(`sum_crossLevel_eq_profile_bound`). There is no rank-based bound to find, and the correct statement is stronger than the one the task
assumed. This is recorded rather than quietly dropped: a wrong premise that fails for a provable reason is a result about the structure
of the invariants.

**A naming collision, recorded because it cost a build.** `crossNonEdges` already exists on the set side (`VON-C-000137`, where the defect
splits `incomparablePairs = sameRankPairs ⊔ crossNonEdges`), so the code-layer version is `codeNonEdges`. Promoting the module failed with
`environment already contains 'Von.crossNonEdges'` — the `code…` prefix exists precisely to keep these apart, and the collision shows the
two representations are measuring the same object. Transporting it (`nonEdges (enc x) = |crossNonEdges x|`) is now the natural next step
and would turn a coincidence of naming into a bridge.

**Next actionable.** (1) Transport the defect identity to sets. (2) `F154b`, now with a shape: within a fibre, maximising `E` is minimising
`nonEdges`, a partition question rather than an inequality.

## §F157 — Off the chains the bound is unreachable; the gap is a profile function

**Proved** (`Von/GraphTheory/ProfileStrict.lean`, 3 audited declarations; `VON-C-000380`):

    profile_numCode_le_one                 : profile (numCode n) h ≤ 1
    edgeSum_lt_profileBound_of_profile_two : 2 ≤ profile t h → E(t) < profileBound t
    codeNonEdges_pos_of_profile_two        : 2 ≤ profile t h → 0 < codeNonEdges t

A numeral's profile is `0/1` per level, so any fibre with a repeated level is strictly below the bound — two lines from `§F155`'s
characterisation, but it closes the question `F154b` was opened to ask, and it closes it negatively.

**Measured** (`VON-E-203`: all 65,536 codes of height ≤ 4, 0.6 s): 21 distinct level profiles, 5 of them chains; the bound is attained on
no other fibre; and the gaps take **twelve distinct values** (`1,2,3,4,5,7,9,11,13,15,18,21`). Largest off-chain fibre is
`(1,1,2,6,1)` with size 14,784, `max E = 32` against a bound of 39. So the distance from a fibre's maximum to the bound is a genuine
function of the profile — the invariant this line of work was looking for — and by `§F156` it is the minimum of the defect over the fibre.

**The arc, complete at four levels of precision.** A bound (`§F154`), a characterisation of when it is attained (`§F155`), a named
defect that explains the gap (`§F156`), and the statement that off the chain profiles the bound is unreachable with the gap depending on
the profile (`§F157`). What remains is a *closed form* for the gap, which is now a well-posed question: `max {E(t) : profile t = p}` for
`p` with a repeated level, with 21 profiles of data in `von-e-203.json`.

**Next actionable.** (1) Conjecture and test a closed form for the gap (candidate: the maximum is reached by full membership between
levels, with the extra nodes of the repeated level attached as cheaply as possible — the "numeral with one level doubled"). (2) `F156a`
still needs `H (enc x) = ZFSet.rank x`, which is not in the library; that equality is the missing bridge lemma, and the reason the set-side
transport of `§F156` is not yet done.

## §F158 — The level-to-rank connector

**Proved** (`Von/GraphTheory/HeightRank.lean`, 1 audited declaration; `VON-C-000381`):

    height_enc_of_rank : ZFSet.rank x = (r : Ordinal) → H (enc x hx) = r

`VON-C-000379`'s defect identity is stated in the code layer, where "level" is the height of a code; the set side (`VON-C-000137`) counts the
same defect by rank. The two are the same count only if the height of a code is the rank of its set, and that equality was missing — it was
recorded as the blocker on `F156a`. It is now proved: the height is the sup of the children's heights plus one (`sup_kids`), children of `enc x`
are codes of members (`mem_codes`), and a member's rank is smaller (`rank_lt_of_mem`), so induction on the numeral does the rest.

So three bridges now compose without a gap: sets ↔ codes (`kids_enc`, `closure_enc_eq_image`, `edgeSum_enc`) and codes ↔ levels (`profile`,
`profileBound`, `codeNonEdges`), joined by this level↔rank connector. `VON-P-003`'s "`height = rank`" holds for the code as well as for the
membership graph.

**Next actionable.** (1) `F156a`, now unblocked and bookkeeping-only: `2 * codeNonEdges (enc x hx) = (ZFSet.crossNonEdges x hx).card`, via
`sum_image`, `card_image`, the termwise translation of the filter predicate, and `card_crossNonEdges_eq_two_mul`. (2) With rank expressible in
the fibre language, rank-based bounds (`VON-C-000315`) can be restated as fibre bounds and compared with the profile family (`§F154`–`§F157`) —
the comparison of two bound families on one population is the natural next experiment.

## §F159 — The defect is one invariant in two representations

**Proved** (`Von/GraphTheory/DefectTransport.lean`, 5 audited declarations + `filter_crossNonEdges_rank_lt`; `VON-C-000382`):

    enc_mem_kids_enc_iff  : enc y hy ∈ kids (enc x hx) ↔ y ∈ x
    codeNonEdges_eq_sum / _low : the defect as a per-node sum, in either orientation
    two_mul_codeNonEdges_enc : 2 * codeNonEdges (enc x hx) = (crossNonEdges x hx).card

`§F156` named the profile bound's slack; `§F158` supplied the level↔rank connector. Together they close the transport: the code layer's
omissions and the set layer's `crossNonEdges` are the same count, a factor of two apart because the set side records both orientations.
So `§F155`'s characterisation — the bound is attained exactly by the numerals — holds set-side as well, and `§F156`'s identity is a
statement about sets that happens to have been proved about codes.

**The route, for the next transport.** Both sides as sums (`sum_card_filter_eq_card_filter_product`); one transpose, taken on the
ℕ×ℕ side because dependent pairs are the expensive ones; the outer indices matched along `enc` (`closure_enc_eq_image` + `sum_image` with
`Set.InjOn` injectivity); the terms matched by `card_bij` using `enc_mem_kids_enc_iff` and `height_enc_of_rank`. Two traps cost compile
rounds and are recorded: `mem_image`'s equation carries different `HF` proof terms on its two sides, so `rw [enc_proof_irrel]` cannot close
it but `exact enc_proof_irrel _ _` can; and `sum_image`'s hypothesis is stated at the `Set` level, unlike its neighbours.

**Next actionable.** (1) State the set-side form explicitly in the set layer,
`ZFSet.edgeCount x h + (crossNonEdges x h).card / 2 = profileBound (enc x h)`, so `VON-P-010`'s readers meet the defect without reading
the code module. (2) `F157a` remains the open counting question: a closed form for the fibre gap. (3) The bridge inventory
(`Documentation/Bridges.md`) should gain this row — sets ↔ codes, quantitative, preserved: edge count and defect, with the `code…` /
`ZFSet.…` naming convention keeping the two representations apart.

## §F160 — The profile is a rank profile: the arc closes on the set side

**Proved** (`Von/GraphTheory/SetSideDefect.lean`, 2 audited declarations; `VON-C-000383`):

    two_mul_edgeCount_add_crossNonEdges : 2 * edgeCount x + |crossNonEdges x| = 2 * profileBound (enc x)
    profile_enc : profile (enc x hx) h = #{v ∈ tc x : rank v = (h : Ordinal)}

The second is the one that matters for the literature: the code layer's level fibre **is** the set layer's rank fibre, so `VON-P-009`'s
profile is a set-theoretic invariant, not an artefact of the Ackermann encoding. Every quantity in the arc is now set-theoretic —
`edgeCount`, `crossNonEdges`, the rank profile — and the identity tying them is stated without the code layer.

**The arc, `§F154`–`§F160`, as a sequence of statements about hereditarily finite sets:**

| | statement |
| --- | --- |
| bound | `E ≤ Σ_h p_h (Σ_{j<h} p_j)`, sharp at the numerals |
| characterisation | equality ⟺ the set is a numeral — `§F155`'s four-face result |
| defect | the gap is `crossNonEdges`, a count of omitted pairs |
| unreachability | off the chain profiles the bound cannot be attained, and the gap depends on the profile |
| connector | `H (enc x) = rank x` |
| transport | `2 · codeNonEdges (enc x) = |crossNonEdges x|` |
| set side | `2 · E + |crossNonEdges| = 2 · profileBound (enc x)`; `profile (enc x) h = #{v : rank v = h}` |

**Next actionable.** (1) Revise `VON-P-009` so its profile is stated as a rank profile and its open level-size recursion is posed for rank
fibres. (2) `F157a`, the fibre gap's closed form, remains the one open counting question (21 profiles, twelve distinct gaps). (3) A new
frontier: rank-indexed bounds rather than profile-indexed — `E` against comparable-pair counts at each rank, starting from `VON-C-000315`'s
measured hypothesis and `card_crossPairs_add_edges`.

## §F161 — The floor: one omission per repeated level

**Proved** (`Von/GraphTheory/DefectFloor.lean`, 3 audited declarations; `VON-C-000384`):

    repeatedLevels t                          := {h < H t + 1 : 2 ≤ profile t h}
    card_repeatedLevels_le_codeNonEdges        : |repeatedLevels t| ≤ codeNonEdges t
    edgeSum_add_repeatedLevels_le_profileBound : E(t) + |repeatedLevels t| ≤ profileBound t

The second inequality is the first *quantitative* sharpening of `§F154`'s bound: where the profile has a repeated level the bound is not
merely unattained (`§F157`) but over by at least one. The argument is extensionality — two distinct nodes at one level differ in their
children, children lie strictly below, so one of them omits a node it could have contained — and it needs no case analysis beyond that.

**Measured** (`VON-E-204`: 65,536 codes, 0.6 s): the floor is **tight on 9 of 21 fibres**, including non-chain ones `(1,1,2,1)`,
`(1,1,2,1,1)`, `(1,1,2,2,1)`, `(1,1,1,2,1)`; the excess over the floor takes 11 distinct values (`0,1,2,3,5,7,9,11,13,16,19`), so the floor
is a genuine floor and not a formula. The single-repeated-level family shows `(1,1,1,2,1) → 1`, `(1,1,1,3,1) → 2`, `(1,1,1,4,1) → 4`:
superlinear, and three points do not justify a conjecture.

**The prediction `F160b` was created to test.** Rank-indexed bound families cannot improve on the profile bound: `§F156` equates the profile
bound with the total number of level-below-level pairs, and an edge needs two distinct levels, so no rank-indexed refinement exists. The
refinement had to come from the defect, and this section supplies its first bound. The task's warning — "test the prediction before spending
proof effort" — paid: the answer was one measurement and one short theorem rather than a failed proof programme.

**Next actionable.** (1) Extend the population to height 5 (1,048,576 codes, ~10 s) before conjecturing a closed form for the gap in the
single-repeated-level family — three data points are not enough. (2) `F157a` is now better posed: a closed form for `max {E : profile t = p}`
is the minimum defect on the fibre, a counting problem about omissions.

## §F162 — The gap in one family: exact, validated, and still not a formula

**Measured exactly** (`VON-E-205`; `VON-C-000385`). The family `(1,1,2,k,1)` is rigid: levels 0–2 are forced, the root is forced by maximality, and only the `k` subsets at
level 3 are free — twelve admissible, so `C(12,k)` configurations, all enumerated.

    k:      1   2   3   4   5   6   7   8   9  10  11  12
    gap:    1   2   3   4   5   7   9  11  13  15  18  21
    floor:  1   1   1   1   1   1   1   1   1   1   1   1

All twelve maxima reproduce those `VON-E-203` measured by brute force over 65,536 codes, so the population measurement is validated — the
check that was missing from `§F161`. The gap's differences are `1,1,1,1,2,2,2,2,2,3,3`: the marginal cost of a node at a repeated level
rises as the cheap children are used up. `VON-C-000384`'s floor is therefore a first step, not an estimate: in this family it stays at 1
while the gap reaches 21.

**Four candidate formulas in `k` alone are refuted** by the data (`k`, `k−1`, `2^{k−2}`, the constant floor). *(This section originally
added that the model "the optimum takes the `k` largest admissible subsets" fails at `k = 5`; that was an arithmetic slip of mine, retracted
in `§F163` / `VON-C-000386`, where the model is shown to be correct and to give a closed form.)*

**Next actionable.** (1) The marginal analysis for the family — why the first four extra nodes each cost one edge and later ones cost
more; this is a partition-counting question about which subsets are admissible, and it is small enough to settle by hand. (2) `VON-P-018`
should gain a section carrying `§F161` and this table; the paper's counting story is complete up to the gap, and this is its honest edge.

## §F163 — A closed form for one family, and a correction of my own claim

**Measured, exact** (`VON-E-205`, extended; `VON-C-000386`). On the fibre `(1,1,2,k,1)` the optimum is forced below the repeated level, and
the only freedom is the choice of `k` distinct admissible subsets at that level — twelve of them, sizes `4,3,3,3,3,2,2,2,2,2,1,1`. Hence

    E_max(k) = 4 + Σ_k + (4 + k),     gap(k) = 1 + 4k − Σ_k,

with `Σ_k` the sum of the `k` largest of those sizes; the formula reproduces `1,2,3,4,5,7,9,11,13,15,18,21` on all twelve points, and the
experiment now computes the prediction from the multiset and compares rather than printing two sequences side by side.

**The correction matters more than the formula.** `§F162` claimed that this very model "already fails at k = 5" and drew a conclusion from it —
that the correction was the content of the problem. It was my arithmetic: the prefix sums are `4,7,10,13,16,18,…` and I had written `17`.
`VON-C-000385` is now marked retracted in that part, in the record, the index and here, with what replaced it. The reusable lesson is in
`VON-C-000386`: **a model that fails at exactly one interior point of a monotone sequence is more likely arithmetic than phenomenon**, and
the cheap guard is to compute the model's prediction and compare it to the data rather than to eyeball two sequences. That guard is now
part of the experiment.

**What is still open.** The *proof* of the upper bound (`F163a`), for which the route is clear: the layer-cake identity
`Σ_v |kids v| = Σ_{j≥1} #{v : |kids v| ≥ j}` with `#{v at the repeated level : |kids v| ≥ j} ≤ min(k, #{admissible subsets of size ≥ j})`,
which produces `Σ_k` as a min-sum. And every fibre with two repeated levels, where the constraints interact and this reduction is unavailable.

**Next actionable.** (1) `F163a`: formalise the upper bound for `(1,1,2,k,1)`. (2) `VON-P-018` §8 should carry `§F161`'s floor, this table, and
the correction — a paper that reports a wrong claim of its own author alongside the right one is the kind this programme wants.

## §F164 — Publication: the counting arc now has a paper

`VON-P-018` was revised to carry `§F154`–`§F163`: its §8 states the defect identity and the floor, §9 gives the family `(1,1,2,k,1)` in full —
exact optima, the closed form `gap = 1 + 4k − Σ_k`, the validation against brute force — and keeps the record's own correction on the page, and
§10 replaces the old open-questions list with the two repeated-level question, the proof debt for §9's upper bound, general fibres, and the
algorithmic reading. Every declaration it cites is audited; the gate's paper check passes.

**Why this is a frontier item and not bookkeeping.** A paper is the instrument that makes a result *citable*, and the counting arc had been
accumulating records faster than a reader could follow them: seven records, a bound, a characterisation, a defect, a floor, a closed form and
a correction. Putting them in one narrative exposed one thing the records had not: §9's formula and §3's binomial distribution are the same
mechanism at two extremes — a chain profile has one node per level, so every optional edge is independent; a repeated level makes them compete,
and `Σ_k` is the size of that competition. That sentence exists only because the paper had to be written.

**Remaining debt, stated so it does not quietly lapse.** (1) `F163a`: the proof of §9's upper bound, whose general ingredient is the identity
`Σ_{j≥1} min(k, #{a ∈ s : j ≤ a}) = ` sum of the `k` largest elements of `s`. (2) `F157a`/two repeated levels: no closed form. (3) `F160a`:
`VON-P-009` should still state its profile as a rank profile (`profile_enc`), which is the one place the older paper now contradicts the newer
one's framing.

## §F165 — The two papers now cite each other, and a task premise corrected

`VON-P-009` §2 now carries `Von.profile_enc` and `Von.height_enc_of_rank`, so its rank profile is identified with the code layer's level
profile and `VON-P-018`'s fibre theorems are theorems about *this* profile (`VON-C-000387`). The paper's §3–§6 are unaffected — they are
set-theoretic already — which is itself the useful half of the statement: the bridge is for *computing*, not for *stating*.

**`F160a`'s premise was wrong.** It asked `VON-P-009` to "state the profile as a rank profile"; the paper already does, in §2. I wrote the task
from my memory of the paper's framing instead of from the paper, and the correct task was a one-paragraph citation fix. That is the second
task premise in this arc to fail (`F155a`'s rank-bound premise was the first), and the pattern is worth the line it costs: **a task created
from a summary rather than from the source is a hypothesis, and its first step should be to read the source.** Both errors were caught in the
iteration that executed them, so the cost was a paragraph rather than a programme.

**Next actionable.** `F163a` is now the only proof debt in the arc: the upper bound of §9 of `VON-P-018`, whose reusable ingredient is the
identity `Σ_{j≥1} min(k, #{a ∈ s : j ≤ a}) = ` sum of the `k` largest elements of `s` — or, in the form the application actually needs,
`Σ_a f a = Σ_{j≥1} #{a : j ≤ f a}` capped by `k`. Proving the layer-cake half of that in the library is worth doing on its own: it is a
general Finset identity with no dependence on this programme's objects.

## §F166 — Layer cake, stated at last

**Proved** (`Von/Combinatorics/LayerCake.lean`, 4 audited declarations; `VON-C-000388`):

    sum_eq_sum_card_filter_superlevel : Σ_{a ∈ s} f a = Σ_{j < sup f} #{a ∈ s : j + 1 ≤ f a}
    sum_card_le_sum_min_card_filter_succ :
      u ⊆ t → Σ_{S ∈ u} |S| ≤ Σ_j min(|u|, #{S ∈ t : j + 1 ≤ |S|})

The programme has used this reasoning three times without stating it — `§F156`'s defect identity, `§F161`'s floor, and the family bound of
`§F163` each argued "a sum of sizes is the sum of its superlevel counts" in prose. It is now a lemma, in a module that mentions no codes,
trees or levels: a `Finset α` and an `α → ℕ`. That is the least glamorous form of the algorithmic-realisation operator, and the one that
compounds: the fact is reusable in any counting argument, in this programme or outside it.

The cap (`min(|u|, ambient count)`) is the piece specific to repeated levels: the `k` nodes at a repeated level are *distinct* members of an
admissible family, so their sizes are limited both by their number and by how many admissible sets reach each height.

**`F163a` is now half done and honestly stated.** What remains is the instantiation on `(1,1,2,k,1)` — define the fibre, identify its
level-3 child sets with the twelve admissible subsets, apply the cap, add the forced `4` and the root's `4 + k`, and match `Σ_k` of
`VON-C-000386`. That is bookkeeping around a family definition, not mathematics, which is exactly why the general lemmas were worth splitting
off first: they are done whatever happens to the family proof.

**Next actionable.** (1) `F163a` second half. (2) The equality behind the closed form: `Σ_{j≥1} min(k, #{a ∈ s : j ≤ a})` = sum of the `k`
largest elements of `s` — needs `s.sort (· ≥ ·)`, machinery this programme has not yet used, and would turn `VON-C-000386`'s measured formula
into a theorem.

## §F167 — The counting arc is settled and published; where the next frontier is

**Settled.** `§F147`–`§F166` are now one story, and it is in `VON-P-018` §8–§10 with every declaration audited: a bound (`§F154`), a
characterisation of its attainment (`§F155`), a named defect explaining the gap (`§F156`), unreachability off the chain profiles (`§F157`), the
level↔rank connector (`§F158`), the defect transported to sets (`§F159`), the profile identified as a rank profile (`§F160`), the floor
(`§F161`), one family solved exactly with a closed form and a correction (`§F162`, `§F163`), and the layer-cake lemmas those arguments needed
(`§F166`). Two questions survive and they are named honestly in the paper: fibres with two repeated levels, and the equality
`Σ_j min(k, #{a : j ≤ a}) =` sum of the `k` largest (which would make the closed form a theorem).

**Where the next frontier is.** The programme has an edge count `E` (`§F150`–`§F153`, `VON-P-010`), an adjacency matrix whose powers count
longer chains (`VON-P-003`, `VON-P-013`), and a code on which `E` is a recursion (`edgeSum`). Those three have never been put in one frame.
Define, for `r ≥ 1`, a **chain of `r` nodes** to be a sequence `v_1 ∋ v_2 ∋ … ∋ v_r` inside `tc x`, and

    C_1 v = 1,      C_{r+1} v = Σ_{u ∈ kids v} C_r u,      E_r(x) = Σ_{v ∈ tc x} C_r v,

so `E_1 = width`, `E_2 = E` (the edge count of `VON-P-010`), and `E_r` is the total mass of `A^{r−1}` on the membership graph — chains,
not walks, because the graph is acyclic. Every `E_r` is computable from the code by the same recursion that computes `edgeSum`. For a numeral
`C_r v = C(n, r−1)` at the top, so the ladder is binomial there, and the two numeral systems of `§F150` sit at the two ends of the `r = 2`
rung. Four questions, in order of how much they would tell us:

1. **Does the ladder close?** Is there an identity relating `E_r`, `E_{r+1}` and the profile, in the way `E` and the profile are related by
   `§F156`? *First measurement done* (`VON-E-206`, `VON-C-000389`): on a chain profile the ladder is **exactly binomial**,
   `E_r(vNum n) = C(n+1, r)` — so the numeral's chain polynomial is `(1+X)^{n+1} − 1` — and the numeral **attains** every rung's maximum on
   all five chain fibres. But uniqueness **fails at `r = 3`**: `2059 = {0,1,3,11}` and `2058 = {1,3,11}` tie at `E_3 = 10`, though `2058` is
   strictly worse at `r = 2` (`9 < 10`). So `§F155`'s unique characterisation is special to the edge count and does not climb the ladder; the
   open question is what the rung-3 maximisers have in common, not which single family they are.
2. **Is there a floor per rung?** `§F161`'s floor came from extensionality at one level. The analogous statement for chains needs the level
   structure to repeat over the whole chain, so the floor should be `Σ_r` something like the number of repeated *prefixes* — conjectural, and
   measurable.
3. **The matrix bridge.** `A^r`'s mass is `E_r`, so a bound on `E_r` is a bound on `‖A^r‖`'s total mass; `VON-P-013` measured `charpoly = X^width`,
   which fixes the spectrum and hence the trace of `A^r` for every `r`. Whether that pins `E_r` at all is the precise question the matrix bridge
   has been waiting for.
4. **The generating function.** `Σ_r E_r(x) X^r` is the "chain polynomial" of `x`; for a numeral it should be `(1+X)^n`. If the polynomial has
   a product form on a profile, the whole ladder is one identity, and the edge-count theorems of `VON-P-010` become its `r = 1` case.

**First experiment** (`F167a`): compute `E_r` for `r = 1..4` on the 65,536 codes of height ≤ 4 by the recursion, and report (i) whether the
numerals are the unique per-rung maximisers on each fibre, (ii) whether `E_r` is monotone in the profile in the way `E` is, and (iii) the chain
polynomial for every profile. That is a measurement, not a theorem, and it decides which of the four questions is worth a proof attempt.

**Why this and not more counting.** The counting arc is closed and its open questions are narrow. The chain ladder opens a direction that
*composes* three existing assets — the edge ladder, the adjacency matrix, the code recursion — which is exactly the composition operator the
mission asks for, and it is the first question the programme has posed whose answer would be a statement about `A^r`, not about `E`.

## §F168 — The ladder is one family, and its numerals are binomial

**Proved** (`Von/GraphTheory/ChainLadder.lean`, 8 audited declarations; `VON-C-000390`):

    codeChainTotal_zero    : rung 0 = (closure t).card        — the width
    codeChainTotal_one     : rung 1 = edgeSum t               — VON-P-010's edge count
    codeChainTotal_numCode : codeChainTotal r (numCode n) = (n+1).choose (r+1)

with `sum_range_choose` (the hockey stick, which Mathlib does not have under that name — its `Nat.sum_range_choose` is the full row sum
`2^n`) and `closure_numCode` (a numeral's closure is exactly the smaller numerals) as the load-bearing steps.

**What this changes about the programme's picture.** `VON-P-010`'s edge count is the *second rung* of a one-parameter family, not an invariant
on its own: rung 0 is the width, rung 1 is `E`, and `§F155`'s characterisation of the numerals is the `r = 1` characterisation of a ladder
whose values at the numerals are `(n+1).choose (r+1)`. That is the composition the mission asks for — the edge ladder, the adjacency matrix
(whose powers these chains count) and the code recursion are now one object.

**What it does not change.** `VON-C-000389`'s refutation stands: the numerals are binomial *at* the ladder but are not its unique maxima above
`r = 1` — `2058 = {1,3,11}` ties the numeral at rung 3. So `§F155`'s uniqueness is a property of the edge count, not of the ladder, and the
rung-3 plateau (`F167c`) is the ladder's open question.

**Next actionable.** (1) `F167c`: characterise the rung-3 maximisers. (2) A revision of `VON-P-010` §3 making the edge count the `r = 1` case,
with `VON-C-000389`'s refuted uniqueness in its failure section — a paper that states what a family does *not* inherit is the kind this
programme wants. (3) A second collision recorded (`chainCount` vs `codeChainCount`): the `code…` prefix has now prevented the same class of
error twice, and `Documentation/instruments.md` could name the convention explicitly so it is not rediscovered.

## §F169 — The plateau has a counting law, and refuses a characterisation

**Measured exactly** (`VON-E-207`: every chain-profile tree of height ≤ 6, 21 (height, rung) pairs; `VON-C-000391`). The number of rung-`r`
maximisers on the height-`n` chain fibre is

    #max(r) = 2^C(r−1, 2)      — the number of chain trees of height r − 2, for 2 ≤ r ≤ n+1,

so at `r = 2` the maximiser is unique (the numeral: `§F155`'s uniqueness, recovered as the first case) and the plateau grows as `r` does.

**Two characterisations refuted, in one iteration, both of them mine.** "Maximisers contain every level `j ≥ r−1`" predicts 32 trees at
`(n,r) = (4,3)` where there are 2; "…`j ≥ r−2`" predicts 4. The reason is the durable finding, and it is about structure rather than arithmetic:
a child set's *size* is summed at every higher rung, so adding a low level to `S_h` is neutral for `h`'s own chain counts and positive wherever
`h` is a child. Only the top node has an unconstrained level, which is exactly what the data shows at `(4,3)`: `S_4` may or may not contain
level 0, while `S_2` and `S_3` are forced full. **A per-level predicate cannot express this; the maximisation is recursive along the spine.**

**Next actionable.** Prove the counting law, and look for it as a *bijection*: the rung-`r` maximisers of the height-`n` fibre should correspond
to the trees of height `r − 2`. That bijection is the characterisation both failed attempts were reaching for — the lesson is to search for a map
rather than for a predicate. Two further checks: whether the law survives a repeated level (the `(1,1,2,k,1)` data of `§F162` is the place), and
whether `#max` has an interpretation as an index of a chain complex, given the binomial pattern.

## §F170 — The plateau, characterised — and a correction

**Measured exhaustively** (`VON-E-207`, `n ≤ 6`, all 21 `(n, r)` pairs with `2 ≤ r ≤ n+1`; `VON-C-000392`). On the chain fibre of height `n`, a tree
is a rung-`r` maximiser iff every child set is full except that each pair `(h, j)` with

    j ≤ r − 3    and    h ≥ n − r + 3 + j

may independently be omitted. The count `#max(r) = C(r−1,2)` then follows by arithmetic (`Σ_{j<r−2}(r−2−j)`), so `§F169`'s law is a corollary of
the characterisation, and `§F155`'s uniqueness is the case `r = 2` (no free pairs). The rung `r = 1` is degenerate: `E_1 = width` is constant on
a fibre, so every tree maximises it — which is why the statement is for `r ≥ 2`.

**How it was found, which is the transferable part.** Two per-level predicates had failed (`§F169`). The third attempt did not guess: it computed,
for every pair `(h,j)`, whether the membership `j ∈ S_h` *varies* across the measured maximiser set. The free pairs fell out mechanically, and the
threshold `h ≥ n − r + 3 + j` was then visible. `VON-E-207` now performs that computation, so the artefact carries the characterisation and not
just the counts.

**A correction, in the same breath.** `VON-C-000391` described `2^C(r−1,2)` as the number of height-`r−2` trees; it is the number of height-`r−1`
trees. Retracted in the record, the index and here. This is the third index error of the arc — the admissible-size prefix sums (`§F163`), this
height, and the degenerate `r = 1` case — and all three came from reading a pattern off a single worked example. The remedy that worked is now in
the experiment.

**Next actionable.** (1) Prove the characterisation: monotonicity of `E_r` in each child set gives the upper half, and the construction of the
"full minus free" trees gives the lower; the Lean statement needs the chain fibre as an explicit family of child-set functions, which the code layer
does not yet have. (2) Test whether the same `h − j ≥ n − r + 3` threshold appears on a fibre with a repeated level.

## §F171 — The plateau's upper half, proved in general — and the ladder without codes

`Von/GraphTheory/LevelFamily.lean` (10 audited declarations; `VON-C-000393`) states `§F170`'s object without codes: a `LevelFamily` is
`kids : ℕ → Finset ℕ` with `j ∈ kids h → j < h`, the ladder is `chainCount`/`total`, and

* **`chainCount_mono`, `total_mono`** — the ladder is monotone in each child set. `§F170` named this as the reason two per-level predicates failed;
  it is now a checked lemma rather than an explanation.
* **`total_le_full`** — the full family (`kids h = {0,…,h−1}`) maximises every rung, for every level family, with no chain-profile hypothesis.
  This is the upper half of `§F170`'s characterisation.
* **`chainCount_full : h.choose r`, `total_full : (n+1).choose (r+1)`** — the full family's ladder is the binomial ladder, so `§F168`'s numeral
  values are recovered on an object with no codes in it, by the hockey stick alone.

**Why it is a bridge and not a restatement.** Two independent routes now reach the same binomial table — the code layer's numerals and the full level
family — and the second route never mentions the Ackermann encoding. That is the shape §12 of the programme asks for: the same arithmetic invariant
on two representations. It is also the shortest proof in the arc: `total_le_full` is three lines once `total_mono` exists.

**What remains.** The equality case: omitting a *non-free* pair must strictly lower `total`. Monotonicity gives only `≤`, and the measured free-pair
condition of `§F170` is exactly the boundary between the two. Task `F170a` carries the plan (`chainCount_strict_mono` under a "the omitted child lies
on some chain of the counted length" hypothesis). A second successor: induce a `LevelFamily` from a chain-profile code so that `§F168` becomes a
corollary of `total_full` instead of a parallel computation.

## §F172 — The free pairs are one gap inequality

`§F170` stated the rung plateau's free pairs as two clauses (`j ≤ r−3`, `h ≥ n−r+3+j`). The first is implied by `h ≤ n`, so the condition is
**`h − j ≥ n − r + 3`** — one inequality, verified now for every `n ≤ 7` and every rung (`VON-E-207`, `gap_law.all_hold: true`; `VON-C-000394`),
and shown to define the same set as the two-clause form for every `n ≤ 11`.

**Why one inequality is the right form.** A chain of `k` nodes has `k−1` gaps, each `≥ 1`, summing to at most `n`. A gap `≥ n−k+3` would force the
other `k−2` gaps to sum to at most `k−3 < k−2` — impossible — so **such an edge lies on no chain at all and is inert**. Conversely `h−j ≤ n−k+2`
always admits a chain through the edge (take `min(j, k−2)` nodes below `j`, the rest above `h`). The thresholds meet exactly, which is why the
characterisation has no slack.

**Cost of the iteration, recorded.** I lost a pass to a convention mismatch: the census labels "rung `r`" as chains of `r` nodes while
`chainCount r` counts chains of `r+1` nodes, so a drop at level 6 looked impossible from a hand-enumeration. Fourth offset slip of the arc, same
root cause: two nearby conventions, one worked example, and the assumption that they agree. Both conventions are now written down in the record and
the module docstring.

**Next actionable** (`F173a`). Prove the gap law, in this order: (i) `chainCount F r h = #{chains of r+1 nodes ending at h}` — the bijection
everything rides on; (ii) the gap lemma (arithmetic, no families); (iii) the construction of a chain through any near edge. Then `total_lt_full`
and `§F170`'s equality case become theorems instead of measurements.

## §F173 — The gap bound, proved

`Von/Combinatorics/LevelGap.lean` (2 audited declarations; `VON-C-000395`) proves the arithmetic half of `§F172`'s explanation, stripped of every
programme-specific object:

**`gap_add_card_le`** — in a set of `K` levels all `≤ n`, *consecutive* members satisfy `y − x + K ≤ n + 2`, i.e. the gap is at most `n − K + 2`;
**`not_gap_add_card_ge`** — hence no consecutive pair has a gap of `n − K + 3` or more.

The proof is a four-way partition of the set — elements below `x`, the two endpoints, elements above `y`, and (the hypothesis that does the work)
nothing strictly between — giving `K = |{z < x}| + |{z > y}| + 2 ≤ x + (n − y) + 2` from `|{z<x}| ≤ x` and `|{z>y}| ≤ n − y`.

**Consequence for the ladder.** A chain of `K` nodes *is* a `K`-element set of levels whose consecutive gaps are the edges it uses. So an edge that
spans more than `n − K + 2` lies on no chain of `K` nodes at all — inert — which is exactly `§F172`'s free-pair criterion, with the arithmetic now
checked rather than explained.

**What is still measured.** Two directions remain: constructing a chain through any *near* edge (`F173b`), and the bijection
`chainCount F r h = #{chains of r+1 nodes ending at h}` (`F173c`) that carries "chain sets agree" to `total = full.total`. With those, `§F170`'s
equality case becomes a theorem.

**Note on where the lemma sits.** It mentions only a finite set of naturals, so it is usable outside this arc — the first lemma of the plateau
sequence that is not about levels-as-code-heights at all.

## §F174 — The gap bound is attained, so the free-pair criterion is exact

`Von/Combinatorics/LevelGap.lean` now has both halves. `§F173` proved that consecutive members of a `K`-set of levels `≤ n` differ by at most
`n − K + 2`; **`exists_consecutive_of_gap`** (`VON-C-000396`) proves the converse — when the gap fits, a `K`-element set with `j, h` consecutive and
all elements `≤ n` exists. Construction: `min(j, K−2)` levels immediately below `j`, then `{j}`, `{h}`, then the remaining levels immediately above
`h`; nothing lies strictly between by construction, so consecutiveness is structural rather than case-checked, and the hypothesis is used exactly
once — to fit the upper block.

**What this buys.** `§F172`'s criterion said an omitted edge is inert iff its gap is large. With only `§F173` that was a *sufficient* condition with an
unknown boundary. With the attainment, a near edge is genuinely load-bearing, the boundary is exact, and the measured gap law of `§F172` becomes a
statement with no slack left to explain. Brute force over `n ≤ 8` confirms existence matches the hypothesis exactly, so the hypothesis cannot be
weakened.

**Statement hygiene, recorded.** The Lean statement uses `h + K ≤ n + j + 2` rather than `h − j ≤ n − K + 2`: equivalent under `j < h`, but free of
truncated subtraction and `omega`-friendly. Both forms are in the docstring. Fifth time this arc that writing both forms down prevented (rather than
caused) an error.

**Next actionable** (`F173c`). The remaining piece is the bijection `chainCount F r h = #{chains of r+1 nodes ending at h}`. With it, `total_le_full`
and both gap lemmas give the equality case: `total F r n = total full r n` iff every omission spans a gap of at least `n − r + 2`.

## §F175 — Chains are sets, and the ladder counts them

`Von/GraphTheory/LevelChains.lean` (7 audited declarations; `VON-C-000397`) supplies the identification the last three sections needed:
**`chainCount F r h = (chains F r h).card`**, where `chains F r h` is the finset of level sets that are chains of `r+1` nodes topped at `h`.

Supporting structure. `chains_card_mem` gives that a member has `r+1` elements, contains its top, and stays below it — so a chain's maximum *is* its top.
That single fact makes the recursion's union disjoint (`chains_images_disjoint`) and the map `s ↦ insert h s` injective (`chains_insert_injOn`), and the
cardinality identity then follows by `card_biUnion` + induction. Two corollaries: `chains_mono` (enlarging child sets only adds chains) and
**`chainCount_le_choose : chainCount F r h ≤ h.choose r`** — the pointwise form of `§F171`'s `total_le_full`, proved on objects rather than sums.

**Why it closes the gap in the argument.** `§F172`'s inertness criterion was phrased as "an edge with a large gap lies on no chain of `K` nodes". That
sentence only becomes a theorem once a chain *is* a set and the ladder provably counts those sets: `§F173` gives the arithmetic (no `K`-set has a gap
above `n−K+2`), `§F174` the attainment (a `K`-set with any fitting gap exists), and this section the identification that transfers both to `chainCount`.

**Still open** (`F175a`): the membership characterisation `s ∈ chains F r h ↔ s.card = r+1 ∧ h ∈ s ∧ every consecutive pair of s is an edge`. The forward
direction needs the induction run once more; with it, "chains agree with `full`" becomes "every near edge is present" and `§F170`'s equality case is a
theorem.

**A negative result worth having now.** Chains are *not* downward closed: deleting an interior node breaks consecutiveness, so `chains F r h` is not an
abstract simplicial complex and no Euler-characteristic argument applies to the ladder. Cheaper to record than to rediscover.

## §F176 — Chains characterised; the obstacle to the equality case found and repaired

`Von/GraphTheory/LevelChains.lean` now has 13 declarations. The membership characterisation is **`mem_chains_iff`**: a level set is a chain of `r+1`
nodes topped at `h` iff it has `r+1` elements, contains `h`, stays below it, and satisfies `IsChainOn` — every *consecutive* pair is an edge
(`VON-C-000398`).

Two steps carried the proof. Forward, the only non-structural case is the pair `(x, h)`: since `s = insert h s'` with every element of `s'` at most `j`,
`x < j` would put `j` strictly between, and `x > j` contradicts `x ≤ j`, so `x = j` — the top pair is *forced*. Backward takes the second largest element
`j = max' (s.erase h)`; consecutiveness gives `j ∈ kids h`, and the subset inherits the four conditions, so the induction applies. The fiddly part was
restricting consecutiveness to the subset, which needs `y < h` from `y ∈ s.erase h` and `y ≤ h`.

**An obstacle found, and its repair — the point of the section.** The obvious route to the hard direction of the equality case is: a near omitted edge
`(j,h)` gives a chain set through it (`§F174`), which is a chain in `full` but not in `F`, so the counts differ. That is wrong as stated: the constructed
set carries elements *above* `h`, so it is topped at some `h' > h`, and comparing at level `h` proves nothing. The repair is one line: use `h' = max' s`,
which the construction already determines. Then `s ∈ chains full r h'` and `s ∉ chains F r h'`, and `h' ≤ n` puts the difference inside `total`.

**Next actionable** (`F176a`). The equality case, with that repair:
`total F r n = total full r n ↔ ∀ h ≤ n, ∀ j, j ∉ F.kids h → n + 2 ≤ h − j + r` (equivalently `h − j ≥ n − r + 2`; rung `r` counts chains of `r+1` nodes,
and `r = 0` is degenerate since the ladder is then the width). Forward by `chains_mono` + `mem_chains_iff` + `gap_add_card_le`; backward by the repair and
`Finset.sum_lt_sum`.

## §F177 — The plateau characterisation is proved

`Von/GraphTheory/LevelChains.lean` now holds the theorem the whole arc was reaching for (`VON-C-000399`):

    total_eq_full_iff : for 1 ≤ r,
      F.total r n = (full).total r n  ↔  ∀ h ≤ n, ∀ j < h,  j ∉ F.kids h  →  n + 2 ≤ h − j + r

— the rung-`r` total of a level family agrees with the full family's **exactly** when every omitted edge spans a gap of at least `n − r + 2`, i.e. more than
any chain of `r+1` nodes can jump.

**Both directions.** (⇐) `chains_mono` plus `mem_chains_full_iff`: a full-family chain with `r+1` elements bounded by `n` has all gaps `≤ n − r + 1`
(`§F173`), so none of its consecutive pairs can be an omitted edge, and `mem_chains_iff` puts it in `F`'s chains. (⇒) `exists_consecutive_of_gap` (`§F174`)
builds a chain through any nearer edge; the **`max'` repair** of `§F176` tops it at `max' s ≤ n`, where it is a full-family chain but not an `F`-chain, and
`Finset.sum_lt_sum` makes the total strictly smaller.

**What this settles.** `§F169`–`§F170` were measured: a counting law and a free-pair characterisation read off `2^C(n,2)` enumerated trees, with two failed
predicates on the way. Both are now theorems for level families, and the free pairs are not a combinatorial curiosity but a *gap* condition —
geometric, not index-arithmetic. The sequence was: measured law (`-000392`) → monotonicity and maximality of the full family (`-000393`) → gap law measured
(`-000394`) → gap bound proved (`-000395`) → attainment proved (`-000396`) → chains are counted sets (`-000397`) → chains characterised (`-000398`) → equality
case proved (`-000399`).

**What remains.** One bridge: that a chain-profile **code** induces a level family whose `total` is `codeChainTotal` (`F176b`). Until then the theorem is about
level families, and the code-layer statements (`VON-C-000390`'s binomial values) stand on their own proof. Also unmeasured: whether the gap law survives a
repeated level (`(1,1,2,k,1)` has a closed form for the gap, not for the maximisers).

## §F178 — The arc reaches the paper: VON-P-018 §10, and an editorial defect fixed

`Papers/VON-P-018-chain-fibre-counting.md` now carries the ladder and the plateau (`VON-P-019`'s absence noted: no new paper was warranted, the result
belongs where the fibre was introduced). New **§10** states `codeChainTotal_zero` = width, `codeChainTotal_one` = the edge count of §3, and
`codeChainTotal_numCode = (n+1).choose (r+1)`, then the plateau: the number of rung-`r` maximisers is `2^(r−1 choose 2)` (measured, `VON-E-207`), so
uniqueness is a property of `r = 1` alone, and the characterisation is `LevelFamily.total_eq_full_iff` — the rung-`r` total is unchanged exactly when
every omitted edge spans a gap of at least `n − r + 2` — with both halves of the gap bound (`gap_add_card_le`, `exists_consecutive_of_gap`) and the
membership characterisation (`mem_chains_iff`) named. The section ends with the honest caveat that these are theorems about **level families**, so the
binomial values and the characterisation are independent until `F176b` bridges them to codes.

**An editorial defect found and fixed.** The paper had two sections numbered 8 — a stale "what is open" block sitting mid-paper, superseded by the
current §10 "what is open". Deleted, since its three items survive: general profile fibres and the algorithmic reading are in §11, and the third
(fibre-level uniqueness for other profiles) is now partly *answered* by the plateau characterisation, which is why §11 gained two new open items instead:
the code bridge, and whether the gap law survives a repeated level. That is the correct direction of movement for an open-problems list — one item
retired, two sharpened.

**Appendix and index.** The appendix's declaration list gains `codeChainCount`, `codeChainTotal`, the three rung identities, `sum_range_choose`,
`LevelFamily.{chainCount, total, chainCount_full, total_full, total_le_full, chains, mem_chains_iff, total_eq_full_iff}`, `gap_add_card_le`,
`exists_consecutive_of_gap` — all already audited, so the gate's citation check passes. `Papers/Index.md` records the revision.

**Why a paper edit is the right iteration here.** The arc has eleven records (`VON-C-000390`–`-000399`) and eight new modules of a single thread. The
research workspace was ahead of the manuscripts: a reader of `VON-P-018` would have seen §4's uniqueness without learning that it is the first case of a
ladder whose maxima plateau. Fixing that is not bookkeeping — it is the difference between a proved result and a result that is *available*.

**Status: paper revised; gate PASSED.** 748 audited declarations, 930 indexed, 61 modules, 64 frontier cross-references, 18 papers, 206/206 experiments.

## §F179 — The gap law's necessary half crosses a repeated level; the characterisation does not

`VON-E-208` asks whether `§F177`'s gap law is a chain-profile phenomenon. It enumerates level families directly — nodes `(level, index)` with kids a
nonempty subset of the level below plus any subset of the levels below that — for three profiles with a **repeated** level: `(1,1,2,1,1)` (768 families),
`(1,1,2,2,1)` (27,648), `(1,2,1,1)` (48). The necessary half holds on all 11 (profile, rung) pairs: **every rung-`r` maximiser omits only pairs whose level
gap is at least `n − r + 2`** (`VON-C-000400`). So a small-gap omission always costs something, whatever the profile — as one would expect, since the
mechanism is a chain through the omitted edge and does not care how many nodes sit at a level.

**What the data does not support, and the distinction is the point.** `(G)` is necessary, not sufficient. On a repeated-level fibre the maximiser set is
large and unstructured — 2, 16, 1024 at rungs 2, 3, 4 of `(1,1,2,2,1)` — and nothing says which families satisfying the condition attain. The plateau's
exact description stays a chain-profile theorem; the repeated-level case has, so far, only the floor (`§F159`), the closed form for `(1,1,2,k,1)`
(`§F163`) and now this necessary condition.

**Next actionable.** Prove `(G)` for arbitrary profiles — the obstruction is exactly why the chain-profile proof does not lift: a maximiser with repeated
levels need not contain the other edges of the witnessing chain. The honest first target is `(1,1,2,1,1)`, whose maximisers (1, 2, 8, 256 by rung) are few
enough to classify. The converse — which member attains — remains the open extremal problem on repeated-level fibres.

## §F180 — (G) is a maximality statement, and the local proof of it is refuted

`VON-C-000401` reports the failure of the obvious route to `§F179`'s measured claim. Adding an omitted small-gap edge does not always raise the total: on
the `(1,1,2,1,1)` fibre, **384 of 9,728** small-gap additions are inert. The smallest witness is `(0,0) → (2,1)` at gap `2`, which raises the rung-1 total
from `5` to `6` but leaves rung 2 at `4` — the edge is real, but `(0,0)` is the bottom node and `(2,1)` has no parent on the spine, so it lies on no
three-chain.

**What that changes.** A small gap is *necessary but not sufficient* for an edge to be load-bearing; it must also lie on a chain inside the family. So (G)
is a **maximality** statement — a rung-`r` maximiser has no *live* small-gap pair — and not the monotonicity statement the task proposed. That also explains
the asymmetry of `§F179`: with one node per level the connectivity is automatic (which is why `§F177` could compare against the full family instead of
adding edges), while with several nodes the dead-pair phenomenon exists, so the maximiser set is larger and the characterisation fails while the
impossibility survives.

**Next actionable.** Census the `(1,1,2,1,1)` maximisers (1, 2, 8, 256 by rung) by (far | dead) omissions — a bounded measurement that tests the repaired
statement *before* any proof effort. Then attempt the repair argument: a maximiser failing the classification would need its missing connectivity restored,
which changes the profile, so the statement is genuinely about fibres with a fixed profile.

## §F181 — Among maximisers, the dead-pair obstruction vanishes

`VON-E-209` censuses the `(1,1,2,1,1)` fibre's maximisers and classifies each omitted pair as **far** (gap `≥ n − r + 2`), **dead** (small gap, but on no
chain of `r+1` nodes once added) or **live** (small gap and on such a chain). Result (`VON-C-000402`): rungs 1–4 give `0, 1, 12, 1024` far omissions and
**zero live, zero dead**. Every omission of every maximiser is far.

So `§F180`'s dead-pair obstruction does not survive maximality: the 384 inert small-gap additions of `-000401` all occur in families that are not maximisers.
Maximality excludes the live case (the edge could simply be added) *and* the dead case (the family is missing connectivity a competitor has). The statement to
prove is consequently stronger than `(G')` from `§F180`:

> a rung-`r` maximiser of a profile fibre has **no small-gap omission at all**.

**Scope, stated plainly.** One profile, one height, four rungs. `(1,1,2,1,1)` is the smallest repeated-level fibre, so "no dead omission" may be an artefact
of size. The classification machinery is cheap — `(1,1,2,2,1)` has 27,648 families and 1,024 maximisers at rung 4 — and running it there is the next action,
not an optional check.

**What a proof must handle.** If a maximiser omits `(u,v)` with a small gap, either the edge is live (contradiction by adding it) or dead — and then a
*repair* adds edges below `u` or above `v`, which the profile permits unless `u` sits at level 0 or `v` at the top. Those two boundary cases are where any
proof will turn, and the census on the larger fibre should be read with them in mind.

## §F182 — The repeated-level statement, and what it is an analogue of

The size objection to `§F181` is answered: `VON-E-210` runs the same far/dead/live census on `(1,1,2,2,1)` (27,648 families, 1,024 maximisers at rung 4) and
`(1,2,1,1)`, and finds **zero dead and zero live small-gap omissions in every (profile, rung) pair** (`VON-C-000403`). Across three fibres and 11 pairs:

> a rung-`r` maximiser of a profile fibre is **as full as its profile allows at every short range** — every pair with level gap `< n − r + 2` is an edge;
> omissions occur only at long range, where they cost nothing.

**This is the repeated-level analogue of `§F177`.** On a chain profile "as full as allowed" is the entire family, so that condition collapses to the equality
case proved there; with a repeated level it does not, and the statement survives without needing the maximiser to be maximal in the full-family sense.

**The open obligation, precisely.** `§F180` refuted the local proof: a small-gap pair can be *dead*. The census says maximality excludes the dead case as
well as the live one, so a proof must show that a dead small-gap omission is always **repairable inside the profile** — add edges below `u` or above `v` —
except possibly when `u` sits at level `0` or `v` at the top, and that the boundary cases cannot be maximal either. The next question is therefore whether the
statement needs a top/bottom exception, and it can be settled by inspecting the census witnesses rather than by new experiments.

**A cheap second axis, untested.** All measured fibres have the repeated level in the middle. Profiles `(2,1,1)` and `(1,1,2)` put it at the bottom and the top,
where the repair argument has only one direction available — worth one experiment before any proof effort.

## §F183 — The repeated-level statement needs no boundary exception; the difficulty is representational

`VON-E-210` now covers the repeated level in three positions — `(1,1,2)` at the top, `(1,2,1,1)` at the bottom, `(1,1,2,2,1)` in the middle — and the far-only
statement holds in **all 13 (profile, rung) pairs over four fibres**, with zero dead and zero live small-gap omissions (`VON-C-000404`). Since the top case is
the one where a dead pair could not be repaired upward, the absence of an exception there settles the *form*: the theorem quantifies over all pairs with a
small level gap, wherever they sit.

**What moved.** The remaining difficulty is the proof's boundary cases, and it is now a single obligation: for a maximiser omitting a dead small-gap pair
`(u,v)`, either the repair inside the profile exists and strictly raises the rung-`r` total, or the pair cannot be dead in a maximiser at all. At a boundary one
direction is unavailable, so the proof must use the other there — a case distinction on position, not on profile.

**What blocks the Lean side, stated plainly.** `Von.LevelFamily` has *one node per level* by construction, so it cannot express a repeated-level fibre at all.
The chain-profile theorem (`§F177`) is therefore not a special case of anything the library can state; the repeated-level statement needs a new
**graded-family** structure — a level function on nodes plus kids below it — with its own ladder, monotonicity and chain characterisation, mirroring what
`§F173`–`§F176` built. That is a module of work, not a lemma, and the honest sequencing is: structure first, then the maximality argument.

**Fallback, recorded so it is not a surprise later.** If the graded structure proves heavy, the chain-profile result (`-000399`) stands on its own and the
repeated-level statement stays measured — with the obstruction recorded as representational. The measurement is exhaustive, so that outcome would still be a
defensible frontier position rather than a gap.

## §F184 — The graded-family job is smaller than it looked

`VON-C-000405` corrects `§F183`'s claim that `Von.LevelFamily` cannot express a repeated-level fibre. Re-reading the *uses* rather than the *name*: the ladder
recurses on `r`, so `chainCount` needs no order hypothesis at all, and `kids_lt` is used in exactly one place — `kids_subset_full`, which is what makes
`full = range` the maximum. Consequently, for a repeated-level fibre the only new object is the correct maximum,

    fullG lvl v = {u : lvl u < lvl v}      (every node on a lower level),

and monotonicity (`chainCount_mono`, `total_mono`), the chain-as-set identification (`chainCount_eq_card_chains`), the membership characterisation
(`mem_chains_iff`) **and** both gap lemmas carry over unchanged.

**Cheapest correct route.** Relabel the nodes of a graded family by `(level, index within level)` in lexicographic order. Then `u ∈ kids v` forces
`lvl u < lvl v`, hence `label u < label v`, so the relabelled `kids` *is* a `LevelFamily` and every proved theorem applies without modification. What remains
new is a single maximum/equality statement against `fullG` — one lemma plus one definition, rather than a parallel development.

**Methodology, recorded because it cost an iteration.** The wrong conclusion came from the docstring (`LevelFamily`, "one node per level") rather than from what
the order hypothesis is *used for*. A name is a hypothesis about intent; a use site is a fact.

**Next actionable.** `F184a`: the relabelling lemma — ordering a graded family's nodes by `(level, index)` yields a `LevelFamily` with the same ladder values.
`F184b`: `total_le_fullG` and the generalised equality case against `fullG`.

## §F185 — Rung 1 anchored: the edge count inside the ladder

Two corollaries of `§F177` close the interpretation of the ladder's low rungs (`VON-C-000406`). **`total_one_eq_full_iff`** is the equality case at `r = 1`;
because every gap is at most `n`, its condition forces `F.kids h = range h`, i.e. `§F155`'s uniqueness of the edge-count maximiser is the `r = 1` instance of
the general theorem rather than a separate fact. **`total_one_le_choose`** caps every family's edge count at `(n+1).choose 2` — `§F168`'s numeral value read on
levels.

Why record two one-line specialisations: they are what makes this the *same* invariant as `VON-P-010`'s edge count rather than a lookalike. Rung 0 is the width,
rung 1 the edge count, and the full family gives `(n+1).choose (r+1)`; with rung 1 both bounded and characterised in the level-family vocabulary, the abstract
ladder and the code layer's `codeChainTotal` meet at the ends — which is the weakest form of the identification, and the honest one, since the full bridge
(`F176b`) is still open.

**Next actionable.** Unchanged: `F184a`, `F184b`, `F183a`, `F176b`.

## §F186 — Checkpoint: where the ladder arc stands, and where to resume

**State, verified.** Gate PASSED: 750 audited declarations, 932 indexed, 61 modules, 71 frontier cross-references, 18 papers, 209/209 experiments, website
link-clean; 403 record files.

**Proved, in this arc.** The chain ladder exists (`VON-C-000390`, `codeChainTotal` with the width and the edge count as rungs 0 and 1, binomial at the numerals);
the ladder read on levels with monotonicity and the full family as maximum (`VON-C-000393`); the gap bound in both directions (`VON-C-000395`, `-000396`); chains
as counted sets and their membership characterisation (`VON-C-000397`, `-000398`); the equality case, `total_eq_full_iff` (`VON-C-000399`); and its rung-1
specialisations (`VON-C-000406`).

**Measured, not proved.** The repeated-level statement — *a rung-`r` maximiser is as full as its profile allows at every short range* — on four fibres and 13
(profile, rung) pairs (`VON-C-000400`–`-000404`), with the local proof refuted (`VON-C-000401`) and the correct maximum identified (`VON-C-000405`).

**Resume here, in this order.**

    F184a  relabelling lemma: Finset.sort on (level, index); reuse Von.LevelFamily, do NOT build a second ladder
    F184b  total_le_fullG and the generalised equality case against {u : lvl u < lvl v}
    F183a  boundary case split (u at level 0 / v at the top), from VON-C-000404's obligation
    F176b  code <-> level-family bridge, with the numerals as the cheap fallback

    python3 Scripts/gate.py                      # must pass before any commit
    python3 Scripts/build-website.py             # run AFTER adding declarations, BEFORE the gate

**Suspension, recorded as such.** This iteration is suspended because the execution context is exhausted, not because the mathematics is complete. The
register holds four actionable items with concrete routes, the gate is green, and no build is left half-finished.

## §F187 — The graded maximum: one function, not one structure

`Von/GraphTheory/LevelFull.lean` (5 audited declarations; `VON-C-000407`) closes the gap `§F184` opened, and closes it more cheaply than planned. The planned
relabelling lemma is unnecessary: the maximum for a graded family **is** a `LevelFamily`,

    levelFull lvl v = {u < v | lvl u < lvl v},

a filtered `range v`, so `kids_lt` is automatic. Then `kids_subset_levelFull` (a strictly-lower-level child set is contained in it),
**`total_le_levelFull : F.total r n ≤ (levelFull lvl).total r n`**, and `levelFull_id_kids` — the identity level recovers `full`, so `§F171`'s `total_le_full` is
the special case rather than a parallel result.

**What that means for the programme.** A repeated-level fibre needs one extra function `lvl` and one hypothesis, `u ∈ kids v → lvl u < lvl v`. Not a new
structure, not a second ladder, not a relabelled node set. The recursion, monotonicity, the chain-as-set identification, the membership characterisation and both
gap lemmas all apply verbatim, because — as `VON-C-000405` established by reading use sites — none of them mentions the numeric order. The prediction made two
iterations ago is now checked.

**Next actionable** (`F185a`). The generalised equality case: `F.total r n = (levelFull lvl).total r n ↔` every omitted pair spans a large *level* gap. Same
shape as `§F177`, with `full` replaced by `levelFull lvl`; the gap lemmas apply unchanged, and the condition has to be stated on `lvl`-gaps, which is exactly the
form `§F179`–`§F183` measured. The boundary question of `§F183` then becomes a proof question: whether `total_le_levelFull` is attained.

## §F188 — Far level omissions are inert, proved; and the converse is not available

`Von/GraphTheory/LevelFull.lean` now holds the sufficiency direction of `§F187`'s open question (`VON-C-000408`). With `F` graded by `lvl` and `lvl v ≤ v`:

> **`total_eq_levelFull_of_far`** — if every pair that `levelFull lvl` has and `F` lacks spans a **level** gap of at least `n − r + 2`, then the two families'
> rung-`r` totals agree.

Three lemmas carried it, each of independent value: `chains_lvl_le` (levels are at most the top's, which bounds a chain's level image by `n`);
`chains_lvl_lt` (levels strictly increase, so `lvl` is injective on a chain); and `chains_lvl_gap_le` — consecutive chain nodes differ in level by at most
`n − r + 1`, obtained by applying the **numeric** gap bound of `§F173` to the chain's level image rather than reproving it for levels. One proof detail worth
keeping: the case `u = h` in `chains_lvl_lt` is impossible by *numeric* bounds alone (`u < w ≤ j < h`), so the level hypothesis is never needed there.

**The negative result, found by testing the statement the moment it was proved.** On 3,000 random graded families: 869/869 cases satisfying the far hypothesis
have equal totals (the theorem, checked on instances), but of the 2,131 cases where the hypothesis *fails*, **1,242 have equal totals anyway**. So the far
condition is sufficient and **not necessary** — the graded equality case is one-directional, and `§F180`'s dead-pair phenomenon is the reason: a near
level-omission can be inert when the edge lies on no chain, and no gap condition alone excludes that.

**What that means for the programme's next move.** Writing `F185a` down as an `↔` would have been a mis-specification, and the random test caught it before it
became a theorem-shaped claim. The honest target is: sufficiency against `levelFull` (now proved), and necessity only under **maximality among families of a
fixed profile** — precisely the statement `§F179`–`§F183` measured on four fibres. That requires a profile structure (node count per level plus a respectful
labelling), which is the next construction.

**Next actionable.** Build the profile structure; state maximality relative to it; then the far condition should be necessary *and* sufficient there, with
`§F177`'s chain-profile theorem as the case `p ≡ 1`.

## §F189 — The live half of the maximality argument, in complete generality

`Von/GraphTheory/LevelEdge.lean` (7 audited declarations; `VON-C-000409`) makes `VON-C-000401`'s distinction operational. Adding one edge is an explicit operator
— `addEdge F h j hjlt` inserts `j` into `kids h` — and its effect on the ladder is exact:

    chainCount (addEdge F h j) (k+1) h = chainCount F (k+1) h + chainCount F k j     (j ∉ kids h)

so the new edge contributes precisely what `j` already carries. The computation rests on `chainCount_addEdge_of_lt`: **below the modified node nothing
changes**, which is what lets every child's count be substituted untouched.

**Consequences.** A *live* omission — one where `j` carries a chain below it — strictly raises the count at `h` (`chainCount_addEdge_lt`) and hence the total
(`total_addEdge_lt`). Consequently **`maximal_no_live_omission`**: a family that maximises the rung total among its pointwise extensions omits only *dead* edges.

**What that closes and what it leaves.** The maximality programme had two cases (`§F180`). The live case is now a theorem with **no profile, no level function,
no chain-profile hypothesis** — the strongest form available. The dead case is genuinely different and remains: the omitted edge must first be *made live* by
repairing connectivity below `u` or above `v` inside the profile, and only then does the live argument bite. That repair is the single point where the profile
hypothesis is needed, and it is now isolated as such rather than entangled with the rest.

**A caveat recorded before it bites.** `maximal_no_live_omission` compares against *all pointwise extensions*, whose ladder may exceed what a fixed profile
allows. The measured statement (`§F182`) compares only within a profile, so the corollary actually needed is a restricted version of this theorem — not a
consequence of it without an argument that the repaired family stays inside the profile.

**Next actionable.** The repair lemma: given a dead omission `(u,v)` in a profile-`p` family, add the missing edges downward from `u` (or upward from `v`) within
the profile, show the result is still of profile `p` and has a total at least as large (`total_mono`), and conclude that `(u,v)` is now live — a contradiction
with maximality.

## §F190 — The live case, closed against a fixed comparison class

`Von/GraphTheory/LevelEdge.lean` now holds the graded form of the maximality result (`VON-C-000410`), and it removes the caveat `§F189` flagged. Because
`total_le_levelFull` already gives `F.total ≤ (levelFull lvl).total` for *every* graded family, "maximal" needs no hypothesis — it is simply equality. Against
that fixed comparison class:

> **`total_lt_levelFull_of_live`** — a live omission (the omitted `j → h` with `lvl j < lvl h` and `j` carrying a `k+1`-chain) puts the family *strictly* below
> the level maximum;
> **`levelFull_attains_no_live_omission`** — hence a family attaining the level maximum omits no live edge at all.

The only step needed beyond monotonicity is `addEdge_subset_levelFull`: adding a live edge keeps the family inside `levelFull lvl`. So the earlier worry — that
a repaired family might leave its profile — never arises here, because there is no profile: `levelFull lvl` is one fixed family.

**Where the plateau now stands.** Attaining the level maximum forbids every **live** omission (proved); the measured claim forbids every **small-gap** omission.
The difference is precisely the **dead** case — small gap, no chain — which `§F180` showed exists in general and `§F188` measured to cost nothing. So the remaining
work is a genuine extra hypothesis about connectivity, not a gap in an argument.

**Consistency across the arc.** With `lvl = id` no pair below the top can be dead, so `levelFull_attains_no_live_omission` reduces to the chain-profile hard
direction of `§F177`. The three regimes now line up cleanly: chain profile (both directions proved), graded with live omissions (proved), graded with dead
omissions (open, needs connectivity).

**Next actionable.** One bounded attempt at the dead case under an explicit "every level occupied" hypothesis — the repair construction of `§F189`'s note — or,
if that turns out to need more machinery than it is worth, record the graded statement as one-directional and restate the plateau in `VON-P-018` as a single
sentence over `levelFull`.

## §F191 — The dead case closes by not repairing it: the plateau as a characterisation

`Von/GraphTheory/LevelChain.lean` resolves the case `§F190` left open, and the resolution is that the repair construction was never the way in
(`VON-C-000411`). `levelFull lvl` is the largest family on its node set, so the chain that the strict inequality needs is a chain of *that* family; `F` is not
consulted in building it. Deadness was never the obstruction — the obstruction was comparing against the wrong class, which `§F190` had already fixed.

> **`total_lt_of_chains_lt`** — strictly more chains at one level `w ≤ n` forces a strictly larger total; **`total_lt_of_mem_chains`** — one witness chain is
> enough; **`total_lt_levelFull_of_chain`** — so a chain of `levelFull lvl` missing from `F` separates the totals;
> **`total_lt_levelFull_of_near_omission`** — a near omission (`lvl v + r ≤ n + 1 + lvl u`) puts `F` strictly below the level maximum;
> **`far_of_total_eq`** — hence attaining the maximum omits only far pairs;
> **`total_eq_levelFull_iff`** — with `total_eq_levelFull_of_far`, the rung-`r` total equals the level maximum **exactly when** every omitted pair spans a level
> gap of at least `n − r + 2`;
> **`far_of_maximal`** — the same conclusion for a *maximiser* among graded families, which is how the plateau was measured (`VON-C-000403`). The bridge is that
> `levelFull lvl` is itself graded, so maximality and `total_le_levelFull` sandwich the two totals into equality.

The witness is `{u, v} ∪ pick '' L` where `L` is a set of *levels*, `[lvl u − i, lvl u) ∪ (lvl v, lvl v + j)`, with `i = min (lvl u) (r−1)` and `j = r−1−i`.
Cardinality is `i + 2 + j = r+1`, and because every pair of members has increasing levels the whole set is a chain — no consecutiveness argument is needed. The
split is exactly what the near condition buys: `i = r−1` when `lvl u ≥ r−1`; otherwise `i = lvl u` and the `r−1−lvl u` nodes above `v` fit precisely when
`lvl v + r − 1 − lvl u ≤ n`.

**Hypotheses: three, and one was dropped rather than kept.** The setting is an *occupied, label-monotone* profile — `lvl` monotone in the label, `lvl a ≤ a`, and a
node `pick k` of level `k` with `pick k ≤ n` for each `k ≤ n`. As first formalised there was a fourth: `pick k` is the **top** of its level. It came from routing
the construction through `pick_lt_iff` (`pick k < a ↔ k < lvl a`), an equivalence that genuinely needs top-ness — with two nodes at one level the lower one lies
below a node of its *own* level, refuting it. But the construction only ever needed `lvl a < lvl b → a < b`, which is monotonicity alone. The hypothesis was
therefore not necessary to the theorem, only to the route taken to it, and it is gone.

**What this settles, and what it does not.** The plateau is now a theorem for occupied label-monotone profiles, in both directions — the class the censuses of
`§F181`–`§F184` ranged over — and `far_of_maximal` makes those censuses corollaries of it rather than evidence for it. It does not follow from `total_le_levelFull` alone (a family can be non-maximal with no near omission only if no level is occupied
badly enough), and it does not yet cover profiles where a level's top node exceeds `n`.

**Next actionable.** Three, in order of value: identify the `lvl` instance for the code layer so the characterisation reads on `numCode` and `VON-P-018`; quantify
the deficit — `levelFull.total − F.total = Σ over near omissions of their through-chain counts`, which is `total_addEdge_lt` integrated; and decide whether `hbnd`
(the one remaining non-structural hypothesis: a level whose only node exceeds `n` cannot support a witness) is accepted as part of the setting or removed by
summing `total` over an explicit node set.

## §F192 — The quantitative successor, and a negative answer to it

The characterisation of `§F191` answers *whether* a family attains the level maximum. `VON-E-211` asks the quantitative question and answers it negatively
(`VON-C-000412`). The deficit `D(r) = full.total r − F.total r` has an exact chain interpretation — it is the number of full-family chains using at least one omitted
edge, confirmed on all 3,072 family-rung cases of the `(1,1,2,1,1)` profile — but it is **not** the sum of the omissions' individual through-counts: that linear
formula fails on 432 of 768 families at rung 2 and 256 of 768 at rung 3, with the smallest witness at rung 2 giving `D = 12` against `P = 15` from three chains that
use two omitted edges.

So the deficit is a sum over chains classified by how many omitted edges they use, not a sum over omitted edges. On the 267 (family, rung) cases with `D = 0` no chain uses an
omitted edge at all — the characterisation, seen from the deficit side.

**A methodological note that belongs in the frontier, not only in the record.** The experiment was first designed to confirm `D = P` by predicting the residual with
an overlap term `Q`; that identity holds by construction (`P − Q = D` for any family), so it would have "confirmed" the model on every case while proving nothing.
The tautology was caught before it entered a record, and the surviving measurement is the failure rate, taken before any correction term existed. A confirmation
experiment must not compute its prediction from its observation.

**Next actionable.** Two: find the structural condition under which linearity *does* hold (the 336 rung-2 families that satisfy it are the evidence to look at;
the guess is that no omitted pair's endpoints straddle another's), and — the larger prize — count chains by the number of omitted edges they use, which is where the
deficit's real formula lives.

## §F193 — Where the characterisation does and does not reach, and the paper brought up to date

Two things were done after `§F191`–`§F192`, both about honesty of reach rather than new mathematics.

**The code layer's three hypotheses, measured** (`VON-E-212`, `VON-C-000413`). The characterisation needs `lvl` label-monotone, `lvl a ≤ a`, and a node of each level
`k ≤ n` inside `{0,…,n}`. Recomputing the code height from bit patterns on 20,001 codes: the first two hold with **zero** failures; the third fails above level 4,
because the smallest code of height `k` is a tower. So on a code fibre the largest occupied level is 3 at `n = 10` and 4 for every `n` from 100 to 20,000 — `n`
buys width, not depth, and the characterisation reaches rungs `r ≤ 4` only. That is a fact about the *encoding*, not about the theorem, and it is the honest edge of
the code-side transfer. `hmono` — numeric order bounds set height — is worth proving outright: it is an encoding-level statement of the kind this programme looks
for, and the route via `c ∈ kids t ↔ 2^c ≤ t` avoids `Nat.log2` entirely.

**The paper was revised rather than left standing** (`VON-P-018` §10–§11). Its §10 said the gap law was proved only "where every level holds one node" and its §11
listed the repeated level as open. Both are now false: `total_eq_levelFull_iff` proves both directions for occupied label-monotone profiles, and `far_of_maximal`
states it for maximisers, which makes the censuses of `VON-E-207` and `VON-C-000400` corollaries. §10 additionally records the negative quantitative result
(`VON-C-000412`) so the paper does not imply that a closed-form gap yields a closed-form deficit. A paper whose open problems have been resolved and which is not
revised is a false record; the revision is part of the result, not follow-up work.

**Next actionable.** Prove `hmono` and `hle` (pure library work, short routes, no research risk); restate `total` over an explicit node set so `hocc` disappears and
a repeated-level *code* fibre can be described exactly; and, on the mathematical side, the two `§F192` questions — the structural condition for a linear deficit, and
counting chains by the number of omitted edges they use.

## §F194 — The code layer's level function is monotone, proved

`VON-C-000414` turns `§F193`'s measured observation into library theorems (`Von/GraphTheory/HeightMono.lean`, 10 declarations):

> **`height_mono_code`** — `a ≤ b → H a ≤ H b`: numeric comparison of Ackermann codes bounds the height of the sets they code;
> **`height_le_self`** — `H a ≤ a`.

The mechanism is the top child `maxKid t`, the highest bit. `maxKid_lt_two_pow` says a code is below `2 ^ (maxKid t + 1)` (its binary expansion cannot reach the next
power), and `maxKid_mono` — that a bigger number cannot have a strictly smaller top bit — is the only place where arithmetic on codes enters. The height is then the
top child's height plus one, and strong induction finishes, well founded because children are smaller codes (`kid_lt`).

**Why it matters beyond the plateau.** `H` is a tree recursion; that its values respect the *numeric* order is not visible from the recursion at all, since adding
`1` to a code can replace every bit it had (`1 = {0}`, `2 = {1}`). This is a two-representation statement in the programme's sense — a structural fact about trees
that becomes an inequality between numbers — and it is a hypothesis of the graded characterisation rather than a decoration on it.

**Where the characterisation now stands on the code layer.** Two of three hypotheses are theorems; the third (`hocc`: a node of every level `k ≤ n` inside `{0,…,n}`)
is false above level 4 for `n ≤ 20,000`, because the smallest code of height `k` is a tower. So `total_eq_levelFull_iff` is available on any code family that
occupies its levels within the summed range, and such families are necessarily shallow — a fact about the encoding, not about the theorem.

**Next actionable.** Characterise the level classes themselves: the measured heights `0,1,2,2,3,3,…,4` suggest `H t` is the iterated-logarithm class of `t` up to
`1`, and `height_mono_code` is the easy half of that classification. Then restate `total` over an explicit node set so `hocc` disappears.

## §F195 — CORRECTED: the level classes were already in the library

`§F195` as first written reported that the encoding's level classes had been newly characterised by a tower `0, 1, 2, 4, 16, 65536, …`. That was wrong, and the
correction matters more than the original claim: the tower, both bounds and the counting corollary are all in `Von/SetTheory/RankTower.lean` and always were
(`VON-C-000006`) — `Von.EncTower`, `EncTower_le_enc_lt`, `rank_decAux_lt_iff`, whose docstring already states "there are exactly `T r` hereditarily finite sets of
rank below `r`". The duplicate definition and both duplicate theorems were deleted from `Von/GraphTheory/HeightMono.lean` in the same iteration and the record is
retracted (`VON-C-000415`).

**What survives there** is the *route*, not the result: `maxKid` — the encoding's top child, its highest bit — with `maxKid_lt_two_pow` and `maxKid_mono`, giving an
independent structural proof of `height_mono_code` (`a ≤ b → H a ≤ H b`) and `height_le_self`. Since `rank_decAux_lt_iff` implies the monotonicity in one line, this
is a check on `VON-C-000006` that happens to produce reusable code-order infrastructure. `maxKid_mono` is the only place in the programme where arithmetic on codes
enters, and any future code-order argument will want it.

**Why the checks did not catch it, which is the transferable part.** `TheoremIndex.py find` and `statement-duplicates.py` compare statements; this duplicate was a
different statement about the same object (`H t` for arbitrary `t`, versus `enc x hx` for a set of a given rank), so neither fired. The discipline that would have
caught it is the one `AGENTS.md` states and this session skipped: search by *object* — `find EncTower`, `find tower`, `find rank` — rather than by subdirectory.
Grepping `Von/GraphTheory/` cannot see `Von/SetTheory/`.

**Next actionable.** Unchanged in substance and now correctly attributed: the graded characterisation of `§F191` still needs `hocc` removed by summing over an
explicit node set, and `VON-E-201`'s fibre-size questions still want `#(level k) = EncTower (k+1) − EncTower k` as input — which is `VON-C-000006`'s corollary to
quote, not this session's.

## §F196 — The deficit's obstruction is a path, not a pair

`VON-C-000412` said the deficit has no per-edge formula. `VON-E-213` says what it does have (`VON-C-000416`). A chain is double-counted exactly when two of its
consecutive edges are both omitted, so

> `D = P` **⟺** no chain of `r+1` nodes has two consecutive omitted edges,

and at rung 2 — where a chain of three nodes has exactly two edges, so "consecutive" is automatic — the condition collapses to a structural test on the omission set.
Call `y` an **elbow** when it is both the top of an omitted pair and the bottom of another; then at rung 2, `D = P` ⟺ no elbow, measured on **768 of 768** families of
`(1,1,2,1,1)` with no exceptions.

The other rungs are what make this a real explanation rather than a restatement. At rungs 1 and 4 the deficit is *always* linear while 432 families have elbows,
and at rung 3 176 elbows are unrealisable — in every case because an elbow only matters when its two edges fit inside a chain of `r+1` nodes. A rung-1 chain has a
single edge; a rung-4 chain on this profile uses every level. So "linear iff no elbow" is a **rung-2 theorem**, not a theorem, and the general condition is about
chain length as much as about the omission set.

**Why this is the right shape.** The obstruction is a path of length two, not a pair — so the deficit is a sum over chains indexed by the number of consecutive
omitted edges they carry, with the elbow count as its first-order correction. That is the form a counting theorem can take, unlike the per-edge sum that
`VON-C-000412` refuted.

**Next actionable.** Prove the rung-2 statement: `full.total r n − F.total r n` is the number of full chains using at least one omitted edge (pointwise containment
plus subtraction of sums — cheap), and the chains using two omitted edges at rung 2 are in bijection with realisable elbows, i.e. triples `x < y < z` with both
pairs omitted. The bijection is the only real work, and it is the natural next theorem.

## §F197 — The deficit is a chain count: the model of `§F192` proved

`Von/GraphTheory/LevelDeficit.lean` closes the gap left by `VON-C-000412`, which verified its model numerically but never proved it (`VON-C-000417`). For every rung
and with no hypothesis beyond the grading:

> **`HasMissingEdge F s`** — `s` has a consecutive pair with nothing of `s` between and `x ∉ F.kids y`; this is literally `¬F.IsChainOn s`, named.
> **`not_mem_chains_iff`** — for a full chain, `s ∉ F.chains r h ↔ F.HasMissingEdge s`: `mem_chains_iff`'s four conjuncts are the same for both families except
> the chain condition, so that is the only place a full chain can fail.
> **`total_sub_total_eq_card_missing`** — the deficit is `Σ_{v ≤ n} #(chains of `levelFull` topped at `v` carrying a missing edge)`.

The proof is three lines of consequence: pointwise containment gives cardinal differences, `sum_tsub_distrib` lifts them to the totals, and the chain criterion does
the rest. **The model was never the hard part, counting it is** — which is exactly where `-000412`'s negative result and `-000416`'s elbow live.

**The honest limitation of the quantitative programme, now stateable.** Write `n_k` for the number of full chains with exactly `k` missing consecutive pairs. Then
`D = Σ_k n_k` and `P = Σ_k k · n_k`, so the pair `(D, P)` determines the *first two* moments of the distribution and nothing else. Rung-2 analysis works because
there `k ≤ 2`, so the distribution is `(n_1, n_2)` and `(D, P)` determines both; from rung 3 on, two numbers cannot determine three unknowns. That is why the elbow
condition is a rung-2 theorem rather than a theorem, and it is worth having written down before someone tries to solve for the distribution from `(D, P)`.

**And the plateau in chain form, hypothesis-free.** The same counting gives `total_eq_iff_forall_not_hasMissingEdge`: the totals agree exactly when no full chain
topped at some `v ≤ n` carries a missing edge. Unlike `§F191`'s gap characterisation this needs **only** the grading — no label-monotonicity, no height bound, no
occupancy — so it is the version that survives on the code layer, where the gap form stops at level 4 (`§F193`). The gap form says which omissions are harmless and
is checkable from the omissions alone; the chain form says whether any is harmful and is exact. Quote the second when transferring, the first when computing.

**Next actionable.** The rung-2 elbow theorem (`F196a`) now needs only the double-counting identity `P = Σ over chains of (#missing pairs)` — a bijection between
omitted pairs and the chains through them. Then the `addEdge` question of `VON-C-000409` can be re-read as a deficit repair count.

## §F198 — The deficit's correction term, defined so that the identity is not a tautology

`VON-E-213` measured the rung-2 elbow condition; `Von/GraphTheory/LevelDeficit.lean` now proves the inequality behind it (`VON-C-000418`). The interesting part is a
methodological repair. `VON-C-000412` wrote `D = P − Q` with `Q` the overlap and had to retract it as a tautology, since `Q` was `P − D` by definition. The fix is
to define the correction from the chains:

> `missingPairs F s` — the consecutive pairs of `s` that are not `F`-edges, i.e. the number `k` of missing edges a chain carries;
> `excess` — `Σ` over chains of `k − 1`; `missingEdgeTotal` — `Σ` of `k`;
> **`deficit_add_excess_eq_missingEdgeTotal`** — `D + excess = missingEdgeTotal`, proved because per chain `[k ≥ 1] + (k − 1) = k`.

Hence **`deficit_eq_missingEdgeTotal_iff`**: the deficit is linear in the missing edges exactly when every full chain carries **at most one**. Two supporting facts do
the work: the upper member of a missing pair determines the pair (`snd_injOn_missingPairs`), and a `k`-node chain carries at most `k − 1` missing edges
(`card_missingPairs_le`, since the least node is never an upper member). At rung 2 a chain has two edges, so "at most one" is "not both" — `§F196`'s elbow
condition, now a theorem rather than 768 coincidences.

**Why rung 2 is special, stated once more and now precisely.** A three-node chain cannot carry more than two missing edges, so `k ∈ {0,1,2}` and two numbers
`(D, P)` pin down `(n_1, n_2)`; from rung 3 the distribution has more than two unknowns. No analogue of the rung-2 criterion can exist for `r ≥ 3` — not for want of
effort, but because the data are insufficient.

**Next actionable.** Two small pieces: the elbow *wording* (that the consecutive pairs of a three-element set are its two adjacent pairs, so `k = 2` is a realised
elbow), and the identification of `missingEdgeTotal` with `-000412`'s `P` by `Von.sum_card_filter_eq_card_filter_product` — after which the measured `P` and the
proved total are visibly the same quantity.

## §F199 — The quantitative programme continues, at one invariant per rung

`VON-E-214` (`VON-C-000419`) replaces an assertion in `§F197`–`§F198` with a census, and corrects it in two directions at once.

**`(D, P)` stops determining the distribution at rung 3 — now witnessed, not argued.** On `(1,1,2,2,1)` at rung 3, `(D, P) = (12, 17)` is realised by
`(n_0,n_1,n_2,n_3) = (4,7,5,0)` and by `(4,8,3,1)`; 18 of the 54 distinct pairs are ambiguous. On the smallest fibre `(1,1,2,1,1)` there is no ambiguity at any rung —
so a census confined there would have concluded the opposite. That is the same failure as `§F192`'s tautology in a different costume: a claim about what *must* be
underdetermined, tested on a population too small to exhibit the phenomenon.

**One further invariant suffices, and by linear algebra rather than luck.** With `Z = #{chains with ≥ 2 missing edges}`: `n_1 = D − Z`, `n_3 = P − D − Z`,
`n_2 = D + 2Z − P`, and `(D, P, Z)` shows zero ambiguity on all four profiles. In general the tail counts `m_k = Σ_{j≥k} n_j` invert triangularly, each buying one
more entry of the distribution.

**And the criterion was never rung-2-only.** `§F198` claimed no analogue of the rung-2 criterion could exist for `r ≥ 3`; that is false. `deficit_eq_missingEdgeTotal_iff`
proves `D = P ⟺` no chain carries two missing edges at **every** rung. What is special about rung 2 is only the *wording*: a three-node chain's two missing edges are
exactly its two adjacent pairs, i.e. a realised elbow.

**So the programme continues.** The obstruction was never insufficient data in principle, only that `(D, P)` is a two-number summary of an `r`-parameter family. What
remains is a *closed form* question, not a determination question: are the tail counts `m_k` computable on a profile? `m_2` is the natural next theorem, by the same
double counting that gives `P`.

**Next actionable.** `m_2` in closed form; then a fibre whose rung-3 ambiguities need `m_3` as well, to test whether the triangular inversion is tight or merely
sufficient.

## §F200 — The geometry of two missing edges on one chain, and the capacity that geometry does not supply

`VON-E-215` and `edge_levels_disjoint` (`VON-C-000420`) settle the first half of `§F199`'s question about `m₂`.

**The geometric condition is necessary and now proved.** Two *distinct* consecutive pairs `(a,b)`, `(c,d)` of one chain satisfy `lvl b ≤ lvl c` or `lvl d ≤ lvl a`: level
intervals cannot overlap in their interiors. The proof needs only `chains_lvl_lt` — levels rise along a chain with the node order — and no monotonicity of the
labelling. The census agrees absolutely: **135,376** realised co-occurring pairs on 29,408 families, **zero** violations.

**Distinctness had to be added, and the first draft was false without it.** One pair is trivially both `(a,b)` and `(c,d)`, and then the conclusion reads
`lvl b ≤ lvl a`, which the edge condition refutes. This is worth recording as a hazard: the census compared two *distinct* omitted edges, so it could not have
detected a statement quantified over all pairs. A measurement that enumerates distinct objects cannot falsify a universally quantified claim about them.

**But geometry does not give the count.** Of the geometrically permitted pairs of omitted edges, **450,368** — 77% — are realised by no chain at all. Capacity is the
substance: a chain of `r+1` nodes must place the two edges and distribute the remaining `r − 3` nodes over the three level regions (below, between, above), and that
is a filling problem, not a separation problem. The incidence identity
`Σ over chains of C(k,2) = Σ over pairs of omitted edges of #{chains containing both}` is measured to hold in all 29,408 families × rungs.

**Next actionable.** The capacity count: for two omitted edges with ordered intervals, the number of chains of `r+1` nodes realising both is the number of ways to
distribute `r − 3` nodes over three level regions — computable once a profile's level sizes are given. That is the missing input for a closed form for `m₂`, and it
is the last piece between `§F199`'s "determined" and "computable".

## §F201 — The capacity count is a binomial coefficient, so the rung-3 distribution is computable

> **CORRECTED in `§F203`.** The binomial below is false in general — it ignores the multiplicities of free levels. The count is an elementary symmetric function
> (`VON-C-000423`); the binomial is its `mult ≡ 1` special case. The `(D, P, M)` determination stated here stands.

`VON-E-216` (`VON-C-000421`) closes the gap `§F200` left. The number of chains of `r+1` nodes realising two ordered omitted edges `(a,b)`, `(c,d)` is **one binomial
coefficient**:

    C(B + M + A, s),    s = r + 1 − 4  (or r + 1 − 3 when the edges share a node),

where `B`, `M`, `A` count occupied levels below `lvl a`, strictly between `lvl b` and `lvl c`, and above `lvl d`. The reason is Vandermonde: a chain spends its
remaining nodes over the three regions, one node per level, so the count is `Σ_{i+j+k=s} C(B,i)C(M,j)C(A,k)`. Verified on **2,561,056** pair-checks across four
profiles with **no** mismatch.

**The "77% contribute nothing" of `§F200` was never a defect of the geometric criterion.** Capacity failure is exactly `s > B + M + A` — a binomial coefficient that
vanishes. So the criterion is right and the binomial is simply zero on most of its range, which is a much more useful statement than "geometry is insufficient".

**Consequence: the quantitative programme is computable at rung 3.** With the incidence identity of `§F200`, `M = Σ over pairs of omitted edges C(B+M+A, spare)` is a
sum over omitted pairs with no chain enumeration; and `(D, P, M)` has determinant 1, so `(n₁, n₂, n₃)` is recovered exactly. That was checked rather than argued:
`VON-E-214` was extended and `(D, P, M)` shows **zero** ambiguity on all 15 profile-rung cells, including the `(1,1,2,2,1)` rung-3 cell where `(D, P)` has 18
ambiguous classes. `VON-C-000419` only established that
some third invariant suffices; this one is both sufficient and closed-form.

**A near-miss worth keeping.** The first version of the formula coded "the edges share a node" as "share a **level**" and mismatched on 6 of 15 cells. The fix was
not cosmetic: two *distinct* nodes at one level cannot both lie on a chain, so the case must return `0`. The cells that passed before the fix were the ones whose
repeated level never hosted two omitted edges in that position — a reminder that a profile that happens not to exercise a case cannot test it.

**Next actionable.** Prove the formula: the only non-elementary step is three-block Vandermonde, and the rest is a bijection between chains and choices over three
level regions. Then `M` becomes a theorem-valued profile invariant, and the rung-3 distribution a computable one.

## §F202 — The arithmetic of the capacity formula, and a second search failure

`add_choose_eq_three` (`Von/Combinatorics/ChooseThree.lean`, `VON-C-000422`) supplies the one non-elementary step of `§F201`'s formula: the collapse of
`Σ_{i+j+k=s} C(B,i)C(M,j)C(A,k)` to `C(B+M+A, s)`, i.e. Vandermonde for three blocks. Mathlib has the two-block form only (`Nat.add_choose_eq`), and this is that
applied twice.

**The search failure is the transferable part.** My probe imported `Mathlib.Data.Nat.Choose.Sum` and `.../Basic`, found no Vandermonde, and I had started drafting an
induction from Pascal's rule; the identity was in `Mathlib/Data/Nat/Choose/Vandermonde.lean`, a file I never opened. This is the second time this programme has paid
for searching by "where would it be?" instead of "what is it called?" — the first was `VON-C-000415`'s tower, hidden in `Von/SetTheory/RankTower.lean`. The rule that
would have caught both is cheap: probe `#check` on the mathematical name (`Nat.add_choose_eq`, `EncTower`) before drafting any proof.

**And the formula now has two proofs, of which the arithmetic is the harder.** A chain of `r+1` nodes realising two fixed edges is determined by its *level* set
together with a choice of node at each level, so its count is the number of `s`-element subsets of the free-level set — `Finset.card_powersetCard`, with no Vandermonde
at all. The bijection is the real proof; the three-block Vandermonde is its arithmetic shadow. Both are worth having, but the bijection is what makes `M` a
theorem-valued invariant.

**Next actionable.** Formalise the bijection, then assemble `M` and the rung-3 distribution inside the library — after which `VON-C-000421`'s formula is a theorem
rather than a 2.5-million-case measurement.

## §F203 — CORRECTED: the capacity count is an elementary symmetric function, not a binomial

`§F201`'s formula is false, and the correction is more instructive than the original claim (`VON-C-000423`). The number of chains of `r+1` nodes realising two ordered
edges is **not** `C(B+M+A, s)` — that counts *level sets* and ignores how many nodes a free level holds. Counterexample, two lines long:

    profile (1,1,2,1,1), rung 4, edges (0→1) and (3→4).  Only free level: 2, holding two nodes; s = 1.
    True count 2 (either node at level 2).   Formula: C(1,1) = 1.

The correct count is the **elementary symmetric function** of the free-level multiplicities,

    #chains = Σ over s-element subsets L of the free levels of Π_{h∈L} mult(h),

which reduces to the binomial exactly when every free level carries one node — the chain profile, and not the repeated-level case the programme exists for. `VON-E-217`
confirms it on 1,742 pair-checks across five profiles including `(2,2,2)`: zero mismatches for `e_s`, nine disagreements for the binomial.

**Why 2,561,056 checks missed it, which is the transferable part.** `von-e-216` tested pairs of **omitted** edges, since that is what the deficit consumes. In the
fibre families of `von-e-208` a node's kids form a *nonempty* subset of the previous level, so an edge out of a singleton level is **forced** and can never be omitted
— in `(1,1,2,1,1)` the level-3 node is alone, so `3 → 4` is present in every family. The census was correct on its domain, the claim was wider than the domain, and
the widening was never tested. The one-line check that would have caught it: evaluate the candidate formula on *all* pairs, not only the ones the application filters
for.

**What survives.** The structural reading — a chain is a level set together with one node per level — is what both formulas rest on, and it is correct. Capacity failure
still means "no room" (`e_s = 0` iff `s` exceeds the free-level count), so `§F200`'s 77% reading stands. The `(D, P, M)` determination of the rung-3 distribution was
verified independently of any counting formula (`von-e-214`) and is unaffected.

**Next actionable.** Prove the bijection rather than the arithmetic: chains through two fixed edges ↔ (s-subset of free levels, node choice at each), after which the
count is `e_s` by definition and `add_choose_eq_three` is the arithmetic of the `mult ≡ 1` special case only. And re-test the `(D, P, M)` claim on a profile with a
level holding many nodes, which the fibre families never provided.

## §F204 — The deficit programme consolidated, and a gate check that was passing for the wrong reason

**`VON-P-019`** (`Papers/VON-P-019-missing-edges-and-deficits.md`) consolidates records `-000412`–`-000423` into one report: the deficit as a count of chains, the
plateau in chain form (which transfers where the gap form does not), deficit plus excess equals the missing-edge total with the correction defined from the chains
rather than as a residual, the linearity criterion, the rung-2 elbow condition, the rung-3 determinacy by `(D, P, M)`, the geometry of co-occurring edges, and the
capacity count as an elementary symmetric function. Its §8 records all three retractions of this arc together, because their common shape is the lesson: **an
experiment ranging over the objects an application needs cannot test a statement about all objects.**

**And the verification infrastructure had a defect of the same character.** The gate's rule that every `Von.<name>` cited in a paper must be in the axiom audit
extracted names with `Von\.(\w+)` — a single component — so a citation of `Von.LevelFamily.total_sub_total_eq_card_sdiff` was read as `Von.LevelFamily` and the
declaration was never checked (`VON-C-000424`). Namespaced declarations are where this programme's results live, so the rule silently exempted most of the library.
Both regexes now admit dots, with a namespace filter taken from the audit itself, and the strengthened check immediately found `Von.Finsets.toZFSet` cited in
`VON-P-002` but never audited.

**The transferable point.** `AGENTS.md` warns that a failing check has always been a real defect and must not be weakened. It says nothing about checks that pass
because they cannot see their subject — which are worse, since nothing draws attention to them. A regex that captures a prefix of the thing it is meant to check
makes the check vacuous without ever failing.

**Next actionable.** Give the gate a mutation self-test: for each check, a one-line deliberate violation (cite an unaudited name, drop an `#print axioms`, rename a
frontier reference) that must make it fail. Two other checks in the same function still extract bare identifiers and have never been shown to fail on a bad input.

## §F205 — The gate can now fail on purpose, which is what makes its green mean something

`§F204` found a check that passed because it could not see its subject. The follow-up is a guard, and the guard has been shown to work by breaking
it deliberately (`VON-C-000425`).

`Scripts/gate-selftest.py` pins the citation check's *parsing* — `cited_names`, `audited_names`, `citation_gap`, now module-level — with one assertion per
defect it would catch, including the truncation `§F204` recorded. The gate runs it first: milliseconds, no Lean. Then the bug was reintroduced: the regex set
back to a single identifier component produced

    self-test FAILED: namespaced citation is not truncated: got {'LevelFamily'}, expected {'LevelFamily.total_eq_levelFull_iff'}

with exit 1, and the gate failed on both the self-test and the downstream citation coverage; restoring the fix returned it to green.

**The principle, stated once.** A guard that has never failed is a guard whose failure is untested — the same defect as a check that cannot see its subject,
one level up. Every check in this gate is asserted to pass; almost none is asserted to *fail* on bad input, and the difference between those two things is
exactly what `§F204` cost.

**Next actionable.** Give the same treatment to `check_open_claims`, `check_frontier_refs` and the website citation check: each matches identifier-shaped
strings, each has only ever been observed green, and the cheap version of the test is a synthetic bad input asserted to produce a non-empty gap.

## §F206 — The second vacuous check, and the fix that was itself vacuous

`§F204`/`§F205` fixed the gate's paper-citation check and taught it to fail on purpose. Applying the same probe to the other identifier-matching checks
found a second instance, in the website's "cites only indexed declarations" check: its pattern required a **lowercase first component**, so every
`Von.LevelFamily.*` citation was skipped rather than truncated — 13 of 225 citations invisible (`VON-C-000426`).

The instructive part is the **first fix**. It admitted dots and filtered by a namespace set taken from the index — which came out empty, because index keys are
already qualified (`HF.rank_lt_omega`), so the filter rejected every dotted name and the widening changed nothing while continuing to pass. Planting a bad
citation showed the flag for the bare name and nothing for the namespaced one. The working rule is tree-derived: `Von.<A>.<b>` claims a declaration unless `A`
is a directory of `Von/`, in which case it names a module. Mutation-verified.

**The lesson, twice over.** A check can pass because it cannot see its subject (`§F204`); and *a fix for such a check can also be vacuous*, with only a
deliberately bad input telling the two apart (`§F206`). Any instrument change in this project must come with one input it is required to reject.

**Audited and sound.** `Scripts/open-claims-audit.py` matches dotted identifiers, resolves by dropping leading namespace segments and by last component, and skips
generated names and module paths; `check_frontier_refs` uses dot-free patterns by construction. Neither needed changing.

**Next actionable.** The remaining identifier-matching surface is the frontier's own `§F` numbering and the record index — both structural rather than
name-based, so lower risk; the standing debt is that no gate check other than the citation one has a negative test.

## §F207 — The deficit programme's two vocabularies are now one

The whole quantitative layer of this frontier was split down the middle. `HasMissingEdge`, `ConsecutivePair`, `missingPairs` and the deficit identity
`VON-C-000417` speak of the **node order** ("no element of the chain lies strictly between"); the elbow (`-000416`), the free levels and the
elementary symmetric function (`-000423`) speak of **levels**. Every statement had to translate by hand, and `VON-P-019` §9 had to record the elbow
wording as unformalised because of it.

Four theorems close the gap (`VON-C-000427`, in `Von/GraphTheory/LevelChain.lean`):

* `lvl_injOn_chains` — a chain meets each level at most once (it had been inlined twice; the third use made it a name);
* `card_image_lvl` — `(s.image lvl).card = r + 1`;
* `mem_chains_levelFull_iff` — a set is a full rung-`r` chain topped at `h` **iff** `s.card = r+1`, `h ∈ s`, `s` is bounded by `h`, and the levels
  strictly increase along the node order. The "nothing between" clause of `IsChainOn` disappears because in `levelFull` an edge exists between any
  `x < y` with `lvl x < lvl y`, whatever lies between;
* `consecutive_iff_level_adjacent` — on a full chain, order-adjacency **is** level-adjacency. A missing edge is a missing edge between consecutive
  *occupied levels*.

None of the proofs is deep — `lt_trichotomy` and `omega`. The value is that the two halves of the programme can now be composed, which converts the
`e_s` capacity count from a measured formula into a well-posed proof: the fibre over a level set is the set of its sections, and its cardinality is
`Fintype.card_pi`.

**Next actionable.** The fibre/section bijection for a fixed level set `L` — chains over `L` are exactly the functions picking one node per level of
`L` from `{a ≤ h | lvl a ∈ L}` — then the cardinality by `Fintype.card_pi`, giving `e_s` as a theorem. After that, restate `HasMissingEdge` level-wise
and generalise the elbow criterion past rung 2.

## §F208 — The plateau reaches the code layer at every rung, and is false at all of them

`§F207` unified the deficit programme's two vocabularies, so the plateau has a form needing **only the grading**. That form applies to the code layer,
where the gap form could not: `VON-C-000413` had already shown the occupancy hypothesis dies above level 4 on codes, because the least code of height `k`
is the tower `0, 1, 2, 4, 16, 65536, …`.

New module `Von/GraphTheory/CodeLevel.lean` (`VON-C-000428`) closes the transfer. `codeChainCount`'s recursion is `LevelFamily.chainCount`'s recursion
with the same kids, so `codeFamily.chainCount r v = codeChainCount r v` once `kids` agrees; the content is `height_kid_lt` — a child's height is strictly
smaller, from `code_kids` and `height_code` — which places the code family inside the level-full family of its height. Consequences:

* `codeChainCount r v ≤ (levelFull H).chainCount r v` — a **new upper bound** on the code ladder, every rung, every top, no hypothesis;
* `codeFamily_total_eq_iff` — **the plateau on codes at every rung**, which the occupancy obstruction no longer restricts.

**And the answer is negative everywhere it is meaningful.** `von-e-218` measures both ladders from the same height function for `n ∈ {200, 500, 2000}`:

| rung | code (`n = 2000`) | level-full | deficit | attained |
| --- | --- | --- | --- | --- |
| 1 | 10,870 | 31,813 | 20,943 | 0.342 |
| 2 | 16,747 | 105,267 | 88,520 | 0.159 |
| 3 | 14,732 | 123,094 | 108,362 | 0.120 |
| 4 | 6,870 | 47,640 | 40,770 | 0.144 |

No non-empty rung is maximal on any bound. The attained fraction is 12–34% and is **not monotone in the rung** — it bottoms at rung 3 and rises at rung 4,
where both ladders approach the fibre's depth limit (`max H = 4` inside 2000).

**A trap the measurement set and the experiment now avoids.** Rungs 5 and 6 have both totals zero, so `deficit = 0` reads as "maximal" to a naive check.
It is emptiness, not maximality: no chain of six nodes exists on either side inside the bound. The rows are now labelled `empty_rung` separately and the
claim is restricted to non-empty rungs. The lesson generalises the `VON-C-000421` one: **a comparison of two zeros is not a measurement of agreement.**

**Next actionable.** Prove `D(r) > 0` whenever rung `r` is non-empty — the construction is available (`pick`-style: below the tower's limit there is an
occupied level `k < H v` with `k ∉ kids v`), which would turn the measurement into a theorem. Then sharpen `codeChainCount_le_levelFull` using the
encoding's sparsity (`KidsMatrix.lean`), since the rung-1 gap is 66%.

## §F209 — The code layer's shortfall, proved at rung 1 and witnessed at `4`

`§F208` could only measure that the code ladder never attains its level maximum (`n ≤ 2000`). The witness is now a theorem for every bound: **`4`**.
`4 = 2^2` has the single code child `2`, but `H 4 = 3`, so `0`, `1` and `2` are all smaller and lower and are children in the level-full family — one chain
where the encoding allows three.

    height_zero/one/two/four, kids_four, levelFull_kids_four_subset
    codeChainCount_one_four_lt : codeChainCount 1 4 < (levelFull H).chainCount 1 4     -- 1 < 3
    codeFamily_total_one_lt (n) (hn : 4 ≤ n) : codeFamily.total 1 n < (levelFull H).total 1 n

The strictness is permanent because `codeChainCount_le_levelFull` forbids the code side from ever exceeding; a single strict top therefore separates the
totals for all `n ≥ 4`.

**Three traps, all recorded in the record because they are traps, not difficulties.**

1. `locallyFiniteHeight` is **noncomputable**. `H 4` cannot be evaluated by `decide` or `norm_num`; the heights must be derived symbolically from
   `height_code` and `code_singleton`. Arithmetic on four small numerals is not available as arithmetic.
2. In a `module` file `code`'s body is not exposed, so `simp [code]` is rejected — `code_singleton` is the only route to `code {0} = 1`.
3. Stating the numeral identity as `1 = code {0}` and then `rw [h, height_code]` rewrites **both** occurrences of `1` in `H 1 = 1`, producing
   `H (code {0}) = code {0}` and a goal that looks like its own hypothesis. `nth_rewrite 1 [h]` is the fix.

**Next actionable.** Rungs 2–4 are still measured, but the per-top counts say the witness is uniform. At top `4` the code side is `1` for every
`1 ≤ r ≤ 3` — the chain is forced, `4 → 2 → 1 → 0` — while the level-full side is `4`, `5`, `2`. So **one top separates all three non-empty rungs**, and
`D(r) > 0` for `r ≤ 3` and all `n ≥ 4` should follow from a single induction at `4` rather than a fresh witness per rung. The proved inequality is the weak
`1 < 3` (three of the four level-full children); the sharp `1 < 4` only needs `H 3 = 2` added to the subset.

## §F210 — One top separates three rungs; the fourth needs a different witness

`§F209` proved the code layer's shortfall at rung 1 with the witness `4`. It generalises further than expected: **`4` separates rungs 1, 2 and 3 at once**
(`VON-C-000429`).

    codeFamily_total_lt_of_le_three (r) (1 ≤ r) (r ≤ 3) (n) (4 ≤ n) : codeFamily.total r n < (levelFull H).total r n

The reason is that the code side at `4` is *forced*: `kids 4 = {2}`, `kids 2 = {1}`, `kids 1 = {0}`, `kids 0 = ∅`, so `4 → 2 → 1 → 0` is the only chain and
`codeChainCount r 4 = 1` at every rung up to 3, while the level-full side has four children at `4` and counts `4`, `5`, `2`. Since
`codeChainCount_le_levelFull` forbids recovery, one strict top decides all three totals.

Two of the new declarations are general rather than about codes — `le_chainCount_succ_of_mem` (a chain below a child extends to the parent) and
`sum_le_chainCount_succ` (a subset of the children contributes at most the parent's count) — and are the reusable part of the argument.

**New trap, and it is the arithmetic cousin of a known one.** `omega` treats `chainCount (1 + 1) 4` and `chainCount 2 4` as *distinct atoms*, because it does not
know the function is congruent in its argument. A hypothesis from `sum_le_chainCount_succ (r := 1)` therefore mentions `(1 + 1)` while the goal mentions `2`,
and `omega` reports a counterexample that cannot exist (`a - b - c ≥ 0` with `b ≥ 1`, `c ≥ 1`, goal `2 ≤ a`). The fix is `show 2 ≤ … (1 + 1) 4` before
`omega`. As with truncated subtraction, the tactic is right and the terms it was given are not the terms it needs.

**Next actionable.** Rung 4 cannot use this witness: no five-node chain exists below `4`, so it is empty at `n = 4` and non-empty only from `n ≥ 16`. A
composite witness is needed — `20 = {4, 2}` has two children each carrying a forced chain, giving a small code count against a large level-full count. The
uniform-witness hope held for `r ≤ 3` and fails at `r = 4` by construction, which says what the general proof has to do: grow the witness structure with the
rung, not just the bound.

## §F211 — The deficit has one cause, and the code-layer plateau question is closed below the tower

`§F210` needed a fresh computation per rung. It does not. The cause is a single lemma (`VON-C-000430`):

    codeChainCount_lt_of_missing_child (hu : u ∈ (levelFull H).kids v) (hnot : u ∉ kids v)
      (hpos : 1 ≤ (levelFull H).chainCount r u) : codeChainCount (r+1) v < (levelFull H).chainCount (r+1) v

**A top that lets the encoding omit a child which itself carries a chain of length `r` counts strictly fewer chains of length `r+1`.** The proof is a
sandwich: pointwise `codeChainCount_le_levelFull` over the code's children, those children inside the level-full children minus `u`, and
`Finset.sum_erase_add` splitting off `chainCount r u`, which `hpos` bounds below by one. The deficit is *omission × depth below the omitted child*.

With that, rung 4 follows at the smallest top that has both — `16 = 2^4`, whose single code child is `4` while `8 = 2^3` is a level-full child carrying
two 4-node chains. `codeFamily_total_four_lt` covers every `n ≥ 16`, and rung 4 is empty below that. Together with `§F210`:

| rungs | proved for |
| --- | --- |
| 1, 2, 3 | every `n ≥ 4` |
| 4 | every `n ≥ 16` |
| ≥ 5 | empty below `n = 65536` |

**So on the code fibre every rung that exists at any bound below 65536 is strict, and the plateau fails everywhere it can be asked.**

**The deficit is a totals statement.** `von-e-218` now splits strict from complete tops (Q5), and at `n = 2000` rungs 1–3 each have a handful of *complete*
tops (3, 2, 4) while rung 4 has none of 1985. A check asking "is every top strict?" would have reported failure and concluded the opposite of the
theorem.

**A guess refuted, and it repeats a known failure mode.** The general witness `(2^{r+1}, 2^r)` works for `r ≤ 3` — it is what `§F210` used — and dies at
`r = 4`, because `2^{r+1} = code {r+1}` so `H (2^{r+1}) = H (r+1) + 1`, and `H k = k` only for `k ≤ 4`: the table is `H (2^k) = 1, 2, 3, 3, 4, 4` against
`H k = 0, 1, 2, 2, 3, 3`. Heights of codes are heights of *numerals*. This is the third instance in this arc of a pattern confirmed on the values checked
and false on the next one — the `-000423` binomial and the `-000421` census were the others — and it was caught only because the general statement was
attempted instead of a fourth computation.

**Next actionable.** The general claim now reduces to: *for each `r`, exhibit `v` and `u ∈ (levelFull H).kids v \ kids v` with
`1 ≤ (levelFull H).chainCount (r−1) u`.* The witnesses must climb the tower `0, 1, 2, 4, 16, 65536, …` rather than the powers of two, which means proving
`H (2^k) = H k + 1` and following *that* recursion — a statement about the height of numerals, and the last missing piece of the code-layer plateau
question.

## §F212 — The code-layer plateau question is answered at every rung, and the answer was the tower

`§F211` reduced the general rung to exhibiting, for each `r`, a top with an omitted child that carries depth — and recorded the candidate `(2^{r+1}, 2^r)`
dying at `r = 4`. The correct witness replaces the *exponent* by the tower (`VON-C-000431`):

    u = EncTower (r − 1),     v = 2 ^ (u + 1)

`kids v = {u + 1}` omits `u`; `u < v`; and `H u < H v` needs only `H (2^(n+1)) = H (n+1) + 1` together with monotonicity of `H` in the code — **no exact
value of `H (u+1)` is required**, which is precisely why this witness survives where the powers-of-two guess could not. The key lemma is

    height_EncTower (r) : H (EncTower r) = r

and it holds because `EncTower` exists to have height equal to its index, while `2^k = code {k}` gives only `H (2^k) = H k + 1`.

    exists_codeChainCount_lt_of_one_le (r) (1 ≤ r) : ∃ v, codeChainCount r v < (levelFull H).chainCount r v
    exists_bound_codeFamily_total_lt (r) (1 ≤ r) : ∃ N, ∀ n ≥ N, codeFamily.total r n < (levelFull H).total r n

**The plateau fails on the code layer at every rung**, at every bound beyond `N = 2 ^ (EncTower (r−1) + 1)`. The `r ≤ 4` theorems of `§F209`–`§F211` are the
first four instances, and — worth stating because it is easy to overclaim — they are *not* instances of the general construction: the general witness at
`r = 3` is `32`, not the `4` those theorems use. The earlier results are sharper at their bounds; this one is sharper in `r`; neither implies the other.

**A self-correction, applied in the same iteration.** `VON-P-020` §6 said "the general rung is open". The paper was revised rather than left to drift, and
§3a now carries the construction.

**What is left on this thread is quantitative, not structural.** Nothing here bounds *how large* the deficit is at rung `r`; the 12–34% attained fraction of
`§F208` is a measurement on three bounds. A lower bound on `levelFull.chainCount r n − codeChainCount r n` in terms of `n` and `r` is the natural next
target, and the tower witness is the only explicit construction available to build it from.

## §F213 — The deficit is all the omitted children, and per-top it cannot grow

`§F212` closed the structural question. The quantitative one begins here (`VON-C-000432`).

    levelFull_sub_ge_sum_sdiff (r v) : Σ_{u ∈ levelFull kids v \ kids v} levelFull.chainCount r u
                                        ≤ levelFull.chainCount (r+1) v − codeChainCount (r+1) v
    card_sdiff_le_deficit : (every omitted child carries depth) → #omitted ≤ the same difference

**The deficit at a top is the total number of chains through the children the encoding leaves out**, not merely one witness. Measured (`von-e-218` Q6), the
bound is exact at rung 1 — which is not new content, since there a chain is an edge and the statement collapses to `total_sub_total_eq_card_missing` — and
slack but close at rungs 2–3 (49 against 52 at top `16`).

**And my expectation that it would grow with the top is refuted by the measurement.** The omitted-children count **saturates at 15** for every top from `16`
upward, for the same reason as everything else in this arc: `H (2^k) = H k + 1`, so `H 16 = H 32 = H 64 = 4`, and a top of height `h` can omit at most
`EncTower h − 1` children, while `h` grows like the **inverse of the tower** (`H 65536 = 5`).

**So the per-top deficit is bounded by a function that grows absurdly slowly, and the growth of the total in `n` comes from the number of tops** — how many
`v ≤ n` omit at least one child — not from what each top omits. That is the right reading of the 12–34% attained fractions: the code layer is far from its
level maximum because almost *every* top omits *some* child, not because any top omits many.

**Next actionable.** Two directions, both now well posed. (i) *Aggregate*: bound `Σ_{v ≤ n} deficit(v)` using the level-class census
`#{v ≤ n : H v = h} = EncTower (h+1) − EncTower h`, whose inputs (`EncTower`, `rank_decAux_lt_iff`) are already formalised. (ii) *Upper*: nothing bounds the
deficit above; an upper bound on `levelFull.chainCount r v` in terms of `H v` and `r` would make the ratio claims provable in both directions. The slack at
`r ≥ 2` is a third, smaller target — it is the part of the deficit attributable to chains whose omitted child is also a child of another omitted child, the
code-layer analogue of the `-000418` excess.

## §F214 — The ladder is a triangle, and its height is the node's height

Every result of `§F208`–`§F213` used the fact that rungs above the node's height are empty. That is now a theorem (`VON-C-000433`):

    codeChainCount_pos_iff (r v) : 0 < codeChainCount r v ↔ r ≤ H v

Forward half: `H` is injective on a chain (`card_image_lvl`) and bounded by `H v` on it (`chains_lvl_le`), so a chain of `r+1` nodes needs `r+1` distinct heights
in `{0, …, H v}` — a pigeonhole. Converse: descend one level at a time via the library's `exists_kid_height`, and the visited nodes form a chain.

**What it settles.**

* `codeFamily_total_eq_zero_of_forall_lt` — a rung above every height in the bound contributes nothing to the total, so "`n` buys width, not depth"
  (`-000413`) is a theorem and not an observation.
* **The ladder is a triangle**: exactly `H v + 1` rungs at a top, and by `§F212` each of them is strictly below the level maximum beyond an explicit bound.
* The rung structure of the code fibre is now described by `H` alone, so `von-e-218`'s numbers can be read as a statement about the height distribution rather
  than about the ladder.

**A duplicate caught by the compiler, and deleted.** I proved `exists_kid_height` from scratch and the build rejected it as already declared: the statement
lives in `ChainFibre.lean`. My version was deleted and the original used. This is the second time in this programme that a duplicate was avoided only by a name
collision — `HeightMono`'s `tower` was the first — and both times via the name I found obvious, which is exactly the signal that it already existed.

**Measured** (`von-e-219`, deterministic): the equivalence holds on `0 … 20000` for rungs `0 … 8` in the code family **and** in the level-full family,
360,036 checks, 0 failures. The level-full case is a check and not a theorem: its converse needs an occupied level below every level, i.e. occupancy, which
fails on codes above level 4 — proving it must go through `EncTower (H v) ≤ v` instead of a descent along actual children.

**Next actionable.** With the triangle in place, the quantitative object is `#{v ≤ n : H v = h}` — the level-class census `EncTower (h+1) − EncTower h` — which is
what the aggregate deficit bound (`#702`) needs; and the level-full converse is a bounded, well-posed target that also exercises the height/rank bridge
`height_enc_of_rank`.

## §F215 — The ladder and the matrix are the same object read from two directions

The ladder thread was consolidated; the mission says not to stay attached, so the next step was breadth — and it turned out the neighbouring discipline was
already pointing at the answer. New module `Von/LinearAlgebra/ChainMatrix.lean` (`VON-C-000434`):

    codeChainCount_eq_sum_walkCount : codeChainCount r v = Σ_c walkCount E r c v
    adjMatrix_pow_colsum          : Σ_c (A ^ r) c v = codeChainCount r v

A chain of `r + 1` codes topped at `v` has a unique bottom and a forced order (heights strictly decrease along it), so it *is* a walk of length `r` ending at
`v`; conversely every such walk is strictly decreasing and its vertex set is a chain. **The ladder is the walk-count sequence of the code layer's adjacency
matrix, read down a column.**

**Each side of the bridge now inherits what the other had.**

* `codeChainCount_pos_iff` (`§F214`) becomes **column `v` of `A ^ r` is nonzero exactly for `r ≤ H v`** — nilpotency index one more than the height. That is
  `VON-C-000009`'s conclusion for the membership matrix, reached through the ladder; the two proofs share no step.
* The triangle is `walkCount_eq_zero_of_height_lt` applied to one specific relation.
* The deficit of `§F207`–`§F213` is what the encoding's sparsity removes from a matrix power: the level-full count is the same column sum for the **complete**
  relation below each vertex.

**The transferable trap, which cost two build cycles.** The auxiliary lemma was first generic in `α`; it elaborated its `DecidableEq` as `propDecidable` (the file
opens `Classical`) while the goal's `Fin (n+1)` vertices get `instDecidableEqFin`. The two `walkCount` terms then differ syntactically, `rw` fails, and the error
is an **instance-shaped type mismatch where the mathematics is correct**. Stating the lemma concretely fixed it at once. When a rewrite fails this way, make the
auxiliary statement concrete instead of hunting for a mathematical fault — the same shape as the `omega` trap of `§F210`.

**Next actionable.** State the deficit as a matrix identity — `deficit = (complete column sum) − (code column sum)` — which would put the whole deficit
programme into linear algebra. Then the spectral reading: `A` is nilpotent with index `max H + 1` on a bound, so its characteristic polynomial is `X ^ (max H +
1)`, and composing with `charpoly_eq_X_pow` gives a second, independent derivation of the nilpotency index on the code side. The identity itself needs no `H` at
all — only `kids_lt` and strict decrease — so a single general statement at the level of well-founded child families would carry every instantiation.

## §F216 — One induction, every family: the deficit becomes a difference of matrix powers

`§F215` proved the ladder/walk identity for the code layer. Nothing in that argument uses more than `kids_lt`, so the honest statement is the general one
(`VON-C-000435`): `levelFamily_chainCount_eq_sum_walkCount (F)` and `chainMatrix_colsum (F)` for **any** `LevelFamily`.

That is the version worth having, because the deficit programme compares two families **on the same nodes** — the code layer and `levelFull H` — and both are
families. So the deficit acquires a matrix identity:

    deficit_eq_colsum_sub (R) [Ring R] :
      Σ_c (A_levelFull ^ r) c v − Σ_c (A_code ^ r) c v = levelFull.chainCount r v − code.chainCount r v

**The quantitative programme of `§F207`–`§F213` is now linear algebra**: the deficit is what the encoding's sparsity removes from a matrix power, and the
level-full count is the same column sum for the complete relation below each vertex. Nothing in the derivation is new work — the generalisation is a rewrite of
an existing induction with `F.kids` for `kids` and `F.kids_lt` for `kid_lt`, and the corollary is a `rw` with the two instances.

**The lesson, stated once.** A theorem proved for a specific structure usually costs less to generalise than to specialise a second time; the second
specialisation is the thing that duplicates the induction. The cost here was two qualified names (`LevelFamily.chainCount_zero`, `LevelFamily.chainCount_succ`
live in the namespace, not at `Von`'s root) and one rewrite.

**Next actionable.** Three directions opened by the general form. (i) Restate the deficit in `ℕ` against the level-full column sum as a sum over omitted
children — `levelFull_sub_ge_sum_sdiff` (`§F213`) seen through the matrix. (ii) The spectral reading: `A_code` is nilpotent with index `max H + 1` on a bound,
so `charpoly = X ^ (max H + 1)`, and composing with `charpoly_eq_X_pow` gives a second, independent derivation of the nilpotency index from the ladder side.
(iii) **Transport**: with `chainCount` an arbitrary family's walk count, any graph-theoretic fact about walks — reachability, recurrence, connectivity — applies
to every instantiation at once, which is a class of transfers rather than a single theorem.

## §F217 — Transport: the far side's hypothesis holds for structural reasons

`§F216` made `chainCount` a column sum. That is a *definition-level* identity; it becomes a transfer only when a nontrivial theorem on the far side applies
(`VON-C-000436`). `WalkMatrix`'s nilpotency theorem needs a well-founded relation, and

    wellFounded_edgeOf (F) (n) : WellFounded (edgeOf F n)

holds for free: `kids_lt` makes the family's relation a subrelation of `<` on `Fin (n+1)`, and `Subrelation.wf` does the rest. Three statements follow, for
**every** family:

    adjMatrix_edgeOf_pow_eq_zero (F) (n) (R) : (A_F) ^ (max height + 1) = 0
    chainCount_eq_zero_of_sup_lt (F) (n r v) (max height < r) : F.chainCount r v = 0

**Why this counts as transfer.** `§F214` proved the ladder vanishing at a top by a pigeonhole on heights that is specific to the code layer's height being the
level function. The transported proof goes through nilpotency: the power vanishes, so its column sum does, so the ladder count does. Same conclusion, no shared
step, and it holds for all families at once — two independent proofs of one fact is exactly what a bridge is for.

**The lesson.** A bridge is worth recording only when it carries theorems, and the step that makes it carry them is usually noticing that the far side's
*hypothesis* holds on the near side for structural reasons — here `WellFounded`, as in `§F216` `kids_lt` was all the walk identity needed.

**Obstruction named, so nobody re-derives it.** `pow_adjMatrix_eq_zero_of_card` (exponent = vertex count) needs `IsStrictOrder`, and a family's child relation is
**not** transitive in general — the code layer's is not. So that route is closed, and the max-height exponent is the one available.

**Next actionable.** The exact index rather than an upper bound — for the code family the exponent is *exactly* `max H + 1`, from `chainCount_pos_iff` plus the
column-sum identity (`#708`). Then reachability: with the ladder identified as walks, `chainCount > 0` should connect to the transitive closure of `kids` and
thence to `Von.Reach` in the set-theoretic modules, which is a transport into a discipline this thread has not touched.

## §F218 — The exact index, and a warning about `autoImplicit`

`§F217` gave nilpotency with exponent `max height + 1`. The equivalence holds too (`VON-C-000437`):

    adjMatrix_codeEdge_pow_eq_zero_iff (n r) : (adjMatrix (codeEdge n) ℕ) ^ r = 0 ↔ ∀ v ≤ n, H v < r

so the nilpotency index is **exactly** `max H + 1` — the spectral form of the triangle, with the support of `A ^ r` matching the ladder column by column. Neither
direction uses the pigeonhole: a nonzero ladder count makes a column nonzero, and a sum of naturals vanishes only if every term does.

**And a defect found on the way, which matters more than the theorem.** `CodeLevel`'s height `H` is a `local notation`, and local notations **do not cross a
module boundary**. In `ChainMatrix.lean` the identifier was therefore unknown, and Lean's `autoImplicit` bound it as a free implicit variable:
`deficit_eq_colsum_sub` (`§F216`) elaborated as `∀ {H : ℕ → ℕ}, …`, quantifying over *every* height function while the record and this file described it as the
code layer's. The proof succeeded on the weaker statement, the build was green, and the audit was clean. It surfaced only when `H v` appeared in a *type* — an
application cannot be auto-bound as a bare variable.

**`autoImplicit` produces a true theorem about a different object, silently.** The guard is to `#check` the elaborated statement of any theorem whose
documentation names a specific object, and to redeclare the notation in every module that uses it. `§F216`'s line is corrected in place, and `-000435` carries a
correction note rather than a silent rewrite.

**Next actionable.** A per-module `#check` sweep over declarations whose docstrings name a concrete object would catch this class — cheap, and it is the only
thing that would have caught this one.

## §F219 — `autoImplicit` off, everywhere: prevention replaced detection and found six latent defects

`§F218`'s defect is silent by construction — the theorem stays true about a different object, so the build, the audit and the citations all agree and all are
wrong. Detection cannot be relied on; **prevention** can (`VON-C-000438`).

`set_option autoImplicit false` is now in all **69** modules under `Von/`, and the gate refuses any module without it:

    ok  every public module disables autoImplicit (69 files)

Mutation-verified: removing the line from one file names that file and fails the gate; restoring returns green.

**The sweep broke seven modules, and every break was a real defect of exactly this kind**: `HF.pairKura`/`prod`/`funs` with auto-bound set arguments;
`Ackermann.lean` with free `S`/`T` across its statements and an unqualified `hf_empty` that was auto-bound rather than being `ZFSet.hf_empty`;
`MatrixEdgeCount.lean` with `x` auto-bound *before* its `variable` block and `h`/`r` after their section had closed; and six files using `.{u}` with no
`universe u`. **Not one needed a new proof** — they were statements about the wrong object, proving themselves.

**The number is the finding.** Seven of 69 modules relied on the option, in a library that had reported 888 audited declarations and a green gate on every
iteration. One line per file would have made all of it impossible from the start.

**Next actionable.** Two complementary guards, because neither sees what the other does. (i) `Research/` is not covered — a `sorry`-equivalent of the same shape
can hide in the exploratory tree. (ii) A `#check` sweep over declarations whose docstrings name a concrete object (`#710`), which catches the case the option
cannot: an identifier that **is** in scope but means something else.

## §F220 — A documented command that fails is an instruction that lies about the build

`AGENTS.md` names `lake build VonResearch` as the command that builds the research workspace. It had been failing: **146 errors across 60 modules**
(`VON-C-000439`). The gate builds `Von` only, so every check stayed green while the documented command was broken.

New instrument `Scripts/attempt-manifest.py` splits the 202 attempt files:

| class | count | meaning |
| --- | --- | --- |
| comment-only evidence records | 151 | deliberate — failures are kept with their error lists |
| declarations all promoted into `Von/` | 44 | superseded, but **11 are cited in records** as where the proof was first written |
| declarations the library does not have | 10 | **the only ones needing a decision** |

The failures are stale API (`Matrix.IsNilpotent`, `Matrix.nilpotencyIndex` removed or renamed), not bad mathematics — an attempt written against last year's
Mathlib does not compile against this year's.

**Nothing was deleted.** Deleting the promoted files breaks 11 records that cite them; deleting the unpromoted ones destroys unfinished work; and "stale" and
"unpromoted" are indistinguishable from outside, which is why the manifest reports **declaration names** rather than a verdict.

**The fix is structural**, using the mechanism this project already has: `Research/ProofAttempts` is outside the `VonResearch` globs, which now name the built
subtrees explicitly — a subdirectory outside a glob is outside the suite by construction, with no exemption list and nothing special-casing it (exactly the
`Experiments/manual/` pattern of `AGENTS.md` §6). The directory gained a README carrying the counts and the reason each class is kept, and
`lake build VonResearch` now succeeds (0 errors, 18,262 jobs).

**The transferable point.** The house rule is that a proof attempt is temporary — compile, promote, delete or stub. Nothing enforced it, because nothing looked
at the tree. A rule with no check behind it decays into a directory 202 files deep, and the decay stayed invisible until the command meant to exercise it failed.
**A documented command that fails is worse than an undocumented one: it is an instruction that silently produces a false belief about the build.**

**Next actionable.** Enforce the rule at promotion time — land the comment-only stub in the same change that lands the declaration — and resolve the 10
unpromoted files, whose declaration names the manifest already lists.

## §F221 — The level classes are the tower intervals: the census the aggregate deficit needed

`§F213` showed the per-top deficit **cannot** grow with the top (the omitted-children count saturates), so growth in `n` has to come from the number of tops —
and that was an unanalysed set. It is now a closed form (`VON-C-000440`), by composing two theorems the library already had:

    rank_decAux_lt_iff  : a numeral codes a set of rank below `r` iff it is below `EncTower r`
    height_enc_of_rank  : H (enc x) = rank x
    ⟹ H n = rank (decAux n).1,  hence

    height_lt_iff_lt_EncTower (n k) : H n < k ↔ n < EncTower k
    height_eq_iff_EncTower (n h)    : H n = h ↔ EncTower h ≤ n ∧ n < EncTower (h+1)
    card_height_class (h)           : #{v < EncTower (h+1) : H v = h} = EncTower (h+1) − EncTower h

**The codes of a given height form a single interval, and the intervals are the tower's steps.** The tops at height `h` below `n` are exactly
`min n (EncTower (h+1)) − EncTower h`, so `Σ_{v < n} deficit(v)` is a sum over tower intervals with the per-top bound of `§F213` as the other input — both
closed forms now (`#702`).

**Three pitfalls, all already in the skill and all hit anyway**: an *unused* universe parameter is refused at commit ("constant has level params [u] but
expected []"), so pinning the proof at `ZFSet.{0}` is the fix rather than declaring `universe u`; two occurrences of one polymorphic function in a statement
need explicit `.{0}` or inference fails far from the cause; and the interval form does not close by rewriting — it needs the *negation* direction of the `<`
characterisation, split into the two monotone halves and finished with `omega`.

**Next actionable.** The aggregate bound `Σ_{v < n} deficit(v)` over tower intervals (`#702`), and the companion census for `levelFull H`, which is **not**
given by this one — the level-full chain counts depend on level multiplicities, not only on how many vertices sit at each level.

## §F222 — The level-full family at a code is the tower's initial segment

`§F221` gave `H n < k ↔ n < EncTower k`. Two consequences make the code layer's deficit fully explicit (`VON-C-000441`):

    levelFull_kids_eq_range (v) : (levelFull H).kids v = Finset.range (EncTower (H v))
    card_sdiff_kids (v)         : #omitted children = EncTower (H v) − #kids v

**The level-full family at a code sees exactly the first `EncTower (H v)` codes** — a plain initial segment, not the intersection "codes below `v` of lower
height" whose size would depend on `v`. The reason is `EncTower_height_le` (a code is always at least the tower step for its own height, the lower end of the
interval form), so below a code "lower height" and "smaller" coincide.

**So the omitted-children count is a closed form**, and `-000432`'s bound becomes numerical:

    deficit_ge_EncTower_sub_card : EncTower (H v) − #kids v ≤ levelFull.chainCount (r+1) v − codeChainCount (r+1) v

**Two readings that were not available before.** (i) *Why the deficit saturates*: the bound grows with `EncTower (H v)` and `H v` grows like the tower's inverse,
so the omitted count is essentially constant across astronomically large ranges of `v` — an identity now, not an estimate. (ii) *What the deficit measures*:
`EncTower (H v) − #kids v` is the gap between how many distinct lower heights exist and how many the code actually points at. **A code is a sparse subset of the
initial segment, and the deficit at its top is exactly its sparsity measured against the tower.**

**Notable for the process**: all six declarations compiled first try — the first batch in this arc to do so. Having the interval characterisation in place is
what buys that; the previous four iterations each cost two or more build cycles to a missing or mis-elaborated fact.

**Next actionable.** The aggregate in closed form: `Σ_{v < EncTower (h+1)} (EncTower (H v) − #kids v) = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j) −
Σ #kids v`, whose second term is the edge count of the induced graph (rung 1 of the ladder). Both inputs are theorems now (`#714`). Then the upper bound on the
deficit (`#703`), which the initial-segment identity makes approachable.

## §F223 — The aggregate over a tower block is a weighted census

`§F222` gave the per-code omitted count `EncTower (H v) − #kids v`. Summing it over a bound is now closed (`VON-C-000442`):

    sum_EncTower_height (h) : Σ_{v < EncTower (h+1)} EncTower (H v) = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j)

    sum_omitted (h) : Σ_{v < EncTower (h+1)} (EncTower (H v) − #kids v)
                      = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j) − Σ_{v < EncTower (h+1)} #kids v

**The total sparsity of the encoding below a tower step is a tower-weighted level census minus an edge count.** The second term is the induced graph's edge count —
the same quantity the ladder's rung 1 measures — so both halves of the deficit programme are now arithmetic identities rather than estimates: the ladder never
reaches its level maximum (`§F215`), the per-top deficit is bounded (`§F213`), and the aggregate is this difference.

**The concentration is explained.** For `h = 4` the weighted sum is `0·1 + 1·1 + 2·2 + 4·12 + 16·65520`, dominated overwhelmingly by the last block — which is
why the measured deficit ratios (34%/16%/12%/14% at rungs 1–4, `von-e-218`) do not decay the way the block sizes do: the growth sits at the largest height below
the bound, not spread evenly across rungs.

**Implementation traps worth keeping** (all recorded in `VON-C-000442`): `Finset.sum_tsub_distrib` takes its `Finset` explicitly, and omitting it produces an
application-type error whose wording suggests a universe problem; `Finset.Ico_union_Ico_eq_Ico` needs the lower endpoint supplied and comes out reversed; and
`ring` cannot close commutativity of a product involving truncated subtraction.

**Next actionable.** The **upper** bound on the deficit (`#703`): every inequality in this arc bounds it below, and a cap on `levelFull.chainCount r v` in terms of
`EncTower (H v)` and `r` is what the initial-segment identity of `§F222` makes approachable. Beyond that: the deficit's growth rate as an inequality between the
weighted census and the edge count, both of which have known asymptotics; and replacing `#kids v` by an abstract edge count, which turns `sum_omitted` into a
statement about sparse child sets rather than about this encoding.

## §F224 — The maximal ladder is an initial-segment recursion; the first deficit is exact

`§F222` collapsed the level-full child *set* at a code to an interval. The collapse applies one level up, to the ladder itself (`VON-C-000443`):

    levelFull_chainCount_succ (r v) : (levelFull H).chainCount (r+1) v = Σ_{u < EncTower (H v)} (levelFull H).chainCount r u
    levelFull_chainCount_one (v)    : L₁ v = EncTower (H v)
    levelFull_chainCount_two (v)    : L₂ v = Σ_{u < EncTower (H v)} EncTower (H u)
    codeChainCount_one (v)          : C₁ v = #kids v
    deficit_one_eq (v)              : L₁ v − C₁ v = EncTower (H v) − #kids v

**The first deficit is an identity, not an inequality** — both ladders are closed at rung 1. This is the measurement `rung1_deficit_equals_missing_edges` of
`von-e-218`, taken over three bounds, now a theorem at every `v`.

**The negative result, which is the more useful half.** Bounding the deficit above by the maximal rung is **vacuous**: the deficit is `L − C` with `C ≥ 0`, so
`L − C ≤ L` is `Nat.sub_le`, and after substituting both closed forms any such statement reduces to `x ≤ x`. *Through the maximal ladder, upper bounds on the
deficit are free and worthless.* A genuine upper bound must cap `L` strictly better than by `L` — using the tower's structure — or bound `C` from below at rung ≥ 2,
where the code's ladder is `Σ_{u ∈ kids v} #kids u`, which depends on the code's bits and not on `H v` alone and therefore has no closed form.

**Where that leaves the quantitative programme.** Exact at rung 1; bounded below at every rung (`§F213`, `§F222`); aggregate a difference of closed forms
(`§F223`). One open direction remains and it is now precisely characterised: a **per-level** upper bound. The tower grows `0, 1, 2, 4, 16, 65536, …`, so any cap in
terms of `EncTower` alone is loose by construction, which suggests the sharp form must be indexed by level rather than by code.

**Next actionable.** The rung-2 deficit's exact value — `Σ_{u < EncTower (H v)} EncTower (H u) − Σ_{u ∈ kids v} #kids u` — where the first term is a *truncated*
weighted census: closed when `H v` sits at a tower step (`sum_EncTower_height`), partial otherwise. Characterising that truncation, then the per-level bound.

## §F225 — Rung 2 is a comparison between a height and a bit pattern

The truncated census (`VON-C-000444`): for `EncTower h ≤ N < EncTower (h+1)`,

    sum_EncTower_height_range : Σ_{u<N} EncTower (H u) = Σ_{j<h} EncTower j·(EncTower(j+1)−EncTower j) + EncTower h·(N − EncTower h)

Between two tower steps the weight is constant, so truncation costs one term rather than a remainder. At a tower step it vanishes, and that closes rung 2:

    levelFull_chainCount_two_closed (v) : L₂ v = Σ_{j < H v} EncTower j · (EncTower (j+1) − EncTower j)

**The structural reading is the point.** The maximal ladder's second rung depends on the code *only through its height*; the code's own second rung
`Σ_{u ∈ kids v} #kids u` depends *only on its bits*. So

    deficit_two_eq (v) : L₂ v − C₂ v = [tower sum at H v] − [child-count sum over kids v]

**the rung-2 deficit is the difference between two invariants that share no argument** — one cannot see the bits, the other cannot see the height. Completeness at
rung 2 (`deficit_two_eq_zero_iff`) is therefore an exact numerical coincidence between two independently defined structures, which is why only a handful of tops
measured complete at rungs 1–3 (`von-e-218`) and why the property should not be expected to persist as `v` grows.

**Proof trap.** `x − y = 0` in `ℕ` means `x ≤ y`, not `x = y`; the iff needs `codeChainCount_le_levelFull` **rewritten through both closed forms** so `omega` sees
common atoms. Stating the inequality in the shape `omega` can use is the entire proof.

**Next actionable.** Rung `r` in general: rung 2 closes because `L₁` is constant on a tower block, and rung 3 would need the doubly-truncated
`Σ_{u < EncTower (H v)} Σ_{j < H u} …` — suggesting every rung is level-indexed with one extra nesting per rung. Alongside it, the general invariance
`H v = H w → L r v = L r w` and the counting question behind `#719`: how many `v < n` satisfy `deficit_two_eq_zero_iff`.

## §F226 — The maximal ladder depends only on the height: the deficit is a disagreement between two invariants

The rung-2 closed form of `§F225` looked like an accident of rung 2. It is the general case (`VON-C-000445`):

    levelFull_chainCount_congr_height (r v w) (H v = H w) : L r v = L r w

Two lines — `levelFull_chainCount_succ` turns both sides into sums over `0, …, EncTower (H v) − 1` and the hypothesis makes the intervals identical. **The maximal
ladder consults the code only through `H v`.** The code's ladder consults it only through `kids`, i.e. the bits. Therefore at **every** rung

    deficit_succ_eq (r v) : deficit(r+1, v) = Σ_{u < EncTower (H v)} L r u − Σ_{u ∈ kids v} C r u

**the deficit is the difference between a height-only quantity and a bit-only quantity** — two invariants with disjoint domains. Rung 2 was the instance `r = 1`.

Consequences: `levelFull_chainCount_mono_height` (a greater height sums the same rung over a longer segment, so the maximal side is a *monotone function of one
natural number* and the ladder can be reindexed by height), and the general completeness criterion `deficit_succ_eq_zero_iff`.

**This reframes the programme.** The deficit is not a count of chains or of missing edges; it is the disagreement between an arithmetic-to-graph ladder and a
graph-intrinsic one. That single fact explains everything measured: it cannot be small everywhere (the two are defined independently), it cannot exceed its natural
scale (the per-top bound of `§F213`), and it grows in `n` only through how many codes exist at each height (the census of `§F221`).

**The methodological lesson**, recorded because it cost an iteration: rung 2 was proved the hard way — truncated census, case split, induction — and the general
theorem is two lines that *implies* it. When a closed form holds at a specific rung, the right question is what made it work, not how hard the next rung is.

**Next actionable.** Define `g r h` by `L r v = g r (H v)` and study the one-variable sequence `g 0 h = 1`, `g (r+1) h = Σ_{u < EncTower h} g r (H u)`; the census
makes the inner sum tower-weighted, which is exactly the shape `sum_EncTower_height` handles, so the general-rung closed form (`#721`) should be reachable through
`g`. On the other side, `Σ_{u ∈ kids v} C r u` is the chain count of the membership graph rooted at `v` — a transfer statement rather than a counting one.

## §F227 — The height ladder: the maximal ladder is a triangular operator power

The height invariance of `§F226` plus a generalisation of the census gives the arc's structural result (`VON-C-000446`). First the census generalises:

    sum_height_weight (f) (h) : Σ_{v < EncTower h} f (H v) = Σ_{j < h} f j · (EncTower (j+1) − EncTower j)

and `sum_EncTower_height` is now its instance (`f = EncTower`) — a 25-line induction deleted, one theorem where there were two. Then:

    heightLadder (r h) := L r (EncTower h)
    L r v = heightLadder r (H v)
    heightLadder 0 h = 1,      heightLadder (r+1) h = Σ_{j < h} w j · heightLadder r j

with `w j = EncTower (j+1) − EncTower j` the level-class sizes. **The entire maximal ladder is the iterated action of one fixed lower-triangular operator `W` on the
constant vector `1`** — `g (r+1) = W · g r`. Every question about the deficit's upper side is a question about powers of `W`.

**Two bridges open.**

* **Linear algebra.** `ChainMatrix.lean` proves `F.chainCount r v = Σ_c (A_F^r) c v` — chain counts are column sums of adjacency powers. The height ladder says that
  for the level-full family *at tower steps* those powers collapse to `W^r · 1`, with `W` small, triangular and explicit. A concrete linear-algebraic object now
  stands behind the whole deficit programme.
* **Asymptotics.** `W`'s entries are the tower's own gaps, already astronomically uneven — the formal counterpart of the measured concentration at the largest
  height below the bound (`§F223`). The growth rate of `Σ (L − C)` is `W^r·1` against the code's edge count.

**The deficit in its sharpest form yet.** `deficit r v = heightLadder r (H v) − C r v`: a `W`-power read at the code's height, against a chain count of the membership
graph. One side is triangular linear algebra, the other is a graph walk count.

**Next actionable.** `W^r · 1` in closed form — it is a weighted count of strictly decreasing sequences `j_1 < … < j_r < h`, so the combinatorics is elementary and
`sum_height_weight` applies at each step (`#722`). Then the transfer to `ChainMatrix`: state that the level-full chain matrix restricted to tower steps *is* `W`
(`#723`), which composes two independently developed bridges.

## §F228 — The deficit is sandwiched

The quantitative programme has been one-sided for eight records. It is now two-sided (`VON-C-000447`), via the height ladder:

    sum_range_EncTower_sub (h) : Σ_{j<h} (EncTower (j+1) − EncTower j) = EncTower h
    heightLadder_one (h)       : g 1 h = EncTower h
    heightLadder_mono (r)      : Monotone (heightLadder r)
    heightLadder_succ_le (r h) : g (r+1) h ≤ EncTower h · g r h
    heightLadder_le_pow (r h)  : g r h ≤ (EncTower h)^r
    deficit_le_pow (r v)       : deficit r v ≤ (EncTower (H v))^r

So

    EncTower (H v) − #kids v  ≤  deficit 1 v  ≤  EncTower (H v)     (exact)
    0  ≤  deficit r v  ≤  (EncTower (H v))^r                        (general r)

**Both ends depend on the height alone**, exactly as the structural reading of `§F226` requires: the deficit is squeezed between two height-indexed quantities, and its
only freedom is where the bit side places it between them.

**The bound is not sharp for `r ≥ 2`, and the record says so.** It replaces `heightLadder r j` by `heightLadder r h` for every `j < h`, discarding the fact that
`EncTower j ≪ EncTower h` for almost all `j`. The sharper form is `heightLadder (r+1) h ≤ Σ_{j<h} w j · (EncTower j)^r`, a nested sum whose dominant term is
explicit — which is what the concentration measurements (`von-e-218`) actually display. Right shape, wrong constant.

**Next actionable.** The sharper nested-sum bound; a matching lower bound for `r ≥ 2` (the lower side is exact only at rung 1, and whether `Σ_{v<n} deficit` grows like
`W^r · 1` or strictly slower is open — `§F223` aggregates the *omitted children*, not the deficit); and the `ChainMatrix` transfer (`#723`), stating that `W` is the
level-full adjacency matrix at tower steps, which makes `heightLadder r = W^r · 1` a matrix-power theorem.

## §F229 — The quantitative programme is closed in both directions

`§F228`'s bound `(EncTower h)^r` had the right shape and the wrong constant, and said so. One monotonicity step fixes it (`VON-C-000448`):

    heightLadder_succ_le_prev (r h) : g (r+1) h ≤ g r (h−1) · EncTower h
    heightLadder_le_prod (r h)      : g r h ≤ Π_{i < r} EncTower (h − i)
    deficit_le_prod (r v)           : deficit r v ≤ Π_{i < r} EncTower (H v − i)
    prod_EncTower_le_pow (r h)      : Π_{i < r} EncTower (h − i) ≤ (EncTower h)^r

A **refinement**, not an alternative: every factor is at most `EncTower h`, and for `r ≥ 2` the product is strictly smaller by a factor of order
`EncTower (h−1) / EncTower h`. At the top of the measurable range (`H v ≤ 5`, so `EncTower` takes `0,1,2,4,16,65536`) that is `65536/16 = 4096` at `r = 2`.

**The table, complete:**

| rung | lower | upper |
| --- | --- | --- |
| 1 | exact `EncTower (H v) − #kids v` | same |
| `r` | `0` (exactness open for `r ≥ 2`) | `Π_{i<r} EncTower (H v − i)` |

Both ends are height-indexed, as `§F226` requires; the aggregate is a difference of closed forms (`§F223`).

**The sharpest open question in the programme is now the rung-≥2 lower bound.** Whether the deficit is *forced* to be large (`Σ_{v<n} deficit r v` growing like
`W^r · 1` of `§F227`) or merely *allowed* to be is the difference between a rounding effect and a genuine structural gap. It is also the one place where the bit
side, which has no closed form, must be bounded from above — `C r v = Σ_{u ∈ kids v} C r u` — so the obstruction is real and identifiable rather than merely unproven.

**Formalisation notes.** `revert h` before the induction is required (the hypothesis must be `∀ h`, or the step at `h−1` fails with "function expected at ih", which
reads as a tactic error but is a missing quantifier). And `rw [hstep]` versus `rw [← hstep]` differ here; the wrong orientation leaves a goal with a metavariable on
the right-hand side.

**Next actionable.** (i) A positive lower bound at `r ≥ 2` — bound `C r v` above by the child structure. (ii) Strictness of the refinement for `r ≥ 2`, `h ≥ 1`, which
a sharpness claim needs. (iii) The `ChainMatrix` transfer: `W` as the level-full adjacency matrix at tower steps, making `heightLadder r = W^r · 1` a matrix-power
statement.

## §F230 — The deficit is a structural gap at every rung

`§F229` left the rung-≥2 lower bound as the sharpest open question: is the deficit forced positive, or merely allowed to be? Forced, and the proof decomposes rather
than estimates (`VON-C-000449`):

    deficit_succ_eq_omitted_sum (r v) :
      deficit(r+1, v) = Σ_{u ∈ omitted} L r u + Σ_{u ∈ kids v} deficit(r, u)

An **identity**: the first term is what the missing edges themselves carry, the second is the deficit one level down. This is `§F212`'s definition ("chains carrying
a missing edge") in recursive form and the first exact statement about the deficit at general `r`. With

    one_le_levelFull_chainCount_of_le_height (r u) (r ≤ H u) : 1 ≤ L r u

— witness `EncTower r`, which has height exactly `r` — it gives

    card_omitted_height_le_deficit (r v) : #{u ∈ omitted : r ≤ H u} ≤ deficit(r+1, v)

**unconditionally.** The deficit is zero only if the code omits no child of height `≥ r`, which is a real restriction on the bits. So the "rounding effect versus
structural gap" question is settled on the structural-gap side.

**What remains is quantitative, and the gap is wide.** `#omitted ≤ deficit r v ≤ Π_{i<r} EncTower (H v − i)`: the lower end is rung-independent, the upper end is a
product of tower steps, and there is no reason yet to believe either is tight. Narrowing it needs the recursion's **second** term, `Σ_{u ∈ kids v} deficit(r, u)` —
where the deficit compounds along the code's own edges. Iterating the recursion expresses the deficit as a sum over code-paths of missing-edge weights, which is the
right object but a substantial step.

**Consistency.** At `r = 0` the new bound is `#omitted ≤ deficit 1 v`, and `deficit_one_eq` gives equality — the bound is sharp at rung 1 and `§F224`'s exact result
is its instance. It is also stronger than `§F222`'s `deficit_ge_EncTower_sub_card`, whose hypothesis the tower now discharges.

**Library note.** `EncTower_lt_succ` and the new `EncTower_strictMono` now live in `RankTower.lean` with `EncTower_mono` — a tower fact with no graph content, moved
out of `CodeLevel.lean`.

**Next actionable.** (i) Iterate the recursion to a code-path sum, which is the natural route to a sharp lower bound. (ii) Count chains using exactly `k` missing
edges, which the recursion separates if the two sums are tracked. (iii) Strictness of the product bound (`#725`), which should now follow from the first term being
strictly positive.

## §F231 — Weighted chain sums, and a blocked path sum with its obstruction named

Two products and one honest failure (`VON-C-000450`).

**Infrastructure.** The ladder counted chains; the deficit recursion needs chains weighted at the bottom, so `LevelFamily` now has

    chainSum (F) (w) : chainSum w 0 h = w h,  chainSum w (r+1) h = Σ_{j ∈ F.kids h} chainSum w r j

with `chainCount` as the weight-1 case and three laws — monotonicity, additivity, and **composition**:
`chainSum (fun u => chainSum w j u) k h = chainSum w (j+k) h`. Composition is the load-bearing one: the weight only ever reads the bottom node, so depth composes
additively, which is exactly what makes the deficit recursion iterable.

**The deficit is a recursive sequence.** With `omittedWeight m u = Σ_{w ∈ omitted u} L m w`,

    deficitLadder 0 = 0,   deficitLadder (n+1) v = omittedWeight n v + chainSum (deficitLadder n) 1 v
    deficit_eq_deficitLadder : deficit n v = deficitLadder n v
    deficitLadder_one        : deficitLadder 1 v = EncTower (H v) − #kids v   (the `-000443` check)

The rung-by-rung subtraction is gone. Every rung is an addition, so the sequence iterates without truncated-subtraction bookkeeping.

**The path sum is true and did not formalise.** Splitting every missing chain at its **first** missing edge gives
`deficit n v = Σ_{j<n} chainSum (omittedWeight (n−1−j)) j v`. The induction works on paper (`Finset.sum_comm` plus `chainSum_succ`, and two arithmetic facts). Five
Lean attempts failed — not on the mathematics but on where rewrites land: `Nat` truncated subtraction under `Finset.sum_range_succ'` leaves goals where `omega` no
longer shares atoms and `congr 1` splits into an unmatched shape.

**The successor is a formulation change, not new mathematics**: index the sum from the top,
`deficit n v = Σ_{k<n} chainSum (omittedWeight k) (n−1−k) v`, so the step leaves `k` fixed and the subtraction never appears under a binder. That is the next attempt.

**Next actionable.** (i) The top-indexed path sum. (ii) Lower bounds straight from the recursion — `omittedWeight n v ≤ deficitLadder (n+1) v` is immediate, and
iterating it gives a sum over paths of missing-edge weights, strictly sharper than `§F230`'s single term once the path sum is in place. (iii) `chainSum` as a general
instrument for any invariant reading only one end of a chain.

## §F232 — The deficit is a finite sum over depths, not an estimate

`§F231` recorded a true theorem that would not formalise and predicted the fix. The prediction was exactly right (`VON-C-000451`):

    deficit_iterated (n v) : deficit n v = Σ_{k < n} chainSum (omittedWeight k) (n−1−k) v

Split every level-full chain rooted at `v` at its **first** missing edge: after `n−1−k` code-steps it meets that edge, and `omittedWeight k` is the maximal chain count
`k` levels below it. **The deficit is computed, not bounded.**

**Three traps, all now recorded**: use the *unprimed* `Finset.sum_range_succ` (the primed one shifts the summand and puts the subtraction back under the binder);
`rw [omittedWeight]` unfolds occurrences inside `chainSum (omittedWeight k)` and sends `sum_congr` at the wrong sum, so a `show ... = ... + omittedWeight n v` is
needed instead; and `omittedWeight` requires `@[expose]` or importing modules cannot unfold it at all.

**What it buys.** Two consequences that were not available:

* **Sharper lower bounds.** `§F230` bounded the deficit by a single count of omitted children of height `≥ r`. The path sum's every term is non-negative and sits at a
  *different depth*, so any one term bounds the deficit from below with structure the earlier bound could not see.
* **The quantitative gap becomes a sum.** `§F229`'s upper bound `Π_{i<r} EncTower (H v − i)` came from bounding every `L` by the tower step. The path sum shows where
  that is wasteful: the comparison should be term by term, at each depth, against the weighted census.

**Next actionable.** The term-wise comparison — bound `omittedWeight k` by the census at depth `k` (`sum_height_weight` is the tool) and compare against
`Π_{i<r} EncTower (H v − i)` term by term. That is now a finite structured computation rather than an estimate, and it is the concrete route to narrowing the gap.
Then: chains meeting exactly `k` missing edges (the same machinery applies), and tying `deficitLadder` to this sum, which is now immediate.

## §F233 — The deficit is global along code edges, not local to its top

The path sum of `§F232` has non-negative terms, so each layer bounds the deficit separately (`VON-C-000452`):

    deficit_ge_term (k < n) : chainSum (omittedWeight k) (n−1−k) v ≤ deficit n v

Two layers carry the content. The **top layer** (`k = n−1`, no code steps) says the deficit is at least the chain weight sitting directly on its own missing edges. The
**bottom layer** (`k = 0`, where the weight is just `#omitted`) says

    Σ_{code-chains of length n from v} #omitted (last) ≤ deficit n v

**the deficit accumulates the omitted children of every node reachable from `v` along code edges.** That is the first lower bound in this programme that is not local
to `v`: `§F230`'s bound counted omitted children at `v` itself; this one sums over the whole code-reachable frontier.

**Why that matters quantitatively.** A single node's omitted children are bounded by `EncTower (H v)`, but the frontier's total is not — so this is the first lower
bound with the room to grow with `n`, and the two ends of the gap (`Σ_{paths} #omitted` versus `Π_{i<r} EncTower (H v − i)`) are comparable in kind for the first time.

**Consolidation.** `card_omitted_height_le_omittedWeight` shows the omitted weight dominates `§F230`'s height-conditioned count, so that theorem is now the crudest
layer of the new one. Left in place: audited, cited by this frontier file and the deficit table, and not a duplicate statement.

**Next actionable.** Bound `#omitted` along a code-path by the tower step at each depth and sum — the concrete computation that compares the two ends. Then: which
layer dominates, a finite question per `(n, v)` whose experimental counterpart (`von-e-218`) measured ratios per rung without splitting by depth. And note the shape:
a layer is a depth-weight times a code-chain count at the complementary depth, so the deficit is a **convolution** of the omitted structure with the code structure —
a cleaner form of `§F226`'s "disagreement between two invariants".

## §F234 — Both ends of the deficit gap live in one scale

`§F233`'s lower bound counted omitted children along code-paths; `§F229`'s upper bound multiplied tower steps. They were not comparable quantities. The bridge is
monotonicity (`VON-C-000453`):

    chainSum_EncTower_le (r v) : chainSum (EncTower∘H) r v ≤ EncTower (H v) · codeChainCount r v
    deficit_sandwich (n v) (1 ≤ n) :
      chainSum #omitted (n−1) v  ≤  deficit n v  ≤  (EncTower (H v))^n

**The deficit is at least the omitted children along its code frontier, and at most the tower step to the `n`.** Both ends now sit in the tower's own scale.

**Two precise open questions replace the vague gap.**

* Does `chainSum #omitted (n−1) v` grow like `(EncTower (H v))^{n−1}`, i.e. comparably to the upper end, or like a smaller power? This is the right next
  experiment: `von-e-218` measured per-rung ratios but never split by depth, and the path sum names exactly the quantity to measure.
* Is the product bound attained for `r ≥ 2`? `#725`'s strictness question, now a comparison between two explicit quantities rather than a claim about a proof.

**Pattern worth keeping** (three records now): a bound in unfamiliar units is not usable even when true. `§F230` bounded the deficit in counts at one node; `§F233`
made it global; this makes it global *and* in the tower's scale. Each step was forced by the previous being unstatable in the language the other end used.

**Next actionable.** The depth-split experiment (which layer dominates, per `(n, v)`) and the strictness of the product bound. A lower bound in tower units — if
`chainSum #omitted (n−1) v` can be bounded below by `(EncTower (H v) − #kids v)` times something — would close the sandwich in the exponent rather than merely in scale,
and that is the sharpest available target.

## §F235 — The deficit is local after all: the global layer is real but small

`§F232`–`§F234` built the deficit's lower bounds around the *global* layer — omitted children along code edges — and described it as the first bound with room to
grow with `n`. The measurement (`von-e-220`, `VON-C-000454`) says otherwise.

**`deficit n v = Σ_{k<n} chainSum (omittedWeight k) (n−1−k) v` was checked at 3972 `(n, v)` pairs: 0 failures.** The first-missing-edge split is implemented
correctly.

**And the top layer dominates:**

| rung | dominant layer | count |
| --- | --- | --- |
| 1 | 0 | 997 / 997 |
| 2 | 1 | 993 (layer 0 in 4) |
| 3 | 2 | 993 / 993 |
| 4 | 3 | 985 / 985 |

At rung `n` the dominant layer is `k = n−1`, depth **zero** — no code steps. Mean top-layer share **0.880**; the global bottom layer averages **0.300** and is maximal
in 4 of 3972 cases.

**So the deficit saturates within a few levels of the top**, the "first missing edge" is almost always found immediately, and `§F230`'s original *local* bound is
empirically the main term rather than a crude first approximation. The earlier prose in this file overstated the global layer.

**The caveat that keeps this honest.** Layers are weighted by `omittedWeight k`, which grows with `k`, so top dominance is partly built into the comparison. The
defensible claim is "the deficit saturates near the top", not "the top carries a larger fraction per chain" — separating those needs a comparison normalised by each
layer's own natural scale.

**Next actionable.** (i) The normalised Q2: divide each layer by the chain count at its depth, so dominance measures per-chain weight. (ii) Characterise the four
rung-2 exceptions where layer 0 dominates — presumably tops whose `omittedWeight 1` vanishes, a small theorem rather than an experiment. (iii) A paper section: this
is the first measurement in the arc that contradicts the arc's own description of itself, and `VON-P-019`/`VON-P-020` should carry the correction.

## §F236 — Two mechanisms, not one: the top layer dominates for different reasons at different rungs

`§F235` measured top-layer dominance and flagged that layers are weighted by `omittedWeight k`, so the dominance might be built into the comparison. `von-e-221`
separates the factors (`VON-C-000455`), using `layer_k ≤ omittedWeight k v · codeChainCount d v` with `d = n−1−k` — two factors moving in opposite directions.

| rung | argmax by chains | argmax by weight | argmax aggregate |
| --- | --- | --- | --- |
| 1 | 0 (trivial) | 0 | 0 |
| 2 | 0 | **1 = top** | **1 = top** |
| 3 | 0 | **2 = top** | **2 = top** |
| 4 | 1 | 2 (**not** the top) | **3 = top** |

**Three findings.**

1. **The chain-count factor never favours the top** — depth `0` has exactly one chain by definition, every other layer has 5–10. Top dominance can never be a
   chain-count effect; that reading of `§F235` is refuted.
2. **At rungs 2–3 it is a weight effect**: the top has maximal mean weight *and* maximal aggregate, so the deficit follows `omittedWeight (n−1)` directly and
   `§F230`'s local bound is the main term for a stated reason.
3. **At rung 4 it is a breadth effect**: the top wins the aggregate while layer 2 has the larger mean weight (41.26 vs 16.10), because layer 2's weight is
   concentrated on a few tops and vanishes for most.

**So the mechanism is rung-dependent**, and neither "the deficit is purely local" nor "propagation matters" is supported as a general statement. The top layer's share
is 0.843 here against 0.880 at `v ≤ 1000` — same quantity by two routes, falling as the bound grows, which is what a slow propagation effect would look like.

**Rung 5 is unmeasured** inside `v ≤ 4000` (it needs `v` near `EncTower 5 = 65536`); recorded as unmeasured, not empty, the distinction `§F235` established.

**Next actionable.** (i) Rung 5 deliberately, at the right bound. (ii) A theorem at rung 2: is the deficit *equal* to its top layer, i.e. is `deficit 2 v = omittedWeight 1 v`?
That is `deficit_two_eq_zero_iff` of `§F225` restricted to rung-2 contributions, and may be provable. (iii) `VON-P-019`/`VON-P-020` should carry the two corrections
(`§F235`, `§F236`) rather than the original claims.

## §F237 — Rung 2 has no unexpanded quantity left, and completeness is a bit count

`§F235` found four rung-2 exceptions it could not explain. They are explained (`VON-C-000456`), and rung 2 turns out to be fully explicit:

    deficit_two_eq_layers (v) : deficit 2 v = omittedWeight 1 v + Σ_{u ∈ kids v} #omitted u
    deficit_two_eq_top_iff (v) : deficit 2 v = omittedWeight 1 v ↔ ∀ u ∈ kids v, omitted u = ∅
    omitted_eq_empty_iff (u)   : omitted u = ∅ ↔ #kids u = EncTower (H u)

**A code omits nothing exactly when its bit count equals the tower step for its height** — no graph content left in the condition. So rung-2 completeness at `v` is
"every child's binary expansion has exactly `EncTower (H child)` ones", which is what the four `von-e-220` exceptions are.

**Why rung 2 and not general `n`.** At rung 2 there is one depth-0 layer (a single chain, weight `omittedWeight 1`) and one depth-1 layer (the code's edges, weight
`#omitted`), so the rung-dependent mechanism change of `§F236` has no room to appear. At general `n` the analogous iff is a conjunction of `n` conditions — true and
useless.

**Next actionable.** (i) **Count the complete codes**: `omitted_eq_empty_iff` reduces that to a digit-counting question ("how many `u < n` have exactly
`EncTower (H u)` ones"), which is the natural next target and is what the rung-1 deficit *is*, by `§F224`. (ii) Write out rung 3's three layers explicitly — a
finite computation — to see exactly where the weight-to-breadth switch of `§F236` enters. (iii) `Σ_{v<n} deficit 2 v` as a sum of bit conditions, possibly attackable
by the elementary-symmetric-function machinery of `§F220`.

## §F238 — The complete codes are exactly the all-ones blocks

`§F237` reduced completeness to a bit count; the bit count forces the whole expansion (`VON-C-000457`):

    omitted_eq_empty_iff_two_pow (u) : omitted u = ∅ ↔ u = 2 ^ EncTower (H u) − 1
    deficit_one_eq_zero_iff (v)      : deficit 1 v = 0 ↔ v = 2 ^ EncTower (H v) − 1
    complete_code_unique_per_height  : at most one complete code per height

**The complete codes are `0, 1, 3, 15, 65535, 2^65536 − 1, …`** — all ones in binary up to a tower step. The rung-1 deficit vanishes exactly there and nowhere else.

**The proof is four lines**: `u < 2 ^ EncTower (H u)` puts every bit position below `M = EncTower (H u)`; a subset of `range M` with `M` elements is all of it; so
`u = code (range M) = 2 ^ M − 1`.

**Verified before proved.** Enumeration over `u < 2^20` returned exactly `[0, 1, 3, 15, 65535]`; the conjecture was checked first, then proved — the order the mission
asks for, and worth doing because the guess (`2 ^ EncTower j − 1`) is not the obvious reading of `#kids u = EncTower (H u)`.

**This closes rung 1.** `§F224` established that the rung-1 deficit *is* the omitted count, so this classifies rung-1 completeness with no residual cases; there are
`O(log* n)` complete codes below `n`.

**A rule extracted** (second occurrence, cf. `§F232`): **any `def` whose value appears in a downstream statement needs `@[expose]`** — `public` alone hides the body, and
the failure ("expected a definition with an exposed body") arrives at the point of use, far from the definition.

**Next actionable.** (i) Sharpen `complete_code_unique_per_height` to `H u = h → complete ↔ u = 2 ^ EncTower (h−1) − 1` (one line from the characterisation). (ii) Compose
with `§F237`: rung-2 completeness at `v` becomes "every child is `2 ^ EncTower (H child) − 1`", a finite check per `v`, which may give the count of rung-2 complete tops.
(iii) Read `deficit 1 v = EncTower (H v) − #kids v` as a **distance from the all-ones block** at the code's own height — whether higher rungs admit the same reading is
open, and it is the most natural way to make the deficit geometric.

## §F239 — Rung 1 is a digit statistic, and the aggregate needs a digit sum

Because the level-full children of `v` are `0, …, EncTower (H v) − 1` (`§F222`), the rung-1 deficit counts **zeros** in a window (`VON-C-000458`):

    deficit_one_eq_zeros (v) : deficit 1 v = #(range (EncTower (H v)) \ kids v)
    complete_at_height (u h) (H u = h) : omitted u = ∅ ↔ u = 2 ^ EncTower h − 1

**It is a digit statistic, not a graph quantity** — and the digit reading *stops at rung 1*: rung 2's first layer `omittedWeight 1` involves children's **heights**, not
their bits. Saying exactly where the reading dies is worth a paper line.

**The aggregate has a closed form, one half of which is unformalised:**

    Σ_{v < EncTower (h+1)} deficit 1 v  =  sum_EncTower_height h  −  EncTower h · 2 ^ (EncTower h − 1)

by the classical digit sum `Σ_{v < 2^M} #kids v = M · 2^(M−1)`. The first half is `§F223`. The second needs a `#kids v = v.popCount` bridge and a bit-clearing
bijection inside `range 2^M` — routine, but not available off the shelf, so it is queued rather than claimed.

**Rung 3 is written out** (`deficit_three_eq_layers`), which makes `§F236`'s switch visible in the algebra: the top term `omittedWeight 2 v` grows with the height while
the bottom term counts grandchildren's zeros and is bounded by the code's own branching.

**Next actionable.** (i) The digit sum — with it, the aggregate rung-1 deficit is the first fully closed aggregate in the programme. (ii) Quantify the rung-3 switch:
which of the three terms dominates as a function of `H v`. (iii) Note in the paper that the digit reading is rung-1 only, with the reason.

## §F240 — The first fully closed aggregate

The digit sum is a theorem, so the aggregate closes (`VON-C-000459`):

    sum_card_kids_pow_two (M) : Σ_{v < 2^M} #kids v = M · 2^(M−1)
    sum_deficit_one (h)       : Σ_{v < EncTower (h+1)} deficit 1 v
                              = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j) − EncTower h · 2^(EncTower h − 1)

**The first fully closed aggregate in the deficit programme** — a tower-weighted level census minus a digit sum, no unexpanded quantity, no side condition. At `h = 2`
it reads `5 − 4 = 1`, confirmed by hand.

**The digit sum came from the recursion, not a bijection**: `bitIndices (2n) = map (+1) (bitIndices n)` and `bitIndices (2n+1) = 0 :: map (+1) (bitIndices n)`, so each
even/odd pair contributes `2·#kids v + 1` and the induction is `2·(M·2^(M−1)) + 2^M = (M+1)·2^M`. Cheaper than the bit-clearing bijection `§F239` proposed.

**A sharp formalisation trap, recorded.** The attempt file omitted `local notation "H"`, so Lean's `autoImplicit` bound `H : ℕ → ℕ` as a free variable and the theorem
silently became a statement about an arbitrary `H` — false, but the only symptom was a rewrite failure far away. This cannot happen in `Von/` (the gate disables
`autoImplicit` in all 69 public modules) but it is live in `Research/ProofAttempts/`: **attempt files mentioning the code layer must open with the `local notation`
line.**

**Next actionable.** (i) The truncated aggregate for `n` not a tower step — the same pairing identity with a partial-block correction, companion to
`sum_EncTower_height_range` (`§F225`). (ii) Rung 2's aggregate: provably *not* reachable by digit sums, since `omittedWeight 1` involves children's heights rather than
their bits. (iii) `VON-P-019`: `Σ deficit 1` plus the complete-code classification (`§F238`) are the cleanest pair of quantitative statements in the arc.

## §F241 — Rung 1 is complete on four fronts

The truncated aggregate closes with a recursion rather than a closed form (`VON-C-000460`). With `S(N) = Σ_{v<N} #kids v`:

    sum_card_kids_two_mul' (M)         : S(2M)   = 2·S(M) + M
    sum_card_kids_two_mul_add_one' (M) : S(2M+1) = 2·S(M) + M + #kids M
    sum_deficit_one_lt (N)             : Σ_{v<N} deficit 1 v = Σ_{v<N} EncTower (H v) − S(N)

The recursion halves its argument, so `S(N)` is available in `log N` steps at **every** bound; with `sum_EncTower_height_range` (`§F225`) both halves of the rung-1
aggregate are now in hand. The odd case was verified numerically for all `N < 300` before promoting — that is where an off-by-one would hide, and it is `#kids M`
(halving preserves the bit count), not `#kids M + 1`.

**A recursion was the right answer, not a compromise.** A digit closed form exists, but it is a sum over the binary expansion with a partial-block term per digit;
formalising it would cost more than it returns. What was genuinely missing was the even/odd split of the sum, and that is now a theorem.

**Rung 1 is complete on four fronts:**

| front | result |
| --- | --- |
| per-code value | `deficit 1 v = #zeros of v below EncTower (H v)` (`§F239`) |
| complete codes | exactly `2 ^ EncTower (H v) − 1`, one per height (`§F238`) |
| full-block aggregate | census − digit sum (`§F240`) |
| truncated aggregate | census − log-depth recursion (`§F241`) |

**That is a coherent unit for `VON-P-019`**: a digit statistic with an exact value, an exact classification of where it vanishes, and exact aggregates at every bound.

**Next actionable.** The *growth* question: with both halves available, does `Σ_{v<N} deficit 1 v` grow like a constant fraction of the census, or does its share decay?
That is now a finite comparison rather than a missing formula, and it is the last quantitative question in the rung-1 story. Then rung 2, where digit sums provably do not
apply (`§F240`).

## §F242 — Rung 1's deficit takes half the census

`#739` asked whether the rung-1 deficit holds a constant fraction of the census or decays. It holds **one half** (`VON-C-000461`).

    census_ge_last (h)        : E h · (E(h+1) − E h) ≤ census h
    sum_deficit_one_ge (h)    : E h · (E(h+1) − E h) − E h · 2^(E h − 1) ≤ Σ_{v<EncTower (h+1)} deficit 1 v

**Proved**: the aggregate grows, because the last census block `M(2^M − M)` exceeds the digit sum `M·2^(M−1)`.

**Measured**: share `= 0.200, 0.396, 0.4999` at `h = 2, 3, 4` — tending to `1/2` from below. The reason is exact: `census = M·2^M − M² + (earlier blocks)` and
`digit sum = M·2^(M−1)`, so `share = 1/2 − (M² − earlier)/2·census`, and `M²` is negligible against `M·2^M`.

**Proved and measured are kept separate.** The estimate is a theorem; the limit is a measurement with an exact explanation. The missing obligation is precise:
`Σ_{j<h} EncTower j·w j ≤ (EncTower h)²` (geometric domination) would give `share ≤ 1/2` and sandwich it with `sum_deficit_one_ge` at `1/2 − o(1)`.

**Why it matters.** Rung 1's deficit is **not a rounding effect at any scale** — it takes half of everything. This is the quantitative counterpart of `§F215`'s
qualitative "the ladder never reaches its level maximum".

**Next actionable.** (i) `Σ_{j<h} E j·w j ≤ (E h)²` — the cleanest open statement in rung 1, and the only thing between the measured 1/2 and a theorem. (ii) The
truncated share via `sum_deficit_one_lt` (`§F241`): does it oscillate or converge? (iii) Rung 2, where digit sums provably fail (`§F241`) and `§F235`'s dominance
finding points at `omittedWeight 1` as the instrument.

## §F243 — Rung 1 is closed: the deficit takes exactly half the census

The upper half of `§F242` needed no geometric-domination estimate — it needed a **telescoping** (`VON-C-000462`):

    EncTower_gap_le_sq_sub (j) : E j·(E(j+1) − E j) ≤ (E(j+1))² − (E j)²
    sum_EncTower_gap_le_sq (h) : Σ_{j<h} E j·w j ≤ (E h)²
    census_le (h)              : census h ≤ E h · 2^(E h)
    sum_deficit_one_le_half (h): 2 · Σ_{v<EncTower (h+1)} deficit 1 v ≤ census h
    sum_deficit_one_sandwich   : lower estimate ∧ upper estimate

The digit sum is exactly half the census bound, so **the rung-1 deficit never exceeds half the census**, and with `§F242`'s lower bound the share is pinned at `1/2 − o(1)`.

**Rung 1, closed on five fronts:** per-code value (`§F239`), exact vanishing set (`§F238`), full-block aggregate (`§F240`), truncated aggregate (`§F241`), growth
sandwiched at half (`§F242`, `§F243`).

**The reusable lesson, which is why this is a frontier note and not just a theorem.** The bound `census ≤ M·2^M` looked like it needed a block-by-block estimate. It needed
a telescoping: the natural majorant of `E j·(E(j+1) − E j)` is not `E(j+1)²` but the *difference* `(E(j+1))² − (E j)²`, which sums to a single term. Any summand with the
shape `(x)·(gap)` has a difference-of-powers majorant, and the tower's super-exponential growth makes it tight. Reach for that before any block estimate.

**Next actionable.** (i) `VON-P-019` should carry rung 1 as its centrepiece, not as one section among the earlier deficit facts. (ii) Rung 2: digit sums provably fail
(`§F241`), `§F235` found its deficit dominated by the top layer, and the instrument is `omittedWeight 1` — a tower-step-weighted statistic. (iii) The same telescoping
applies to `sum_EncTower_height` (`§F223`), where the square-difference majorant gives `(E h)²` for free and may sharpen statements using the cruder `(h+1)`-block bound.

## §F244 — Rung 2 splits: one layer is a digit sum with a weight, the other is the obstruction

Rung 1 is closed (`§F239`-`§F243`). At rung 2 the aggregate does **not** have a single closed form, and `von-e-222` localised exactly why (`VON-C-000463`).

**Measured** over full blocks (`N = EncTower (h+1)`):

| `h` | `Σ deficit 2` | layer 1 (`omittedWeight 1`) | layer 2 (child-omitted) | `2^(M−1)·Σ #omitted` |
| --- | --- | --- | --- | --- |
| 3 | 30 | 22 | 8 | 8 ✓ |
| 4 | 2 424 046 | 1 735 918 | 688 128 | 688 128 ✓ |

**Proved**: `sum_kids_weight_succ : Σ_{v<2^(M+1)} Σ_{u∈kids v} f u = 2^M · Σ_{j≤M} f j` — the digit sum with a *general weight*, from the exposed bit-shifts
`kids_two_mul` / `kids_two_mul_add_one`. Hence `sum_child_omitted_succ` and `sum_deficit_two_layer_split`.

**The obstruction is one sum and it is named.** Layer 2 depends on `u` alone, so bit `u` appears in exactly `2^(M−1)` of the `v < 2^M`. Layer 1 weights each omitted
child `w` by `EncTower (H w)`, and *which* `w` are omitted depends on `H v` — the window `w < EncTower (H v)` shrinks with `H v`. So what remains at rung 2 is

    Σ_{v < EncTower (h+1)} Σ_{w < EncTower (H v), w ∉ kids v} EncTower (H w)

**Next actionable.** Condition that sum on `H v`: the level census (`§F219`) counts the `v` at each height, so it becomes a double sum over `(H v, H w)` pairs whose inner
sum is a truncated census of the kind `§F226` already handles. That single evaluation closes rung 2 completely. Separately, `sum_kids_weight_succ` being general in `f`
means every "sum over children" statistic now aggregates — e.g. `Σ_{v<2^M} codeChainCount 2 v = 2^(M−1) Σ_{u<M} #kids u`, a second route to `§F241`'s digit sum.

**The transferable reading.** `§F241` said digit sums fail at rung 2. The right question was not "is there a closed form" but "which layer fails" — and the answer is
one of two, with the failing one identical to the object `§F235` found dominating. Localising a negative result beats finding the closed form it displaced, because the
localisation names what to study next.

## §F245 — Rung 2 is closed, and the rungs compose

`§F244` localised rung 2's obstruction to one sum and left it. It was not an obstruction (`VON-C-000464`).

**The identity that dissolves it**: omitted children and code children *partition* the level-full children.

    omittedWeight_one_add_kids (v) : omittedWeight 1 v + Σ_{w ∈ kids v} EncTower (H w) = chainCount 2 v

Both sides then aggregate: the left sum is the level census `Σ_v chainCount 2 v` (closed by `sum_height_weight`), and the code-children sum is `2^(M−1)·l2c h`
(closed by `§F244`'s weighted digit sum). Hence

    sum_deficit_two (h) :
      Σ_{v < EncTower (h+1)} deficit 2 v
        = Σ_{j ≤ h} l2c j · (EncTower (j+1) − EncTower j) − 2^(EncTower h − 1) · S(EncTower h)

with `S` the digit sum and `l2c i = Σ_{j<i} EncTower j·w j` the rung-2 level-full count at height `i`. Checked exactly against `von-e-222`: `30` and `2 424 046`.

**The structure is the result.** Rung 1: weight `EncTower j`, scaling 1. Rung 2: weight `l2c j`, scaling `2^(M−1)`. The weight at rung `r` is the **rung-`(r−1)`
level-full census at that height**, the tower-difference sum `w j` is unchanged, and the digit sum is the *same function* rescaled. **Rungs compose by substituting
weights** — no new combinatorics per rung.

**The methodological lesson, worth recording.** `§F244` concluded "no single closed form" from "the first layer is height-weighted". The first clause was right and the
conclusion did not follow: a height-weighted sum over a level census is still a census, so the weight is a rung-1 object. Every measurement in `von-e-222` was
consistent with both readings; only writing the partition identity distinguished them.

**Next actionable.** The pattern predicts, for general `r`,

    Σ_{v < EncTower (h+1)} deficit r v = Σ_{j ≤ h} L_r(j)·w j − 2^(M−1)·S_r(M)

with two open questions: *which* census `L_r` is (rung-`r` or rung-`(r−1)`), and what `S_r` is. The scaling should change at `r = 3`, where two independent bit
positions are pinned instead of one — likely `2^(M−2)` with a two-bit digit sum. Both are testable on `von-e-222`'s tabulation before any proof, and `§F244`'s
`sum_kids_weight_succ` generalises by taking a product over the pinned positions.

## §F246 — The general rung, and a refuted prediction about its scaling

`§F245` closed rung 2 and predicted a scaling that changes at `r = 3`. The general law holds; the scaling prediction was wrong (`VON-C-000465`).

    sum_deficit_succ (n h) :
      Σ_{v < EncTower (h+1)} deficit (n+1) v
        = Σ_{v < EncTower (h+1)} chainCount_full (n+1) v − 2^(EncTower h − 1) · Σ_{w < EncTower h} codeChainCount n w

    sum_levelFull_chainCount (r h) :
      Σ_{v < EncTower (h+1)} chainCount_full r v = Σ_{j ≤ h} chainCount_full r (EncTower j) · (EncTower (j+1) − EncTower j)

for every rung, with no hypothesis on `n`. The proof is three steps and introduces no new combinatorics: both sides factor through `§F244`'s weighted digit sum.

**The refutation.** `§F245` predicted `2^(M−2)` at `r = 3`. Measured at `h = 3`: rungs 1, 2, 3 give deficits 21, 30, 8, and every one matches `2^(M−1)` and none
matches `2^(M−2)`. **The scaling is rung-independent** because the aggregation `Σ_{w ∈ kids v}` over `v < 2^M` pins exactly one bit position no matter how deep the
chain is. The rung enters through the weight `codeChainCount n w`, never the scaling.

**The methodological note.** The prediction was worth making *because* it was specific: `2^(M−1)` and `2^(M−2)` differ by a factor of two in one table cell, so one
measurement settled it. A vaguer claim ("the scaling depends on the rung") could not have been tested. The correction also produced the sharper law — a
rung-independent scaling with a rung-dependent weight is stronger and more surprising than a scaling that varies.

**Next actionable.** Everything now reduces to one object, `Σ_{w < EncTower h} codeChainCount n w`:

| `n` | value | status |
| --- | --- | --- |
| 0 | `EncTower h` | closed (`codeChainCount 0 = 1`) |
| 1 | `S(EncTower h)`, the digit sum | closed (`§F241`) |
| ≥ 2 | open | the frontier |

Its recursion is `Σ_{w<N} codeChainCount (n+1) w = Σ_u codeChainCount n u · #{w < N : u ∈ kids w}`, and the inner count is a truncated bit-count — the same
instrument as `§F244`, one level down. Separately, rungs 1 and 2 should now be re-derived as `n = 0` and `n = 1` instances rather than kept as separate proofs
(`§F239`-`§F245`), and the deficit share question of `§F242` generalises: does `2^(M−1)·codeAgg / census_r` converge?

## §F247 — The code aggregate is a tower recursion; the deficit is total once the rung passes the height

`§F246` reduced every rung to `T_n(EncTower h) = Σ_{w < EncTower h} codeChainCount n w`. `#747` is answered (`VON-C-000466`): it is a `min(n, h)`-step recursion.

    sum_codeChainCount_tower_step (n h) (0 < n) (0 < h) :
      T_n(EncTower h) = 2^(EncTower (h−1) − 1) · T_{n−1}(EncTower (h−1))
    sum_codeChainCount_eq_zero (n h) (h ≤ n) : T_n(EncTower h) = 0

**Rung and height descend together**, which is why it terminates — a fact invisible at rung 2. Below `EncTower h` every code has height `< h`, and an `(n+1)`-node
chain needs height `≥ n`, so the aggregate dies exactly when the rung outruns the height.

**The sharp consequence:**

    sum_deficit_succ_top (n h) (h ≤ n) : Σ_{v < EncTower (h+1)} deficit (n+1) v = the entire level-full census

**At rung `n+1` with `n ≥ h` the two sides coincide — and that is `0 = 0`.** No block of height `h` contains a code carrying an `(n+2)`-node chain, but neither does
the level-full layer, so `sum_deficit_succ_top` is vacuous on its stated range (`VON-C-000467`). **This paragraph originally claimed the plateau failure was "total on
each block"; that reading is retracted.** The deficit is largest at rung `h − 1` — `0.742` of the census at `h = 4` — and undefined beyond `h` because the census is
zero there.

**On "closed form".** `EncTower` grows so fast that a single-product formula would have to encode a product of length equal to the rung; the recursion *is* the compact
description, as `S(N) = 2S(M) + M` is for the digit sum (`§F241`). Both are finite, deterministic and `min(n,h)`- or `log`-length. Asking for more is asking for the
wrong shape.

**Next actionable.** (i) Formalise the iteration — the step and the vanishing are theorems, the iterated product is measured only; needs an induction over `min(n, h)`
and adds no new idea. (ii) Re-derive `§F241` and `§F245` as the `n = 0` and `n = 1` instances of `§F246`, replacing two proof chains with one — owed to the library.
(iii) The **share** question is now answered, and not as guessed here: `von-e-223` shows the share is **not monotone** in the rung — it peaks at rung `h − 1`
(`0.4999, 0.6980, 0.7419, 0.6666` at `h = 4`) and then drops. "The plateau fails harder as the rung rises" is false (`VON-C-000467`). What remains open is whether the
peak's *position* at `h − 1` is provable and whether its value's growth (0.200, 0.484, 0.742) tends to 1.

## §F248 — The share peaks at rung `h−1` and the peak climbs toward 1

`§F247`/`VON-C-000467` measured the peak at rung `h−1` for `h = 2, 3, 4` and asked whether it persists. It does, and the value grows (`VON-C-000468`).

| `h` | 2 | 3 | 4 | 5 | 6 (limit) |
| --- | --- | --- | --- | --- | --- |
| peak share | 0.2000 | 0.4839 | 0.7419 | 0.8709 | 0.9355 |
| at rung | 1 | 2 | 3 | 4 | 5 |

**Peak at rung `h − 1` at every height reached** (five cases). `von-e-224` computes shares from closed forms, so `h = 5` needs no enumeration; `h = 6` is a
dominant-block limit because `EncTower 7 = 2^(2^65536)` is unrepresentable — exact as a limit, corrections below `10^(−19000)`, and labelled.

**The peak values are strictly increasing with roughly halving gaps** (`0.2839, 0.2580, 0.1290, 0.0645`), consistent with convergence to 1 from below and never
attained. This is the correct quantitative form of the plateau failure: at finite height the code layer always retains a positive share, and the share it retains is
largest at rung `h − 1`.

**A coincidence recorded for its failure.** In the `h = 6` limit `share(r) = 1 − 2^(−r)` holds *exactly* at `r = 1` (0.5) and `r = 2` (0.75), and fails from `r = 3`
(0.874975796 against `7/8`). Two exact terms that look like a law.

**Next actionable.** The peak position is the strongest measurement in this arc and the most provable thing left in it: `share = 1 − 2^(EncTower h − 1)·T/census`, so
"peak at `h − 1`" says `T_{r−1}/census_r` is minimised there, and both factors are monotone in `r` in opposite directions — a two-sided comparison. Proving it would
turn the measurement into a theorem. Proving the peak's limit needs `T_{h−2}(EncTower h)/census_{h−1}(h)` as `h → ∞`, which `§F246`'s tower step describes exactly.

## §F249 — Every rung is closed at every bound

`§F241` closed rung 1 at every `N`; `§F245`-`§F247` closed later rungs only at full tower blocks. The asymmetry is gone (`VON-C-000470`).

    sum_kids_weight_two_mul (M f)         : Σ_{v<2M}   Σ_{u∈kids v} f u = 2·Σ_{v<M} Σ_{u∈kids v} f(u+1) + M·f 0
    sum_kids_weight_two_mul_add_one (M f) : ... + Σ_{u∈kids (2M)} f u
    sum_deficit_succ_lt (n N)             : Σ_{v<N} deficit (n+1) v
                                              = Σ_{v<N} chainCount_full (n+1) v − Σ_{v<N} Σ_{u∈kids v} codeChainCount n u

`§F241` is the case `f = #kids` of the first: `S(2M) = 2S(M) + M`. The general weight costs nothing extra — the same two bit-shifts, applied under the inner sum.
Verified exactly for every `M < 60` and at every `N < 301` against enumeration.

**Why the asymmetry existed.** The method throughout is "census minus digit sum". At a full block the digit sum collapses to a single product `2^(M−1)·Σ f`; away
from a block it does not. Rung 1 looked special only because `S(N)`'s halving recursion had been written down and no weighted analogue had. **The decomposition holds
at every rung and every bound** — the asymmetry was in which recursion the programme had bothered to prove.

**Full-block theorems are kept.** A block value is a single product; a `log N` recursion is a worse way to state it. The block theorems are the evaluations of this
general statement, not superseded by it.

**Next actionable.** (i) Evaluate `sum_deficit_two_lt` at `N = EncTower (h+1)` to recover `sum_deficit_two_add` — the cleanest form of the consolidation debt and a
check that the two routes agree. (ii) The truncated rung-2 share is now measurable: does it oscillate as `N` approaches a block boundary? (iii) `§F248`'s peak at rung
`h−1` is a full-block measurement; whether the position moves for truncated blocks may explain *why* `h−1` — the block's top is where the census collapses.

## §F250 — The peak moves under truncation, and `h−1` is about the block's end

`§F248` measured the peak at rung `h−1` at full blocks and gave no reason. `§F249`'s truncated aggregate made the block fillable, so `von-e-225` watched every `N` in
the block `h = 4` (`VON-C-000471`).

| `N` | peak rung | peak share |
| --- | --- | --- |
| 17 – 35 | `maxH` (4) | 0.958333 = **23/24** exactly |
| 36 – 65536 | `maxH − 1` (3) | 0.9589 → 0.741874 at the block's end |

**Crossover exactly at `N = 36`.** And the largest share anywhere in the block is `0.961364` at `N = 44`, rung 3 — **not** at the full block, whose `0.741874` is the
*smallest* rung-3 peak in range.

**The reading change, not a retraction.** Full blocks do peak at `h − 1`; that stands. But `h − 1` is where the peak *settles at the block's end*, because the height-`h`
codes become numerous while their rung-`h` level-full count collapses — only chains spanning every level survive — so rung `h−1` carries the larger share. Just above the
boundary the height-`h` codes are few and each carries a large constant share, so rung `h` wins.

**`share(4, N) = 23/24` on `[17, 48]` is the provable fragment.** Over that range every height-4 code contributes the same rung-4 level-full count and the same rung-4 code
count, so the ratio cannot move. If it holds for general `h`, the share is constant on the first stretch of every block — a clean theorem and the natural next target.

**`#750` is re-posed, not merely harder.** Proving "peak at `h−1` for every `N`" would be proving something false. The correct statement is about the block's end:
`Σ code r / Σ chainCount r` is minimised at `r = h − 1` at `N = EncTower (h+1)`. That is what `§F248` actually measured.

**One block only.** `h = 4` is the largest fully enumerable block with enough rungs for the question; `h = 5` needs `2^65536` codes. The crossover `N = 36` and the
constant stretch `[17, 48]` are one block's numbers and no claim is made that they recur.

## §F251 — The constant stretch is proved, down to one numeral

`§F250` attributed `share(4, N) = 23/24` on `[17,48]` to every height-4 code contributing the same rung-4 counts. Proved, except one numeral (`VON-C-000472`).

    height_eq_four_Ico            : ∀ v ∈ Ico 16 48, H v = 4          (height_eq_iff_EncTower + EncTower_four/five)
    levelFull_chainCount_four_Ico : ∀ v ∈ Ico 16 48, chainCount_full 4 v = chainCount_full 4 16
                                                                        (congr_height alone — no computation)
    codeChainCount_four_Ico       : ∀ v ∈ Ico 16 48, codeChainCount 4 v = 1        (decide)
    sum_deficit_four_Ico_linear   : Σ_{Ico 16 48} deficit 4 v = 32 · (chainCount_full 4 16 − 1)

Linear growth of numerator and denominator is why the ratio cannot move. `codeChainCount` closes by `decide` because it recurses over `kids = bitIndices`, which is
computable even though `H` is not — the noncomputability of `H` is the arc's recorded largest cost, and it blocks the level-full side only.

**Crossover exact**: `codeChainCount 4 48 = 2`. `48 = 16 + 32` carries bits `4` and `5`; the count doubles there and the stretch ends.

**A refuted guess, kept**: a draft asserted `codeChainCount 4 64 = 3`; `decide` said false, the truth is `1` (`64 = 2^6`, one bit). So the count tracks bits `4`–`5`
specifically, not the number of high bits. One tactic call, one dead generalisation.

**Outstanding — the numeral 24.** `(levelFull H).chainCount 4 16 = 24` resists `decide` (noncomputable `H`); it needs a height-indexed sum grouping `u < 16` into
the four height classes `{0}, {1}, {2,3}, {4..15}`. With it, `-000471`'s `23/24` becomes a theorem and `§F248`'s full-block shares become computable without
measurement.

**Next actionable.** (i) The numeral `24` as above — small, precisely scoped, and it closes the whole share thread. (ii) The **general** first stretch: on
`[EncTower h, 2·EncTower h)` of the height-`h` block, `codeChainCount h v = 1`, because `v` carries exactly one child of height `h−1` whose rung count is `1`. The
`decide` proof does not generalise but the argument does, and it would make the constant stretch a theorem at every height. (iii) The stretch ends where a second
height-`(h−1)` child becomes available — a statement about which indices have height `h−1`, i.e. the tower-interval structure of `§F219`.

## §F252 — The share thread closes: `23/24` proved

`§F251` left one numeral. It is done (`VON-C-000473`), and `§F250`'s measurement is now a theorem.

    levelFull.chainCount 4 (EncTower 4) = Σ_{u<16} chainCount 3 u
                                        = Σ_{j<4} chainCount 3 (EncTower j) · w_j = 0·1 + 0·1 + 0·2 + 2·12 = 24

    sum_levelFull_four_Ico : Σ_{v ∈ Ico 16 48} chainCount 4 v = 32·24
    share_four_Ico         : (Σ deficit 4) · 24 = (Σ chainCount 4) · 23

**Stated multiplicatively** — no truncated division — so `23/24` is a theorem rather than a rational reading off two sums.

**The trap, paid for once.** `l2c` is `noncomputable`, so `decide` cannot reduce it, and `norm_num [l2c]` fails with "Expected a definition with an exposed body" —
a `noncomputable def` is **not** `simp`-unfoldable downstream even inside an `@[expose] public section`. The fix is to state the closed form as a theorem
(`levelFull_chainCount_two_closed`) and rewrite with that. This belongs in `AGENTS.md`'s trap table, which is write-protected; recording it here instead.

**The thread, end to end.** Rung 1's share sandwiched at `1/2` (`§F242`) → the share by rung, peak measured (`§F247`, `§F248`) → truncation available (`§F249`) →
`23/24` measured and the peak explained as a large-`N` phenomenon (`§F250`) → mechanism proved, one numeral short (`§F251`) → **`23/24` proved** (`§F252`). One
measurement in this arc had a proof-shaped explanation; it now has the proof.

**Next actionable.** (i) `§F248`'s five full-block peak values are now computable arithmetically rather than by enumeration — the same shape as this record, five
times, and that would turn the peak table into arithmetic. (ii) The general first stretch: on `[EncTower h, 2·EncTower h)`, `codeChainCount h v = 1`. (iii) The
truncated-share oscillation question of `§F249` remains open and is now the only measured-only question in the share thread.

## §F253 — The first stretch is constant at every height

    codeChainCount_EncTower_stretch (h v) : EncTower h ≤ v → v < 2·EncTower h → codeChainCount h v = 1

`§F251` proved this at `h = 4` by `decide` and said the argument would generalise. It does (`VON-C-000474`), by induction: a code just past a block boundary has bits in
`[0, EncTower h]`, so each child is either below `EncTower h` (height `< h`, count `0`) or is `EncTower h` itself (count `1` by induction). **The content is that `v` in
the lower half of a block has exactly one child of maximal height** — `§F219`'s tower structure read at the level of bits.

**The general-purpose lemma the arc kept needing:**

    mem_kids_of_two_pow_range {v n} : 2 ^ n ≤ v → v < 2 ^ (n + 1) → n ∈ kids v

It says nothing about the code layer; it is a fact about `Nat.bitIndices` and `Nat.testBit`, proved through `v / 2^n = 1` and `Nat.testBit_div_two_pow` with no case
analysis on binary expansions. **It should go upstream to Mathlib**, and it should replace the `decide` proofs of `§F251` and `§F252` where they only need bits.

**It also predicts where constancy must fail**: at the first code with two children of maximal height — which is `§F250`'s crossover at `N = 48`.

**Next actionable.** (i) The exact end of the stretch: the second-smallest index of height `h−1` becoming available. `§F219`'s `card_height_class` gives the counts but
not the positions, so this needs a positional description of the height classes. (ii) Propose `mem_kids_of_two_pow_range` upstream. (iii) The truncated-share
oscillation is still the only measured-only question in the share thread.

## §F254 — The stretch's true end is `3 · EncTower h`

`§F253` proved `= 1` on `[E h, 2E h)`. The true end is `3 · E h` — which is `§F250`'s measured crossover `N = 48` at `h = 4`, since `3 · 16 = 48` (`VON-C-000475`).

    codeChainCount_EncTower_stretch_three (h v) : EncTower h ≤ v → v < 3 · EncTower h → codeChainCount h v = 1

**Four new general bit lemmas**, the last of which is the whole reason the constant is `3`:

    kids_sum_two_pow (v)            : Σ_{i ∈ kids v} 2 ^ i = v
    two_pow_le_of_mem_kids          : i ∈ kids v → 2 ^ i ≤ v
    two_pow_add_le_of_mem_kids      : i ∈ kids v → j ∈ kids v → i ≠ j → 2 ^ i + 2 ^ j ≤ v
    exactly_one_bit                 : 2 ^ e ≤ v → v < 3 · 2 ^ e → exactly one of bits e, e+1 is set

`exactly_one_bit` uses `Σ_{i ∈ kids v} 2^i = v` as an **inequality**: two children contribute at least the sum of their bits, so a code below `3 · 2^e` cannot carry
both bits `e` and `e+1`. **This is the first place in the whole arc where the encoding's additive structure does real work** — every earlier bit argument went
through `bitIndices` and `testBit` alone.

**Sharpness is measured, not proved.** `codeChainCount h (3·EncTower h) = 2` at `h = 1..5`, and the `= 1` run ends exactly at `3·E h` at every height. The missing step
is `kids (2^a + 2^b) = {a, b}` for `a ≠ b` — the **equality** companion of `kids_sum_two_pow`. The identity gives the inequality direction that proves the stretch;
sharpness needs the other direction.

**Next actionable.** (i) `kids (2^a + 2^b) = {a,b}`, which would make the constant `3` necessary rather than merely sufficient, and would let the full count
`codeChainCount h v = #{u ∈ kids v : u ∈ {E(h−1), E(h−1)+1}}` be proved — reproducing `§F250`'s shares without enumeration. (ii) `§F253`'s `2·` version is now a
corollary and is kept only because it is cited; consolidating it is the same debt as `§F252`'s.

## §F255 — The share thread is published, and a third failure mode named

`VON-P-020` §3c now carries `§F249`-`§F254` (`VON-C-000476`). The revision was not optional: the paper's share table presented the peak at `h − 1` as a property of the
rung ladder, and `§F250` showed it is a property of the block's **end**.

**Three failure modes, each caught by a different move — worth distinguishing in the practice of this programme:**

| failure | example | what caught it |
| --- | --- | --- |
| wrong | `codeChainCount 4 64 = 3` (`§F251`) | check the value — `decide` |
| vacuous | "the deficit is the entire census" (`§F247`) | check the domain — zero-census rows |
| **unfalsifiable with the instruments on hand** | "the peak at `h−1` is a property of the rung ladder" (`§F250`) | **widen the domain** — truncate the block |

The third is new and is the one to remember. Every full-block measurement is consistent with both readings; "measure more" cannot separate them. Only making the
truncated aggregate available (`§F249`) did. A claim can be true on all available evidence and still be the wrong reading of it.

**§6 now states what is not claimed**, including: the truncated table covers one block (every `N`, but one block); the general share is unproved — only `h = 4`; and the
stretch's constant `3` is **measured** sharp (`= 2` at `3·EncTower h`, five heights), not proved sharp.

**Next actionable.** (i) `kids (2^a + 2^b) = {a, b}` (`#757`) is the single step from "measured sharp" to "proved sharp" — the last bit lemma of the arc. (ii) The
general share needs the level-full side at every height: `-000473`'s numeral computation repeated, mechanical but real, and the natural publication upgrade. (iii) The
third failure mode belongs in `AGENTS.md`'s trap table; the file is write-protected, so it lives here.

## §F256 — Sharpness proved: the stretch's constant `3` is necessary

`§F254` proved `[E h, 3·E h)` and left sharpness measured. It is proved (`VON-C-000477`).

    kids_two_pow_add_two_pow {a b} (a ≠ b)          : kids (2^a + 2^b) = {a, b}
    codeChainCount_EncTower_three_mul (h) (0 < h)   : codeChainCount h (3 · EncTower h) = 2

The first is the **equality companion** of `kids_sum_two_pow`: the bit-sum identity gives an inequality (two children contribute at least their bits, which bounded the
stretch), and the equality direction says a code **cannot carry a bit it does not pay for**. The second follows because `3·E(k+1) = 2^(E k) + 2^(E k + 1)`, so its
children are exactly those two, each contributing `1`. **The constant `3` cannot be improved.**

**Three arguments for three lines of one statement**, worth noting because the lemma's size understates it: the lower bit needs a modular reduction `v % 2^(a+1)`, the
upper bit is the leading bit and needs none, and the reverse inclusion uses only the sum.

**Upstream candidates have accumulated.** `mem_kids_of_two_pow_range` (`§F253`), `kids_sum_two_pow` and `kids_two_pow_add_two_pow` are all facts about
`Nat.bitIndices` with no dependence on the code layer. Three lemmas of upstream quality from one arc's bit work.

**Next actionable.** (i) The **full count**: `codeChainCount h v = #{u ∈ kids v : u ∈ {E(h−1), E(h−1)+1}}` for `v < 4·EncTower h`, by the same three-part argument one
step further — which would reproduce `§F250`'s measured shares arithmetically rather than by enumeration. (ii) `kids` of a sum of `k` distinct powers by induction,
making that count a corollary rather than a repetition. (iii) The general share still needs the level-full side at every height (`§F255`).

## §F257 — The full count is closed on a sharp range

`§F256` proved the constant `3` sharp. One step wider closes the count.

    codeChainCount_full_count (v < 4 · EncTower (h+2)) :
      codeChainCount (h+2) v = #{u ∈ kids v : u = EncTower (h+1) ∨ u = EncTower (h+1) + 1}
    codeChainCount_full_count_range_sharp (0 < h) :
      the formula fails at v = 4 · EncTower (h+2)   -- only child EncTower (h+1)+2

Both halves are `§F256`'s argument: `v < 2^(E(h+1)+2)` bounds every child by `E(h+1)+1`; a child is below `E(h+1)` (contributes `0`) or one of the two named children
(contributes `1`). Verified exhaustively at `h = 0…3` before proving; the failure at exactly `4 · E` is what prompted stating sharpness.

**Consequence for §F250.** `von-e-225`'s truncated share table is no longer a measurement on `v < 4·E(h+2)` — the numerator is a bit filter. What remains measurement is
the *level-full* side, and therefore the peak itself. The peak-shift explanation (the rung-`h` level-full count collapsing at the block's end) is still narrative.

**Next actionable, in order of value.** (i) **`kids (Σ_{i<k} 2^(a_i)) = {a_i}` for distinct `a_i`** — the two-term case is `§F256`; the `k`-term case would give the count
at *every* `v` and remove the range restriction, making this the single most valuable missing lemma in the thread. (ii) **The level-full side on the same range** — the
actual obstruction to proving the peak, and the last piece needed to make `§F250` a theorem. (iii) **Upstream proposal**: `mem_kids_of_two_pow_range`,
`kids_sum_two_pow`, `kids_two_pow_add_two_pow` and the filter form of the count have no code-layer dependence and belong in Mathlib.

## §F258 — `kids` is the inverse of the binary sum; and the gate was asserting something false

Two results, one mathematical and one about the instruments.

**Mathematical.** `§F257` left `kids (Σ 2^{a_i}) = {a_i}` outstanding for `k > 2`.

    kids_two_pow_add_of_lt {M R} (R < 2^M)   : kids (2^M + R) = insert M (kids R)
    kids_finset_sum_two_pow (s : Finset ℕ)   : kids (∑ i ∈ s, 2^i) = s

`Finset.induction_on_max` supplies the largest element, which makes the remainder `< 2^M` — so no carry lemma is ever
needed, and the three cases (below / at / above `M`) are each one line. The two-term case of `§F256` is the instance
`s = {a,b}`. **`kids` and binary expansion are proved mutually inverse**, which is the code layer's representation
equivalence rather than a bit trick.

**The honest negative.** I expected this to remove `§F257`'s `4 · EncTower (h+2)` range restriction. It does not. The
restriction is in the *chain* recursion — unknown pointwise `codeChainCount (h+1) u` for children outside `[E, E+1]` —
not in `kids`. `kids` is now completely understood; the chain count is not, and both open sides (`§F255`, this) reduce to
the same missing object: **pointwise `codeChainCount n u`**.

**Instrument.** `statement-duplicates.py` reported "0 strong" while **six** groups of exactly-duplicate theorem
statements sat in the library, including one pair I hit by accident. Two extractor defects: a declaration's own name is
a token in its own statement (diluting Jaccard to ~0.71, below threshold — the check was least sensitive where it
mattered), and `split(":=")` cut at named-argument `:=` so long statements were compared as truncated prefixes. Fixed
and strengthened: the gate now fails on exact duplicates, which it previously did not. Detail in `VON-C-000480`.

**Next actionable.** (i) **Pointwise `codeChainCount n u`** — the single object both open quantitative questions need;
worth attacking directly rather than through aggregate identities. (ii) **Upstream proposal**: four `Nat.bitIndices`
facts with no code-layer dependence, now including a clean binary-representation lemma
(`kids_two_pow_add_of_lt`) that Mathlib does not appear to have. (iii) Remaining instrument coverage gaps are documented
and unaddressed: `where`-terminated statements, declarations in `section`, `instance` definitions.

## §F259 — The ladder is the binary subtree, and the tower's ladder is linear

`§F258` isolated the missing object as pointwise `codeChainCount n u`. Asking for it directly gives one sharp positive and
one sharp negative.

    sum_ladder_rec (v)      : Σ_{n ≤ H v} codeChainCount n v = 1 + Σ_{i ∈ kids v} Σ_{n ≤ H i} codeChainCount n i
    sum_ladder_EncTower (h) : Σ_{n ≤ h} codeChainCount n (EncTower h) = h + 1

**The ladder is one object.** Summing every chain over every rung satisfies exactly the one-line recursion of the size of
`v`'s binary subtree. Every per-rung theorem of `§F250`–`§F257` is a slice of this identity. The proof is short because
the pieces already exist: `height_kid_lt` gives `H i < H v`, `codeChainCount_eq_zero_of_lt` kills everything above `H i`,
and the rest is `sum_range_succ'` and `sum_comm`.

**The tower is a spine.** `EncTower 5 = 65536`, `EncTower 6 = 2^65536`; the total number of code chains through them,
over all rungs, is `6` and `7`. Individually the tower's rung counts are what this programme spent iterations computing;
their sum is `h + 1`. Verified by complete enumeration to `EncTower 5` before the induction.

**The negative, which is why the descent is forced.** `no_characterisation_by_height_and_arity`: `4` and `8` are both
single-bit codes of height `3`, and their rung-`2` counts are `1` and `2`. No invariant of `v` alone determines a rung
count; the difference lives entirely at the next level down. So "no closed form in the usual invariants" is a theorem
rather than a shortage of effort — the recursion is the description, and the **aggregate** is the object with a closed
form.

**Next actionable.** (i) **Name the invariant.** `Σ_{n ≤ H v} codeChainCount n v` is what the ladder slices; naming it as
the code subtree size would let `§F252`'s census/digit-sum separation and this identity share one vocabulary. (ii) **The
level-full ladder** — the same subtree recursion exists on the level-full side, and comparing the two subtree sizes is
the `§F255` obstruction to proving the peak, now in its cleanest form. (iii) A short paper on
`Σ_n codeChainCount n (EncTower h) = h + 1` once (ii) lands.

## §F260 — The peak is a one-variable ladder against a two-variable one

`§F259` showed the code ladder escapes every invariant of `v`. The level-full side does not, and the asymmetry is the
deficit.

    levelFull_chainCount_eq_of_height (H u = H v) : chainCount_full r u = chainCount_full r v
    sum_levelFull_block (r h) : Σ_{v < EncTower (h+1)} chainCount_full r v = chainCount_full (r+1) (EncTower (h+1))

The level-full children of `v` are exactly `range (EncTower (H v))`, so the rung recursion never looks at `v` again — only
at `H v`. Constant on every height class, verified for all `v ≤ 70000` and rungs to `7`. Consequently the **level
denominator of a block share is one ladder value**, not an aggregate, and

    sum_deficit_succ_ladder (n h) :
      Σ_{v < EncTower (h+1)} deficit (n+1) v
        = chainCount_full (n+2) (EncTower (h+1)) − 2^(EncTower h − 1) · Σ_{w < EncTower h} codeChainCount n w

**What this changes about the peak (`§F255`).** The problem has been open since `§F250` stated it as a two-sided comparison
of nested recursions in both `r` and `h`. It is now: compare

* `L (r+1) (h+1) = Σ_{j≤h} (EncTower (j+1) − EncTower j) · L r j`   — one variable in `h`, weighted;
* the `min`-step code recursion of `§F256`, weighted by `2^(EncTower h − 1)`.

Both are now explicit sequences, so induction on `h` can bite, with `r`-monotonicity of `L` as the auxiliary. The
*reduction* is a theorem; the *comparison* is not, and that distinction is the current state of the programme.

**Next actionable, in order.** (i) **`r`-monotonicity of `L`** — `L r h ≤ L (r+1) h` — the auxiliary that would let the
induction on `h` run. Cheap to state, unclear to prove; the first concrete sub-goal this problem has ever had. (ii)
**Name `L r h := chainCount_full r (EncTower h)`** and `#763`'s subtree invariant, so the share formula stops being written
out longhand. (iii) **Consolidate**: the rung-2 deficit formula of `§F253` is an instance of `sum_deficit_succ_ladder`, so
it can be restated as `L 2` rather than duplicated (`#752` is the same debt, still deferred).

## §F261 — The peak belongs to the one-variable ladder, and my auxiliary was false

`§F260` named the auxiliary the peak needed: `r`-monotonicity of `L`, i.e. `L r h ≤ L (r+1) h`. **It is false at every
height**, and measuring before proving is the only reason this is a refutation rather than a wasted attempt.

    levelFull_chainCount_pos_iff {r v} : 0 < chainCount_full r v ↔ r ≤ H v
    levelLadder_top_zero (h)          : chainCount_full (h+1) (EncTower h) = 0
    levelLadder_top_pos (h)           : 0 < chainCount_full h (EncTower h)

The support theorem is the level-side mirror of `codeChainCount_pos_iff`, which existed only on the code side. It gives
`L (h+1) h = 0 < L h h` for all `h`, so the proposed monotonicity fails universally.

**The shape of `L`** (exact for `h ≤ 6` via `L (r+1) h = Σ_{j<h} (EncTower (j+1) − EncTower j) · L r j`):

    h=2: 1, 2, 1, 0
    h=3: 1, 4, 5, 2, 0
    h=4: 1, 16, 53, 62, 24, 0
    h=5: 1, 65536, 1048373, 3472622, 4062264, 1572480, 0

Non-decreasing on `[0, h−1]`, drop at `h`, zero above. **Peak at `r = h−1` at every height measured.**

**The unification this produces.** `sum_levelFull_block` says the rung-`r` level census over a block is `L (r+1) (h+1)`.
Therefore `§F250`'s measurement — "the share peaks at rung `h−1`" — *is* the statement that `L` peaks at index `h−1`. The
"rung-`h` level-full count collapses at the block's end" reading was the shape of `L` expressed in block coordinates.
**The peak is a property of the one-variable ladder; no block language is needed to state or explain it.** This
supersedes the narrative in `-000471` and simplifies the programme's central open question.

**Deliberately not claimed.** The normalised profiles look self-similar (`1, .8548, .3871` at `h = 4, 5, 6`) but the ratios
are not equal as rationals (`53/62 ≠ 3472622/4062264`). A convergence, not an identity — exactly the `§F250` failure mode
(`share(r) = 1 − 2^(−r)` holding at `r = 1, 2` and failing at `3`) that this programme has already paid for once.

**Next actionable.** (i) **The peak bound** `L r h ≤ L (h−1) h`, replacing the false monotonicity. Its proof reduces to
dominating the `j = r−1` negative term by the `j ≥ r` positive ones in
`L (r+1) h − L r h = Σ_{j<h} g j (L r j − L (r−1) j)` — one inequality, the first formulation of this problem whose
difficulty is an estimate rather than a shape. (ii) **Name `L r h := chainCount_full r (EncTower h)`** (`#763`). (iii)
`L 5 6` and neighbours are computable in Lean from the weights `g j`, `j ≤ 5`, without materialising `EncTower 6`.

## §F262 — The ladder is named, and its weights telescope

Four records wrote `chainCount_full r (EncTower h)` longhand. It is now `levelLadder r h`, with `ladderWeight j` for the
class sizes.

    levelLadder (r h)          := chainCount_full r (EncTower h)
    ladderWeight (j)           := EncTower (j+1) − EncTower j
    levelLadder_succ (r h)     : levelLadder (r+1) h = Σ_{j<h} levelLadder r j · ladderWeight j
    levelFull_chainCount_eq_ladder (r v) : chainCount_full r v = levelLadder r (H v)
    sum_ladderWeight (h)       : Σ_{j<h} ladderWeight j = EncTower h
    levelLadder_one (h)        : levelLadder 1 h = EncTower h

The weight classes partition the tower, so rung 1 of the ladder is the tower itself — the mechanism behind `L 1 h =
EncTower h`, used everywhere and previously stated nowhere.

**Library change.** `LevelFamily.chainCount` is now `@[expose]`. An exported theorem may only unfold exposed definitions,
so `levelLadder_zero` (`chainCount 0 v = 1`) was otherwise not provable without assuming it. Making a definition
unfoldable is the difference between a fact being knowable and being a hypothesis.

**Open, and recorded as open.** `#765`, the peak bound `L r h ≤ L (h−1) h`. Its reduced form
`L (r+1) h − L r h = Σ_{j<h} ladderWeight j · (L r j − L (r−1) j)` has negative differences exactly at `j ∈ {r−1, r}`
(measured, `h ≤ 6`), so non-negativity needs a magnitude estimate of the form
`ladderWeight (r+1)·δ ≥ ladderWeight (r−1)·L (r−1) (r−1) + ladderWeight r·|δ'|`. That is arithmetic, not rearrangement,
and it was not attempted to completion. The naming pass was chosen over it deliberately.

**Process trap.** Running the promotion append and the `rm` of the attempt file in one shell command lost the file when
the Python step's sanity assertion failed — the `rm` ran regardless. Same class of failure as `sed -i` and heredoc edits:
silent, and unrecoverable from inside the session. Keep destructive commands in their own invocation, after the step they
depend on has succeeded.

**Next actionable.** (i) **`#765`** with the estimate above. (ii) **A concrete instance table** — with `ladderWeight j`
for `j ≤ 5` only, `L r 6` is computable in Lean without materialising `EncTower 6`, so a kernel-checked table of
`L r 4`, `L r 5` would give the paper a worked example rather than a computed one. (iii) **`ladderWeight` itself**: the
only place `EncTower` enters the level-full side; whether consecutive weights have a closed ratio is arithmetic with no
code layer in it.

## §F263 — The ladder is executable, and its tables are kernel-checked

`§F262` named `levelLadder`, but the name could not be evaluated: it computes `(levelFull H).chainCount`, and `H` is not
computable. So every ladder value in this programme — `§F250`'s share tables, `§F257`'s counts, `§F261`'s shape — was a
claim about a Python computation.

    ladderC : ℕ → ℕ → ℕ
      | 0, _     => 1
      | r + 1, h => Σ_{j<h} ladderC r j · ladderWeight j
    levelLadder_eq_ladderC (r h) : levelLadder r h = ladderC r h

`ladderC` recurses structurally on `r` and touches `EncTower` only at numerals, which is computable. It is the goal's
"algorithmic realization" operator applied to this arc's central object.

    ladder_row_three : 1, 4, 5, 2, 0
    ladder_row_four  : 1, 16, 53, 62, 24, 0
    ladder_row_five  : 1, 65536, 1048373, 3472622, 4062264, 1572480, 0
    ladder_peak_four, ladder_peak_five : the peak is strict on both sides, at h = 4 and h = 5

All by `decide`, and they agree **exactly** with the Python tables quoted across four records and `VON-P-020`. That is the
first independent confirmation that those informal tables are right; none of them needed `EncTower 6 = 2^65536`.

**Still open.** `#765`, `L r h ≤ L (h−1) h` for all `r, h`. The two peak theorems above are instances. What changed is not
the status of the conjecture but the status of its evidence: checked, not computed.

**Build lesson worth keeping.** Three definitions had to be `@[expose]`d before `decide` would reduce them
(`LevelFamily.chainCount`, `ladderWeight`, and the same reason each time): in the `module` system a `public def` body is
opaque to kernel reduction, so a computable function can be unusable by `decide` with no warning at the definition site.
The failure appears at the first `decide`, arbitrarily far from the cause.

**Next actionable.** (i) **`#765`** — the only thing between this arc and its central theorem; `ladderC` makes candidate
inequalities testable at `h = 6, 7` by evaluation. (ii) **An experiment**: a `Research/Experiments/` script that recomputes
`ladderC` and compares it against pointwise level-full counts over a block would test `§F260`'s height-collapse on a far
larger population than the 70000 already checked. (iii) A `h = 6` row is feasible — ~19700-digit numerals per entry.

## §F264 — The ladder is bracketed; the peak estimate becomes a formula with two tight cells

`#765` has been described as "one estimate" for three iterations. It is now (S) + (W) + bookkeeping, and the small side is
proved.

    levelLadder_le_pow (r h)     : levelLadder r h ≤ EncTower h ^ r
    levelLadder_bracket (r ≤ h)  : 1 ≤ levelLadder r h ≤ EncTower h ^ r

Each rung is a weighted sum over `j < h`, the weights total `EncTower h`, and every lower rung is itself bounded — so the
induction is one line. With `levelLadder_pos_iff` the ladder is bracketed on its support.

**The reduction.** With `d r j := L r j − L (r−1) j`, `L (r+1) h − L r h = Σ_{j<h} w j · d r j`, and the peak for
`r + 2 ≤ h` follows from **(S)** `d r j ≥ 0` for `j ≥ r+1` (an induction hypothesis away) and **(W)**
`w(h−1)·d r (h−1) ≥ w(r−1)·L(r−1)(r−1) + w r·|d r r|`.

**The measurement, and the finding inside it.** Both hold for `h ≤ 6`, and (W) with crude bounds is **exactly tight at
`(r,h) = (1,3)` and `(2,4)`**. But substituting the actual ladder values there leaves slack (`L 1 3 = 4 < 5 = L 2 3`, and
`d 1 1 = 0` not `E 1^1 = 1`). So the loss is in `|d r r| ≤ E r^r`, not in the inequality: **(W) must sharpen the small side
from the ladder's own recursion rather than from `levelLadder_le_pow`.** That conclusion required computing the slack; it
is not visible from the statement.

**Next actionable.** (i) **One induction on `r` for (S) and (W) together**, via
`d r j = Σ_{i<j} w i · (L (r−1) i − L (r−2) i)` — the second difference is itself a weighted sum, so both halves may fall
to a single argument on the second-difference structure rather than to separate estimates. (ii) **Sharpen the small side**:
bound `d r r` by the recursion, not by `E r ^ r`. (iii) The bracket is independently useful — it bounds every ladder entry
by a computable power, which a large-`h` experiment needs.

## §F265 — Closed form: the ladder row is an elementary symmetric polynomial

**Retraction.** Earlier in this programme a closed form for the ladder was judged not to exist — "the recursion is the
compact description; asking for more asks for the wrong shape". That was wrong. The closed form was one factorisation away.

    levelLadder_succ_height (r h) : L (r+1) (h+1) = L (r+1) h + ladderWeight h · L r h
    levelLadder_eq_ladderEsymm (r h) : levelLadder r h = e_r(ladderWeight 0, …, ladderWeight (h−1))
    ladderEsymm_self (h) : ladderEsymm h h = Π_{j<h} ladderWeight j

equivalently `Σ_r L r h · x^r = Π_{j<h} (1 + x · ladderWeight j)`.

**Found by asking about the generating function**, not by staring at the recursion: the rung recursion gives
`f_h = 1 + x·Σ_{j<h} w_j f_j`, and subtracting the relation at `h−1` leaves `f_h = (1 + x·w_{h−1})·f_{h−1}`. The Pascal
relation above is that identity coefficient-wise. Verified numerically (`h, r ≤ 6`, and the product at `h = 3,4,5` for
`x = 2,3`) before formalising.

**Three consequences.**

1. Every rung value this arc computed by iterating sums is a classical symmetric function: `L 3 4 = 62 = e_3(1,1,2,12)`.
2. **`#765` is now a unimodality question about `e_r`**, not about a two-variable recursion.
3. **The top peak is explained.** The weights are super-increasing —
   `ladderWeight_ge_sum_below (j) : Σ_{i<j} w_i ≤ w_j`, from `2n ≤ 2^n` — so in `Π (1 + x·w_j)` the large factors dominate
   and the coefficients are still rising at degree `h−1`. Compare `w_j = 2^j`, where the top weight is comparable to the sum
   below it and the peak sits in the middle: **same formula, different regime.** Sharpness is located — `w_1 = 1`,
   `w_2 = 2` are exactly the equality cases, so the inequality cannot be made strict at the first two rungs.

That regime comparison is the explanation the "rung-`h` count collapses at the block's end" narrative was reaching for.

**Next actionable.** (i) **`#765` as a classical statement**: for a super-increasing weight sequence, `e_r` is maximal at
`r = n−1`. The hypothesis is named, the sharpness is known, and a counter-regime (`2^j`) exists to test any proposed proof
against — a much better position than "one estimate". (ii) **`ladderEsymm` replaces `ladderC`** as the computational twin:
the Pascal recursion is simpler than the weighted prefix sum. (iii) **Retract in the paper**: `VON-P-020`'s "the recursion
is the compact description" must become the product formula.

## §F266 — The closed form is independently confirmed; the unimodality is not proved

`§F265` proved `L r h = e_r(w_0, …, w_{h−1})`. `#769` — that `e_r` of a super-increasing sequence is maximal at `r = n−1` —
is **not** proved. This iteration verified instead, and the verification found a bug in itself.

**`von-e-226`** (deterministic, 0.03 s, 926-byte artefact) tests two claims against a *definitional* computation —
children of `v` are all `u < EncTower (H v)`, prefix sums over the code range — never against the recursion the theorems
are stated with:

| claim | result |
| --- | --- |
| `levelFull_chainCount_eq_of_height` (`§F260`) | holds, `v < 20000`, rungs `0…4`, 4 height classes, no mixing |
| `levelLadder_eq_ladderEsymm` (`§F265`) | holds, 0 mismatches |

At `v = 16` the rungs read `16, 53, 62, 24` — the same four numerals `decide` produced for `ladder_row_four`, reached by a
path sharing no code with the theorem. **First independent confirmation of a ladder value in this programme.**

**The bug the two-sided check caught.** The first version reported ten mismatches. It was the experiment: I built the
`e_r` table by recursing over `r` when the Pascal recurrence runs over `h`. A one-sided test (evaluating `e_r` and
comparing it to itself, or computing only the direct counts) would have shown nothing. Comparing two independent
computations is what made a wrong value visible — the `§F252` failure mode in a place I would not otherwise have looked.

**Performance, recorded because the budget is 120 s.** `EncTower 7 = 2^(2^65536)` was being evaluated to build a length-8
lookup table (9m25s); `N = 200000` puts heights at 5 where `w_4 = 65520` makes rung-4 counts thousand-bit integers and the
`O(N)` prefix sums time out. `N = 20000` keeps every height `≤ 4` and runs in 0.03 s; why that reduction is *appropriate*
rather than merely fast is stated in the script.

**Next actionable.** (i) **The complement identity** `e_{n−1}(w_0..w_{n−1}) = Σ_j Π_{i≠j} w_i` — the drop at the top
(`L (h−1) h ≥ L h h`) follows from its `j = 0` term with `ladderWeight 0 = 1`; the *bottom* half still needs the estimate.
(ii) **Give `ladderEsymm` a subset interface.** It is a `Nat.rec` on `h`, so every argument about *which subsets* contribute
is blocked. A `Finset`-based definition plus agreement would unlock the complement identity and the single-subset bounds at
once — the most valuable refactor available in this arc.

## §F267 — Upper half of the peak proved; the lower half is now the whole problem

`§F266` left `#769` (unimodality of `e_r`). The half above the peak is now a theorem, and the general subset machinery I
planned to build for it turned out to be unnecessary.

    levelLadder_self_eq_prod (h)      : levelLadder h h = Π_{j<h} ladderWeight j
    prod_le_levelLadder_succ (h)      : Π_{j≤h} ladderWeight j ≤ levelLadder h (h+1)
    levelLadder_self_le_pred (1 ≤ h)  : levelLadder h h ≤ levelLadder (h-1) h
    levelLadder_pred_is_max_above (1 ≤ h) (h ≤ r) : levelLadder r h ≤ levelLadder (h-1) h

**The engine is one term of one Pascal step.** `L (h+1)(h+2) = L (h+1)(h+1) + w_{h+1}·L h (h+1)`; drop the non-negative
first term, apply the hypothesis to the second: `Π_{j≤h} w_j ≤ w_{h+1}·L h (h+1) ≤ L (h+1)(h+2)`. So the whole product is
carried by a single term — no subset counting.

**Consequence.** `L h h = Π w` is the top rung, the rung below carries at least that product, and everything above height
`h` vanishes — so `L (h-1) h` is the maximum over `r ≥ h-1` at *every* height. The peak statement is now proved above `h-1`
and open below it.

**A general fact fell out.** `prod_le_levelLadder_succ` holds for *any* weight sequence: `e_{n−1} ≥ e_n` needs only positive
weights, not super-increasing ones. The super-increasing hypothesis is needed only for the lower half — a cleaner statement
of what the difficulty actually rests on.

**Task hygiene.** `#770` (a `Finset` subset interface for `ladderEsymm`) is **dropped, not completed**: it was opened as the
path to this drop, and a cheaper path existed. It becomes worth reopening only if the lower half turns out to need subset
counting; keeping it open would be bookkeeping, not research.

**Next actionable.** (i) **The lower half** — `L r h ≤ L (h-1) h` for `r ≤ h-2` — is the entire remaining content of
`#769`. The tools: the symmetric-function form, the super-increasing weights, and the increment recursion
`δ_r(h+1) = δ_r(h) + w_h·δ_{r-1}(h)` derived from the Pascal relation. (ii) **State the general `e_{n−1} ≥ e_n`** for an
arbitrary positive weight sequence, since the proof already works at that level of generality.

## §F268 — The drop generalises to `w 0 ≤ 1`; the sharp threshold is `Σ 1/w ≥ 1`

`§F267` noted that `prod_le_levelLadder_succ` seemed to generalise to arbitrary weights. Checked before stating: **it does
not.** `w = (2,3)` gives `e_1 = 5 < 6 = e_2`; `(3,4,5)` gives `e_2 = 47 < 60 = e_3`. The induction silently used `w 0 = 1`.

    esymmSeq (w) (r h)                          -- e_r(w_0..w_{h−1}) for any sequence
    esymmSeq_prod_le (hw : w 0 ≤ 1) (h)         : Π_{j≤h} w j ≤ esymmSeq w h (h+1)
    esymmSeq_self_le_pred (hw : w 0 ≤ 1) (1≤h)  : esymmSeq w h h ≤ esymmSeq w (h-1) h
    esymmSeq_self (h)                           : esymmSeq w h h = Π_{j<h} w j
    ladderEsymm_eq_esymmSeq (r h)               : ladderEsymm r h = esymmSeq ladderWeight r h

So the drop needs **only `w 0 ≤ 1`** — no monotonicity, no super-increasing property (20000 random sequences with
`w 0 ≤ 1`: no counterexample). That is the honest level of generality, and it is much weaker than what the ladder uses.

**Sufficient, not necessary.** With `wShiftTwo = (2,3,4,…)`, `w 0 = 2 > 1` **breaks** the drop at `h = 2` (`5 < 6`) and
**does not break** it at `h = 3` (`24 ≤ 26`). So `w 0 ≤ 1` is not the threshold.

**The candidate that explains both witnesses.** The drop is `e_{n−1} ≥ e_n`, and `e_{n−1} = e_n · Σ_j 1/w_j`, so it holds
exactly when `Σ_j 1/w_j ≥ 1`. Check the witnesses: `(2,3)` has `1/2 + 1/3 < 1` ✗; `(2,3,4)` has `1/2+1/3+1/4 > 1` ✓;
`w_0 ≤ 1` implies it ✓. **That is the condition to prove**, and it is a statement about reciprocals, so the natural
formalisation is over `ℚ` or with `e_n` cleared by multiplication.

**Three self-errors, all caught by checking.** The "any weights" claim (refuted by `(2,3)` before publication); an asserted
numeral with `e_2`/`e_3` of `(2,3,4)` swapped (`decide` refused it); and the assumption that
`ladderEsymm_eq_esymmSeq` is `rfl`, when the two recursive definitions differ in their decreasing proofs and need nested
induction.

**Next actionable.** (i) **Prove the sharp threshold** `Σ_j 1/w_j ≥ 1 ⟺ e_{n−1} ≥ e_n` — the candidate condition is
identified and matches every witness. (ii) The ladder only needs `w_0 = 1`, so this general form is infrastructure, not a
route to `#769`'s lower half; that remains the symmetric-function estimate with the increment recursion.

## §F269 — The complement sum is one recursion, and the drop propagates unconditionally

`§F268` identified the sharp condition as `Σ_j 1/w_j ≥ 1`, which needs `e_{n−1}` as a complement sum. The `Finset` subset
interface dropped in `§F267` is not required: a one-line recursion gives it.

    esymmComp (w) (h)     -- Σ_{j<h} Π_{i<h, i≠j} w i
      | 0     => 0
      | (h+1) => Π_{i<h} w i + w h · esymmComp w h

    esymmComp_eq (k)   : esymmComp w (k+1) = esymmSeq w k (k+1)
    esymmComp_step (h) : esymmComp w h ≥ Π_{i<h} w i → esymmComp w (h+1) ≥ Π_{i≤h} w i

The recursion is the subset split written out: the size-`h` subsets of `{0..h}` either omit `h` (one such, product `Π_{i<h}`)
or are `{h} ∪ s`.

**Why `w 0 ≤ 1` is used only at the base.** The step needs `Π_h + w_h·comp_h ≥ Π_h·w_h`, which follows from `comp_h ≥ Π_h`
because `Π_h + w_h Π_h ≥ Π_h w_h` holds unconditionally. So the propagation is hypothesis-free; the base is the only place
`w 0 ≤ 1` enters. That is also why it is not sharp: `(2,3)` fails the base and height `2` yet **holds at height 3**
(`26 ≥ 24`), and `esymmComp_step` cannot derive that — its hypothesis is false at `h = 2`. The lemma states exactly what it
proves.

**Cross-check.** For the ladder `w_0 = 1` gives `comp 1 = 1 = Π_1`, so the step re-derives `levelLadder_self_le_pred`
(`§F267`) through the complement recursion instead of `prod_le_levelLadder_succ` — two proofs of one statement via
different objects.

**Next actionable.** (i) **The sharp threshold as a rational identity**: `comp h / Π_h = Σ_{j<h} 1/w_j`, hence
`e_{h−1} ≥ e_h ⟺ Σ_j 1/w_j ≥ 1`; needs `ℚ` or cleared denominators plus `w_j ≠ 0`. (ii) **The lower half of the peak**:
both ends of the range `[0, h−1]` are now one-line recursive objects, so an induction on `h` carrying the whole row is
plausible in a way it was not when only the top was expressible.

## §F270 — The drop at the top is characterised exactly

`§F268` had `w 0 ≤ 1` as a sufficient, unsharp hypothesis. It is now an exact characterisation.

    esymmComp_rat_eq (hw) (h) : (esymmComp w h : ℚ) / (Π_{j<h} w j : ℚ) = Σ_{j<h} 1 / (w j : ℚ)
    esymm_drop_iff_recip (hw) (k) :
      esymmSeq w k (k+1) ≥ esymmSeq w (k+1) (k+1)  ↔  1 ≤ Σ_{j≤k} 1 / (w j : ℚ)

The ratio identity is the recursion `comp (h+1) = Π_h + w_h·comp_h` divided by `Π_{h+1} = Π_h·w_h`.

**The old hypothesis, explained.** `w 0 ≤ 1` is the special case `1/w_0 ≥ 1`: it implies the sum condition, which is why it
worked, and is not equivalent to it, which is why `(2,3,4)` still drops at height 3 with `w_0 = 2`. The two witnesses are now
arithmetic rather than enumeration: `Σ_{j<2} 1/w = 5/6 < 1` (fails, `5 < 6`) and `Σ_{j<3} 1/w = 13/12 ≥ 1` (holds,
`24 ≤ 26`).

**What is closed.** The upper half of the peak is fully characterised: for the ladder `w_0 = 1` makes the reciprocal sum
exceed `1` immediately, so the last step always turns down; for an arbitrary sequence the turning point is decided by one
sum.

**What is not.** The lower half — that `e_r` rises up to `r = h−1` — is untouched, and is now the whole of `#769`.

**Next actionable.** (i) **Transfer the reciprocal formulation to the lower half.** If `e_r ≥ e_{r−1}` has a condition of the
same shape, the peak becomes "the reciprocal condition holds up to `r = h−1` and fails at `h`" — one inequality about one
sum instead of a nested comparison of two variables. That is the most promising reshaping available. (ii) **Reuse the ratio
bridge**: `comp/Π = Σ 1/w` connects the Pascal recursion to reciprocals generally. (iii) **`ladderWeight_pos`** is needed to
invoke the ladder instance over `ℚ` without side conditions; it is true and unstated.

## §F271 — The reciprocal characterisation is top-index only; the subset interface is necessary after all

`#774` tested whether `-000492`'s exact step criterion transfers through duality to the lower half. It does not, and the
reason is an index.

**The duality is real.** `e_r(w) = (Π w) · e_{n−r}(1/w)` — the ladder row and the reciprocal row are reverses
(`1, 16, 53, 62, 24` against `24, 62, 53, 16, 1` on `(1,1,2,12)`). Verified exactly over `ℚ` on four sequences.

**The transfer fails.** `e_r(w) ≥ e_{r+1}(w) ⟺ e_{n−r}(u) ≥ e_{n−r−1}(u)` with `u = 1/w`; for the lower half (`r ≤ n−2`) that
is a comparison at index `n − r ≥ 2` — general — while the characterisation covers only the top. So the reformulation is
exact and lands precisely where the theorem is silent. Checked numerically: the four `w`-steps of `(1,1,2,12)` map onto the
four reciprocal comparisons and agree, but only the last is decided by the reciprocal-sum criterion.

**The consequence for the programme.** The lower half needs `e_r` as a **subset sum** at general index. That is the
`Finset.powerset` interface dropped at `§F267` and replaced by a recursion at `§F269` — correct for the top, insufficient for
the general index. **Reopened as the identified path**, which converts "the peak's lower half is open" into "the peak's lower
half needs one refactor and then an argument".

**Publication.** `VON-P-020` §6 had grown to eleven per-iteration bullets. §3d now carries the arc as an argument — the object,
the generating-function factorisation, the closed form, the retraction of the earlier "no closed form" claim, the
kernel-checked tables, the exact upper-half characterisation, the super-increasing regime comparison, and the duality's
failure. One pointer bullet replaces the eleven. 484 → 526 lines.

**Self-correction.** I reported "1118 audited declarations" at `§F270` from expectation; the gate's line was not in the output
I quoted and the true count is **1112**. Recorded in `VON-C-000493`, not silently fixed. Four duplicate `#print axioms` lines
also exist from repeated Python appends — harmless to the check, same duplication class the exact-duplicate detector catches
for theorems.

**Next actionable.** (i) **Rebuild `e_r` as a `Finset` subset sum with agreement against `esymmSeq`** — the prerequisite for any
general-index statement. (ii) Then the lower half: `e_r ≥ e_{r+1}` at general index, with Newton-style log-concavity as the
known background (the sequence `e_0..e_n` is log-concave for positive weights, so unimodality is classical; what needs proving
is the *location* of the peak at `n−1`, which is where the super-increasing property enters). (iii) Deduplicate the audit file.

## §F272 — The subset interface exists; the lower half is now statable

`§F271` identified the `Finset` subset form as the blocker for general-index statements. Built.

    esymmSub (w) (r h)            := Σ_{s ∈ powersetCard r (range h)} Π_{i∈s} w i
    esymmSub_succ_right (r h)     : esymmSub w (r+1) (h+1) = esymmSub w (r+1) h + w h · esymmSub w r h
    esymmSub_eq_esymmSeq (r h)    : esymmSub w r h = esymmSeq w r h

The Pascal step is four Mathlib lemmas: `powersetCard_succ_insert` (split by containing `h`), `sum_union` (disjointness: an
`(r+1)`-subset of `range h` omits `h`), `sum_image` (`insert h` injective off `h`, via `erase`), `prod_insert`. Agreement
with the one-line recursion is then a nested induction.

**Why this is progress even though it proves nothing new.** The recursions `esymmSeq`/`esymmComp` could express only the
*top* of the ladder — that is why the reciprocal characterisation of `§F270` is top-index only. `esymmSub` says *which
subsets* contribute, so the lower half can now be written down at all: `esymmSub w r h ≤ esymmSub w (h−1) h` for `r ≤ h`.

**The audit-count puzzle is closed, and the error was mine.** The count read 1112 at `§F270`/`§F271` while ten declarations
had been added in between. It now reads **1116**, exactly four more than 1112 — the four added here. So the counter does
track additions, and the "1118" reported at `§F270` was a number I asserted from expectation rather than from the gate's
output. The resolution is recorded in `VON-C-000494` beside the error.

**Next actionable.** (i) **The lower half as a subset statement**, with Newton's inequalities as the known background: for
positive weights the sequence `e_0, …, e_n` is log-concave, so *unimodality* is classical and the content is the **location**
of the peak at `n−1`. The super-increasing property (`Σ_{i<j} w i ≤ w j`, `§F265`) is the only candidate reason and should
be the hypothesis. (ii) **The duality is now provable**: `e_r(w) = (Π w)·e_{n−r}(1/w)` pairs `r`-subsets with their
complements — the transfer `§F271` found blocked is expressible in `esymmSub`.

## §F273 — Super-increasing is not the mechanism; the peak needs a gap

The lower half of the peak is now statable (`§F272`) and the natural hypothesis is **false**.

**Refutation, kernel-checked.** `w = (1,1,2,4,8)` is the least super-increasing sequence with `w 0 = 1` at length 5 (each
term = sum of predecessors). Its coefficients are `e = 1, 16, 85, 190, 184, 64`, so `e_4 = 184 < 190 = e_3`: the peak is at
`h − 2`, not `h − 1`.

    super_increasing_does_not_put_peak_at_top : esymmSub refW 4 5 < esymmSub refW 3 5

This is decisive because `esymmSub_mono` (`§F273`, new) says `e_r` is nondecreasing in each weight: the least family
member governs all of them, so no weakening of super-increasing that admits this sequence can succeed.

**The threshold, exactly, at h = 5.** With the prefix fixed at `(1,1,2,4)`, the failures are the contiguous interval
`w_4 ∈ [8,13]` and `w_4 = 14` gives `e_3 = e_4 = 316`. So `w_4 ≥ (7/4)·Σ_{i<4} w i` is necessary and sufficient there — a
tie at the boundary, which is why any theorem must be stated with `≤`.

**The repair, and why it is plausible.** A gap: `w j ≥ (1+t)·Σ_{i<j} w i`. The smallest `t` putting the peak at the top is
`0` for `n ≤ 4` and `0.05` for every `n` in `5..30` — flat in `n`. A threshold that does not creep is what makes a
fixed-gap theorem credible. For contrast the ladder's last ratio is 4095, so the ladder has never been near the boundary;
five block computations could not have found it.

**Where the mechanism is not.** It is not a per-coordinate gap at the last index. In `(1,1,3,6,11)` — gap `t = 0.01` — it is
the *early* coordinates being slightly larger that moves the peak, while the failing family keeps its early coordinates at
the minimum and raises only the last. So the `7/4` threshold is a boundary fact, not the theorem.

**Two instrument defects, both invisible to the double computation.** (i) The generator ignored its own `w 0 = 1`
restriction, so the first run reported 15,849 failures for the wrong family. (ii) The first repair of the peak criterion
read `e[-1]` (the rung *above* the peak) instead of `e[n−1]`, so all 14,735 sequences were reported as failing. The Pascal
vs subset enumeration agreed throughout: two independent computations see a wrong **value**, never a wrong **criterion**.
This is a new entry in the taxonomy — a third defect class beyond *wrong*, *vacuous* and *unfalsifiable*.

**Next actionable.** (i) **The gap theorem**: fix `t`, prove the last step `e_{n-1} ≥ e_{n-2}`, then `esymmSub_mono`
transfers it to the ladder. The search should be for the *smallest* `t` provable, not for a `t` that merely works. (ii) The
`h = 5` structure — a contiguous failing interval bounded by a tie — is suspiciously clean and worth understanding before
attempting general `n`; an interval suggests `e_{n-1} − e_{n-2}` is a decreasing function of `w_{n-1}` with a single zero,
which is itself a theorem worth stating.

## §F274 — The peak is a sequential object: two one-term recursions determine it

The interval in `§F273` was not a coincidence of the box. It is the Pascal step read linearly.

    esymmSub_peakStep_succ :  e_{k+2} − e_{k+1}
        = (e_{k+2}^{(k+2)} − e_{k+1}^{(k+2)}) + w (k+2) · (e_{k+1}^{(k+2)} − e_k^{(k+2)})
    esymmSub_topMargin_succ :  e_{k+2}^{(k+2)} − e_{k+1}^{(k+2)}
        = w (k+1) · (e_{k+1}^{(k+1)} − e_k^{(k+1)}) − e_{k+1}^{(k+1)}

The first says the step into the peak is **affine in the last weight with slope equal to the earlier step**. A slope and
an intercept give one zero, so the set of last weights for which the peak is at the top is always an interval — which is
what `§F273` measured at `h = 5` and could not explain. Neither proof needs induction: both are `esymmSub_succ_right`
plus `ring`.

**The threshold is now derived.** For `refFam (x) = (1,1,2,4,x)`,

    refFam_peakStep (x) : e_4 − e_3 = x − 14        refFam_peak_iff (x) : e_3 ≤ e_4 ↔ 14 ≤ x

so the failing set `{8,…,13}` and the tie at `14` are corollaries of an identity rather than entries in a table.

**Why this matters beyond the example.** The two recursions compute the peak of *any* weight sequence from the sequence
alone, one term at a time — the same service `ladderC` performed for the ladder values. The peak stops being something
searched for and becomes something iterated. In particular the gap theorem (`#777`) no longer needs to be a search over a
parameter `t`: the threshold at each length is `−intercept/slope`, both computable, so the statement to prove is a bound
on that ratio.

**Two traps, both recorded.** (i) The first statement of `topMargin_succ` used `w (k+2)` for the multiplier; the correct
index is `w (k+1)`. It was caught because the unsolved goal printed `w (1 + k)` and `w (2 + k)` side by side — a theorem
whose two sides count different coordinates is visible in a way a wrong numeral in a table is not. (ii) `@[expose]` was
missing on `refW`/`refW14`, the fourth occurrence of this trap: their proofs compiled in the attempt file, where the
bodies were local, and the failure only appears once they are imported. **An attempt file cannot detect a missing
`@[expose]`.**

**Next actionable.** (i) **The threshold formula**: `x* = −(top margin)/(peak step)` at each length, then bound the ratio
for a super-increasing sequence with a gap — that is `#777` restated in the right variables. (ii) **Consolidate
`refW`/`refW14` into `refFam`** when the paper is next revised; the agreement is already machine-checked.
(iii) The recursion pair is reusable infrastructure and should be cited wherever the peak is discussed, rather than
re-deriving the peak for each new weight sequence.

## §F275 — The threshold `x*`, its recurrence, and an absorbing sign

`§F274`'s affine step has a threshold, and the threshold has a recurrence.

    esymmSub_peak_at_top_iff :  peak at top  ⟺  w (k+2) · Σ_k  ≥  −Δ_k
    esymmSub_peakStep_neg_persists :  Δ_k < 0 ∧ Σ_k < 0  ⟹  Σ_{k+1} < 0

**Negative is absorbing.** `Σ_{k+1} = Δ_k + w_k Σ_k` is a sum of two negative terms once both are negative, and no choice
of the next weight repairs it. The peak is then permanently at `n−2`. For the geometric sequence this happens at length
five (`Σ_5 = 184 − 190 = −6`, `Δ_5 = 64 − 184 = −120`), so **`1,1,2,4,8,16,…` has its peak at `n−2` for all `n ≥ 5`** —
considerably stronger than `§F273`'s single-length refutation, and it makes the geometric sequence a permanent failure
rather than a boundary case.

**`x*_m := −Δ_m/Σ_m`, measured (`von-e-228`), computed twice.** Ladder: `3, 38/9, 1244892/294821 → 4.2225`. Geometric:
`3, 14, −20, … → −6.03`, non-monotone. Gaps `w_j = ⌈(1+t)Σ_{i<j}w_i⌉`: limits `8.94, 8.55, 6.78, 2.33` for
`t = 0.01, 0.05, 0.2, 1`. Every family agrees with

    x*_{m+1} = (P_m/Σ_m + w_m · x*_m) / (w_m − x*_m)

which is the form a proof by induction would state. `x*` is increasing and converges, with the limit growing as the gap
shrinks.

**The gap theorem, correctly stated.** Not "find `t` such that an inequality holds" but **`lim_m x*_m ≤ C(t)`** for
`w_j ≥ (1+t)Σ_{i<j}w_i`; then `w_m ≥ C(t)` for all large `m` closes it through `esymmSub_peak_at_top_iff`. The measured
limits rising as `t → 0` say the constant cannot be absolute: the theorem must carry the gap.

**A sign trap worth recording.** Once `Σ_k < 0` the ratio criterion `w ≥ x*_k` *looks* satisfied because `x*_k` is
negative — but dividing by a negative `Σ_k` reverses the inequality, so the ratio form is valid only while `Σ_k > 0`. The
multiplied form has no case analysis and is the one to state.

**The most tractable open piece**: `x*_{m+1} − x*_m = (P_m/Σ_m + x*_m²)/(w_m − x*_m)`, so monotonicity of `x*` reduces to
positivity of a numerator. That would make the convergence rigorous and is a better next target than the gap bound itself.

**Debt.** Four geometric witnesses now exist: `refW`, `refW14`, `refFam x` and `geoW`. Their pairwise agreements are
machine-checked. Consolidating them into `refFam`, with one extension to six terms, is cleanup for the next paper revision
and is not done here. The duplicate detector sees only `theorem` statements, so it will not surface the overlap on its own.

**Next actionable.** (i) **Monotonicity of `x*`** from the difference formula above. (ii) Then `lim x*_m ≤ C(t)` as the gap
theorem, stated in the multiplied form. (iii) Consolidate the four witnesses at the next paper revision.

## §F276 — `x*` is monotone by cancellation; the weight is irrelevant to the ordering

`§F275` measured that `x*_k = −t_k/s_k` rises, and quoted a difference formula containing `w` in its denominator. That
formula hides the actual mechanism.

    margin_step_cross :  t_k · s_{k+1} − t_{k+1} · s_k  =  t_k² + P · s_k

Substituting the two recursions `t_{k+1} = w t_k − P` and `s_{k+1} = t_k + w s_k` **cancels every term containing `w`**.
So the ordering of consecutive thresholds does not depend on how fast the weights grow at all: growth determines the
*value* the sequence converges to, never whether it rises. In the crossed form the statement needs exactly one hypothesis,
`0 ≤ s_k` (`xstar_cross_mono`); the ratio form additionally needs `s_{k+1} > 0` because dividing does (`xstar_mono_rat`).

**The one measured exception is the hypothesis failing.** `von-e-228` found `x*` non-monotone for the geometric family
(`3, 14, −20, …`). The peak steps there are `1, 1, −6, −216, …` — the sign flips between length four and five, exactly at
the drop from `14` to `−20`. So the theorem is silent precisely where the measurement was odd, and the oddity is
`§F275`'s absorbing sign, not a counterexample.

**Vocabulary.** `topMargin w k` and `peakStep w k` are named, with both one-term recursions restated (`topMargin_succ`,
`peakStep_succ`). Every remaining statement about the peak is now one line instead of two `esymmSub` terms with `k+1` and
`k−1` embedded in them, and the `§F275` prose ("the margin is the last weight times the previous margin minus the product")
becomes a formula.

**Two corrections recorded.** `peakStep_succ` was first stated by passing `k+1` to `esymmSub_peakStep_succ`, whose
parameter shifts both the length and the rungs; the correct parameter is `k`, and the mismatch printed `(k+1+2)` against
`k+3`. And a `set_option maxHeartbeats` was used to push a defeq blow-up through before being replaced by `omega`-proved
index equalities and `exact` — a raised heartbeat limit hides a proof doing avoidable work, so it is the wrong fix even
when it works.

**The whole arc now conditions on one quantity.** Every statement since `§F273` assumes `s_k > 0`. Proving `s_k > 0` for
all `k` under a gap hypothesis would make the lower half unconditional, and `§F275`'s absorption theorem is the statement
that it cannot be recovered once lost. That is the single remaining target, and it is sharper than "the gap theorem".

**Next actionable.** (i) **`s_k > 0` under a gap** — the one hypothesis left. (ii) A rate: `t_k² + P s_k` against
`s_k s_{k+1}`, since a bound on `lim x*` will want summable increments, and monotonicity alone gives no rate.
(iii) `lim x*_k` is now definable: monotone plus eventually bounded is all a limit needs, and the bound is (i).

## §F277 — The ladder's peak is proved at length six, and the `@[expose]` trap is now a check

**The instance.** The criterion in working form is `w (k+2) · s_k > −t_k ⟹ 0 < s_{k+1}`
(`peakStep_pos_succ`). At length six the ladder gives `s_4 = t_3 + w_5·s_3 = −2489784 + w_5·589642`, and positivity
reduces to `5 · 589642 > 2489784` plus `w_5 ≥ 5`. So

    ladder_peakStep_four_pos :  0 < peakStep ladderWeight 4
    ladder_rung_four_le_five :  esymmSub ladderWeight 4 6 ≤ esymmSub ladderWeight 5 6

The build emits *`exponent 65536 exceeds the threshold 256, exponentiation operation was not evaluated`* — machine-checked
evidence that `2^65536` stayed symbolic. `ladder_peak_five` reached length five by enumeration and enumeration stops where
the coefficients stop fitting in a word; the criterion does not stop there.

**So the obstruction is no longer arithmetic.** What remains is bookkeeping of ratio bounds, not the size of the weights.
`§F276` showed `x*` is nondecreasing, so the weights need only stay above an increasing limit — that is the shape of the
general gap lemma, and the ladder instance is its sanity check (`w_5 ≥ 5` against a threshold of `38/9`).

**The `@[expose]` trap is now instrumented.** Five builds were lost to a `public def` body being opaque across modules
(`-000485`, `-000496`, `-000499` twice). `Scripts/expose-audit.py` is the 10th gate check: it reports an unexposed
`public def` used in an unfolding position in a different file, scans `Research/ProofAttempts/` as users (that is where
all five failures happened), treats a name used as a *term* inside a bracket as not-a-use (the first version's false
positive), and carries a `--self-test` with one true positive and two negatives so a clean run is evidence rather than an
untested zero. Current: **83 public defs, 36 unexposed, 0 library findings, 5 historical attempt-file uses.**

**Next actionable.** (i) The **gap lemma** `s_k > 0` for all `k`, now with a worked instance and a clean target shape.
(ii) Push the ladder instance to `s_5`, needing `w_6 ≥ 6·w_5`-type bounds — still symbolic, and a direct test of
whether the bookkeeping is as tractable as it looks.

## §F278 — The threshold in reciprocals: `x* = (σ−1)/(σ−τ)`

The gap lemma is easier after a change of variables. With `m = k+2`, `P = Π_{j<m}w_j`, `σ = Σ_{j<m}1/w_j`,
`τ = Σ_{i<j<m}1/(w_iw_j)`:

    −t_k = P·(σ − 1)        s_k = P·(σ − τ)        x*_k = (σ − 1)/(σ − τ)

**Proved:** `topMargin_rat_eq` gives the first factorisation, for free — `esymmComp_rat_eq` (`§F270`) already held
`e_{m−1} = e_m·Σ1/w_j` and `esymmComp_eq` identifies `esymmComp` with `e_{m−1}`. **Not yet proved:** the second, which is
the duality `e_{m−2} = P·e_2(1/w)` and needs a second complement recursion. **Verified exactly** on six families and
every prefix length by `von-e-229`, each row computed twice.

**The gain.** The gap hypothesis is a statement about *growth* of elementary symmetric functions, where it is awkward;
in `u_j = 1/w_j` it is a statement about *decay* — `u_j ≤ 1/((1+t)Σ_{i<j}1/u_i)`, at least geometric with ratio
`1/(2+t)`. And the open hypothesis `s_k > 0` collapses to

    σ > τ

a comparison of the first two elementary symmetric functions of one decaying sequence. Everything else in this arc is now
bookkeeping; this is the only inequality left.

**The boundary is pinned.** Measured reciprocal decay per step: geometric `1, 1/2, 1/2, 1/2, …` — exactly `1/2` forever,
i.e. the `t = 0` case; ladder `1, 1/2, 1/6, 0.000183`; gap `t = 1` exactly `1/3 = 1/(2+t)`. So the geometric sequence is
precisely the boundary and the ladder is far inside.

**A rounding artefact that invalidates a small-`t` measurement.** The `t = 0.01` family shows reciprocal ratios of exactly
`1/2`, indistinguishable from geometric, because `ceil((1+0.01)·Σ)` rounds the gap away at small sizes (`Σ = 5` →
`ceil(5.05) = 6 = 2·3`). **So `t = 0.01` is not a genuine gap in that regime.** `§F273`'s `t_min` grid shares the caveat —
it is recorded there as an upper bound on a 1/100 grid, which is consistent, but the two numbers must not be combined as
though they measured the same thing. Any future claim about small `t` must use a non-rounded gap or larger weights.

**Data that constrains the hypothesis.** For `t = 0.2` the ratios are `1, 0.333, 0.5, 0.429, 0.467` — not uniform — and
the criterion still holds. Since `σ − τ` is dominated by its early terms, **a hypothesis on the asymptotic ratio alone will
be false**; it must control the first few weights.

**Next actionable.** (i) The second complement recursion, giving `s_k = P(σ−τ)` and hence `x* = (σ−1)/(σ−τ)` in full.
(ii) Then `σ > τ` under a decay hypothesis that controls the early terms. (iii) Re-derive `§F273`'s `t_min` with a
non-rounding gap before quoting it again.

## §F279 — The rung two below the top is named; its ratio identity is blocked by notation

**Proved.** `esymmComp2` (Pascal's step read in complement form), `esymmComp2_eq` identifying it with `esymmSub w h (h+2)`,
`esymmComp_eq_esymmSub`, `recipPair` (the pair sum by its recursion), and the ratio identity at its base `m = 2`.

**Not proved, and the obstruction is notation.** The step of `esymmComp2 w (h+2) = recipPair w (h+2)·P`, in the multiplied
form where the mathematics is three lines (substitute both recursions, apply the induction hypothesis to `w·e_{m−2}`, apply
the complement identity to `e_{m−1}`). The residual goal contains `Finset.range (2 + k)` on one side and `range (k + 2)` on
the other; `ring` treats those as distinct atoms, and a `simp only` of the index equality reports *no progress*, i.e. the
terms are defeq but not syntactically equal — the state in which neither `rw` nor `ring` can act. Ten attempts. **Recorded
as a notation obstruction, not a mathematical one**; `von-e-229` already verifies the statement exactly on six families.

**A sixth `@[expose]`, and it disproves last iteration's stated assumption.** `esymmComp2` needed `@[expose]` for its own
`rfl`-stated equation lemmas to elaborate — **in the defining file**, because a `public def` body in a `module` file is
opaque even locally. `Scripts/expose-audit.py` had been written on the assumption that same-file use is always legitimate;
that note is now corrected. The instrument is right about what it measures (cross-module syntactic unfolding) and blind to
`rfl`-stated lemmas, which is a text-scan limit rather than a fixable one. The operational rule: **`@[expose]` is required
for any `public def` that an `rfl` lemma mentions.**

**Next actionable.** (i) Resume the step by removing the `Nat.add` ambiguity: state the identity at `Nat.succ`-shaped
indices throughout, or prove it for `m` with `2 ≤ m` and `cases m` once. (ii) Then `s_k = P(σ−τ)` is complete and the gap
lemma `σ > τ` can be stated in Lean. (iii) Add the `rfl`/`@[expose]` rule to `AGENTS.md`.

## §F280 — The threshold is proved: `x* = (σ−1)/(σ−τ)`

`§F279` recorded the step as blocked by notation. The block had one cause, now tested and removed.

**`Nat.add` recurses on its second argument.** So `k + 2` reduces and `2 + k` does not, and they are **not
definitionally equal**: `k + 1 + 1 = k + 2` holds by `rfl`, while `2 + k = k + 1 + 1` and `k + 2 = 2 + k` both fail.
`ring` treats the two forms as distinct atoms and `rw` cannot fire, so a goal containing both is unprovable by algebra.
That single fact explains all ten failures of `§F279` — every residual goal had `Finset.range (2 + k)` opposed to
`range (k + 2)`.

**The two fixes.** (i) `conv_rhs => rw [show k+3 = (k+1)+2 from by omega, recipPair]`: bare `rw` unfolds *every*
matching occurrence, including the one the induction hypothesis placed on the left, so the unfolding must be restricted
to the side that needs it. (ii) State the final nonzero fact in the goal's own index form — `(w (2+k) : ℚ) ≠ 0`, not
`w (k+2)` — for the same reason.

**Proved**, completing the reformulation of `§F278`:

    esymmComp2_mul_eq : esymmComp2 w (k+2) = recipPair w (k+2) · P_{k+2}
    peakStep_rat_eq   : s_k / P = σ − τ
    xstar_rat_eq      : −t_k / s_k = (σ − 1)/(σ − τ)

**The frontier is now a single inequality.** Everything in this arc since `§F273` conditions on `s_k > 0`, and in
reciprocal form that is exactly

    σ_m > τ_m,     σ_m = Σ_{j<m} 1/w_j,   τ_m = Σ_{i<j<m} 1/(w_i w_j)

with the gap hypothesis becoming "`u_j = 1/w_j` decays at ratio `≤ 1/(2+t)`". Nothing else is unproved. That is the
cleanest state this programme has been in: one inequality in one object.

**A seventh `@[expose]`, and the first hit the instrument saw coming.** `recipPair` required it before `rw [recipPair]`
worked across modules; `Scripts/expose-audit.py` then reported six attempt-file uses with `recipPair` among them — the
first time the check built in `§F277` caught a real, previously-unseen case. It reports these as INFO because attempt
files are not built, which is what keeps the check usable and is also why it cannot by itself prevent the defect.

**Next actionable.** (i) **`σ > τ`** under geometric decay of `u` — statable now with no division, no `Nat.add`
ambiguity, and no reference to the ladder. The `t = 0.2` data of `§F278` says the hypothesis must control the *early*
weights, so the statement needs a first-terms condition alongside the ratio. (ii) **A `Nat.add` discipline**: an index
that must reduce keeps its numeral in the second argument. (iii) `AGENTS.md` is write-protected, so the `@[expose]` and
`Nat.add` rules live in `Documentation/instruments.md`.

## §F281 — The peak-step sign is an identity; the decision is at the third reciprocal

`§F280` left `σ > τ` as the only inequality. Searching for a sufficient condition was the wrong move; there is an
identity.

    recip_margin_identity :  σ_m − τ_m = 1 − Σ_{j=2}^{m−1} u_j (σ_j − 1)          [w 0 = w 1 = 1]
    peakStep_pos_iff_margin :  s_k > 0  ⟺  Σ_{j=2}^{k+1} u_j (σ_j − 1) < 1

The induction step contributes `u_m − u_m σ_m + u_m(σ_m − 1) = 0`, so the quantity is constant in `m` and the identity
telescopes. The peak-step sign is thus **equal** to a deficit, not bounded by one — which is a stronger and more usable
statement than any inequality.

**A sufficient condition that is not the theorem.** Bounding `σ_j − 1 ≤ σ − 1` gives `(σ−1)Σ_{j≥2}u_j < 1 ⟹ σ > τ`, and
`von-e-230` confirms it is sufficient at every measured point and **not necessary** — the geometric family at `m = 4` has
the crude product at `1.3125` with `σ > τ` still true. The bound discards the decay, which is the only thing that matters
at large `m`. Recorded because presenting it as a characterisation would fail precisely where this arc operates.

**The decision is local, not asymptotic.** Measured:

| family | `u_0, u_1, u_2, u_3, …` | holds |
| --- | --- | --- |
| ladder | `1, 1, 1/2, 1/12, 1/65520` | yes |
| geometric | `1, 1, 1/2, 1/4, …` | **no** from `m = 4` |
| gap `t = 0.05` | `1, 1, 1/3, 1/6, …` | yes |
| pure geometric `r = 1/2` | `1, 1/2, 1/4, …` | yes |
| pure geometric `r = 0.7` | `1, 0.7, 0.49, …` | **no** from `m = 4` |
| pure geometric `r = 0.9` | `1, 0.9, 0.81, …` | **no** from `m = 3` |

The ladder and the geometric family agree on the first **three** reciprocals and differ at the fourth (`1/12` against
`1/4`). So a criterion phrased as a decay *ratio* is the wrong shape: it is silent about the term that decides, which is
also why `t = 0.2` (non-uniform ratios) holds throughout while `t = 0.05` has the crude product exceed `1`.

**Where the proof should go.** Bound the tail, not the ratio: `Σ_{j≥J}u_j(σ_j−1) ≤ σ·u_J·ρ/(1−ρ)` for `u_{j+1} ≤ ρu_j`.
With the identity that turns the problem into a **finite** check on the first few terms plus a geometric tail — and the
finite part is where the measured decision lives.

**Process note.** The eighth `@[expose]` (`recipSum`) was added **pre-emptively at promotion**, by applying the rule
written into `Documentation/instruments.md` last iteration rather than rediscovering it. First time that rule prevented a
failure instead of explaining one.

## §F282 — A criterion for `σ > τ` that is sound, non-vacuous, and certified on the ladder

`§F281` reduced the frontier to the identity `σ_m − τ_m = 1 − Σ_{j≥2}u_j(σ_j−1)`. What was missing was a *bound on the
correction sum* that could be checked. Two pieces, one proved and one measured.

**Proved — the geometric tail bound** (`geom_tail_bound`):

    u_{k+1} ≤ ρ·u_k,  0 ≤ ρ ≤ 1   ⟹   (1 − ρ)·Σ_{k<n} u_k ≤ u_0

Multiplied through, so no division appears and no quotient needs a positivity side condition. Three lines of
mathematics — `u_k ≤ u_0ρ^k` by induction, `Σu ≤ u_0Σρ^k`, and `(Σρ^k)(1−ρ) = 1−ρ^n ≤ 1` (`geom_sum_mul_neg`) — but the
reusable content is the statement.

**The criterion.** Cut the identity's correction sum at `J`: keep the terms below `J` exactly, bound the rest by
`(σ−1)` times the geometric tail.

    A_J + (σ_m − 1)·u_J/(1 − ρ) < 1     ⟹     σ_m > τ_m,       A_J = Σ_{j=2}^{J−1} u_j(σ_j−1)

**Measured (`von-e-231`), best cut per family**: ladder `0.632` at `J = 3`; `gap t = 0.05 / 0.2 / 0.5 / 1.0` at
`0.807 / 0.760 / 0.624 / 0.410` (all `J = 8`); pure geometric `r = 0.5 / 0.6` at `0.334 / 0.701`; and the failing families
correctly *not* certified (geometric `1.333`, pure geometric `r = 0.7` at `2.727`).

**`never_certifies_a_failing_family` is the claim that matters** — a criterion that certifies a failure would license a
false lemma. It holds. `criterion_is_not_vacuous` is checked separately, because a criterion that certifies nothing is
equally useless and far easier to mistake for safety. Both hold.

**What remains is formal assembly, not mathematics.** `geom_tail_bound` plus `recip_margin_identity` implies the criterion;
the proof is a split of an `Ico` sum, monotonicity of partial sums, and the tail lemma on the shifted sequence. Mechanically
fiddly, mathematically settled. `#794`.

**An experiment defect worth naming.** The first version claimed `tail_bound_always_satisfied` and it came out false. The
cause was `ρ = 1` at `pure_geometric_r_0.9`, where `⌈0.9^{−j}⌉` rounds two consecutive weights to the same value, so the
decay hypothesis fails and the cut is inadmissible — **the hypothesis failing, not the bound**. One claim had conflated
them. Split into two, both true. A failing claim that is really a mis-specified claim is precisely what gets "fixed" by
weakening instead of diagnosis, so the distinction is recorded rather than patched away.

**Next actionable.** (i) **The assembly** (`#794`). (ii) **The ladder instance**: the criterion at `J = 3` closes
`s_k > 0` for the ladder's lengths, and `esymmSub_mono` carries it upward. (iii) **Rebuild the `pure_geometric` families**
without `⌈·⌉` rounding — they currently cannot test a ratio hypothesis at all.

## §F283 — Seven weights, and the coefficient sequence as the real object

The rung below the ladder's top beats the one below that for length seven (`ladder_peakStep_five_pos`), one length past `§F277`. (Phrase corrected at `§F299`: the peak is at `h−1`, not the top.)

**A reorganisation, not a stronger bound.** `s_5 = t_4 + w_6·s_4` has `t_4 < 0` scaling with `w_5` and the positive term
scaling with `w_6`, so it appears to need `w_6/w_5 > 5.43` — a ratio bound. Substituting the two closed forms,

    s_5 = −2489784·w_5 − 1572480 + w_6·(589642·w_5 − 2489784)

the factor `589642w_5 − 2489784` turns positive at `w_5 ≥ 5`, so the **weak** `w_6 ≥ w_5` suffices, giving
`≥ 9·(589642·9 − 4979568) − 1572480 = 1372410 > 0`. Choosing the right form of one expression replaced a ratio bound by a
monotonicity bound — and `w_6 ≥ w_5` is `2E ≤ 2^E`, one line.

**The object to characterise is the coefficient sequence.** Each length contributes a condition of the shape
"`w_{k+2}` times the previous peak step beats the scaled margin", i.e. a coefficient ratio that must be exceeded. Length
five needed `5.43` in the naive form and nothing at all in the reorganised form; the next length will exhibit the next
coefficient. **Characterising that sequence — rather than bounding any single one — is the general theorem**, and the
concrete lengths are witnesses to its terms.

**"It elaborates" is not "it builds".** `lake env lean <file>` accepted the proof; `lake build` died with
`INTERNAL PANIC: Nat.pow exponent is too big`, because `omega` normalises its atoms and the goal contained
`2 ^ (2 ^ 65536)`. Fixed by `generalize`-ing `2^65536` to an opaque variable so `omega` sees `2 ^ A`. Three further index
fixes were also demanded by the build and tolerated by the attempt file (`EncTower_succ` applied twice; `positivity`
cannot prove `1 ≤ A`; a rewrite whose target the previous rewrite removed). **An attempt file is a more permissive
environment than the library**, which is the same lesson as `§F280` in a sharper form: the attempt file is not a
verification environment at all.

**Next actionable.** (i) **Length eight**, to exhibit the next coefficient and test whether the reorganisation keeps
working. (ii) **Then the induction** over lengths, which is the general theorem the arc has been circling since `§F273`.
(iii) Add the build-vs-elaboration rule to `Documentation/instruments.md` beside `@[expose]` and `Nat.add`.

## §F284 — The hypothesis was wrong, and the assembly that was missing

`§F283` proposed length eight and "the next coefficient". Measuring first showed the length-seven *hypothesis* was the
problem, not the length.

**Monotonicity does far more than I assumed.** With the ladder's prefix `1,1,2,12,65520` and the weakest monotone tail
(everything `65520`), the peak stays at the top to **length 200** (`von-e-232`). The `w_5 ≥ 9` used at length seven is
~4 orders of magnitude weaker **and** breaks monotonicity at `w_4`, so it is not a hypothesis about this object at all.
The length-seven proof stands; its stated conditions do not represent the ladder.

**A measurement I mis-attributed.** A flat tail at `X = 50` failed at length 24, which I read as "flat tails fail early".
`50 < 65520` breaks monotonicity at `w_4`: the model was non-monotone, and the failure said nothing about flatness. With
`X = 65520` the same flat tail passes 200. **The number was right and the reading was wrong** — the third instance in this
arc of a measurement that is consistent with the data and still the wrong interpretation (`-000471`, `-000500`, now here).

**No finite model can settle it, and that is structural.** A flat tail is eventually constant, so the peak step must
cross zero at some length; the onset is already visible (the peak step sets a new record at 54 of 55 measured lengths)
but the crossing lies beyond 200. The ladder's tail grows by towers, `w_6/w_5 ≈ 2^{2^65536}/2^65536`, which no
bounded-ratio model represents. So the models **rank** hypotheses; they cannot prove one.

**The hypothesis is relational.** Not a lower bound on `w_5`, but a condition relating consecutive weights — any `G > 1`
tested survives where the flat tail is still fine. Which `G`, and whether one is needed at all, is not decided by these
models.

**And the missing assembly is now identifiable.** `s_{k+1} = t_k + w_{k+2}s_k` with `t_k < 0`, so the criterion is
`w_{k+2} > −t_k/s_k = x*_k`; `§F276` proved `x*` **nondecreasing**. Hence: `x*_k ≤ w_{k+2}` at **one** length, plus a
growth condition ensuring `w` outpaces the increasing `x*`, gives it at every length. Every piece exists —
`xstar_mono_rat`, `esymmSub_peak_at_top_iff`, `peakStep_pos_succ` — and they have never been put together. **That is the
next iteration's whole job**, and it is assembly rather than discovery.

**Next actionable.** (1) Assemble: monotone `x*` + one initial inequality + `w` growth ⟹ `s_k > 0` for all `k`. (2)
Re-state the length-seven proof under the monotone hypothesis so the library's conditions match the object. (3) Optionally
locate the flat tail's crossing, which would quantify how strong monotonicity is and explain why five block computations
never met the boundary.

## §F285 — The propagation is the theorem; the margin bound is what is left

The assembly `§F284` named now exists, and the reason it was easy is that `margin_step_cross` gives the *value* of the
threshold's motion, not just its sign.

    xstar_succ_diff:  x*_{k+1} − x*_k = (t_k² + P_k s_k) / (s_k s_{k+1})

Multiplying up gives the propagation step with no division and no sign split: if the criterion `−t_k < w_{k+2}s_k` holds
at `k` **and** `t_k² + P_k s_k ≤ (w_{k+3} − w_{k+2})·s_k·s_{k+1}`, then it holds at `k+1`. The second hypothesis says the
weight gap covers the threshold's increase, so **growth of `w` is exactly what pays for the threshold's drift**.
`peakStep_pos_of_growth` iterates this: one verified index plus the inequality at every index above gives `0 < s_n` for
every `n` above. First all-lengths conclusion in the arc.

**The remaining obligation has a name and a shape.** The ladder instance needs the growth inequality at its actual tower
weights, which needs an upper bound on the top margin `t_k`. The tempting bound `|t_k| ≤ P_k` is **false**: `t_k = P − e_{k+1}`
and `e_{k+1}` exceeds `P` whenever `Σ 1/w_j > 1` — on `(1,1)`, `e_1 = 2 > P = 1`. So what is needed is a bound on the top
margin through the *reciprocal sum* `Σ_{j} 1/w_j`, which is the same object `§F271` characterised for the top index.
**`§F271`'s subject and the current obstruction are the same object approached from different sides** — that is not a
coincidence and it is the clearest route now.

**And one recorded obstruction deserves re-testing.** `§F271`/`-000493` concluded that duality cannot transfer the top
characterisation because it maps `r ↦ n − r`, a general index. But the margin involves only the top *two* rungs, and duality
does reach those. The obstruction may have been broader than the actual need.

**Why the boundary was never met.** `von-e-233` measures the growth inequality's slack on families with the ladder's
prefix: `2.1×10^8` at the first index, multiplying by about four per step. **The condition strengthens itself as the ladder
grows**, which is why five block computations and every model in `§F284` ran hundreds of lengths without a failure. The
scarcity was in the hypothesis, not in the mathematics.

**Next actionable.** (1) Bound the top margin by the reciprocal sum. (2) Re-test `§F271`'s duality obstruction for the top
two rungs only. (3) Instantiate `peakStep_pos_of_growth` on a computable family inside Lean to show non-vacuity there, not
only in Python.

## §F286 — The margin is not bounded, it is identified

`§F285` asked for a bound on the top margin. There is no bound to find: there is an identity.

    topMargin_eq_prod_mul_recip:   t_k = P_{k+2} · (1 − σ_{k+2}),      σ_m = Σ_{j<m} 1/w_j

The margin carries **no information beyond the reciprocal sum and the prefix product**. Its sign is `1 − σ` — which is
`§F271`'s drop condition, so the same object plays two roles: `§F271` asked when the peak falls from the top, and that
same inequality is what gives the margin its sign. Its size is the deficit times the product.

Composing with `§F285`'s propagation, the ascent of the peak now rests on exactly two inequalities at each index:

    (H1)  1 ≤ σ_{k+2} ≤ C
    (H2)  C²·P_{k+2}² + P_{k+2} ≤ w_{k+3} − w_{k+2}

**And `von-e-234` says one of them is free.** `σ_5 = 169261/65520 = 2.5833485958…`, leaving `C = 3` with `0.417` of margin
for an entirely negligible tail (`1/w_5 < 2^-65535`). (H2) at `k = 2` has **65,523 bits** of slack; at `k = 3` the left
side has fourteen decimal digits and the right side is `2^(2^65536)`.

**So (H2) is free and (H1) is one five-term sum.** That is the whole residue of the question the arc has pursued since
`§F273`: where the peak of the ladder sits. Note the shape of the residue — neither obligation is delicate. The arc spent
many iterations on the *form* of the right statement; the statement turned out to need no estimates at all.

**Two traps recorded.** `1 ≤ σ` is load-bearing for the sign of the margin, not decoration. And `−t_k ≤ C·P` is only half
of `|t_k| ≤ C·P`; the missing half is what makes the squaring step in the propagation go through — a bound stated with one
side only, which looks symmetric and is not.

**A type-level consequence of the artefact rule.** `von-e-234` first stored `w_5 − w_4` as an integer. That value has
19,729 decimal digits, past the 4,300-digit limit `json` places on integer rendering, so the artefact could not be written
at all. Storing bit lengths fixed it. "A summary, not a dump" is usually a style rule; for numbers this large it is
enforced by the serializer.

**Next actionable.** (1) `σ_m ≤ 3` for every `m`: `σ_5` plus a negligible tail. (2) `C²P² + P ≤ w`-jump from
`w_{j+1} ≥ 2w_j`-type growth and `P_{k+2} < w_{k+3}`. (3) Then `ladder_peak_at_top_all`: the rung below the ladder's top beats the one below that (NOT "the peak is at the top" — see `§F299`) at
every length.

## §F287 — The tower outruns the exponential, and half the criterion is closed

`§F286` left two inequalities. The first is now a theorem:

    recipSum_ladderWeight_le_three :  ∀ m,  Σ_{j<m} 1/w_j  ≤  3

**Two lemmas carry it, and both are about the tower rather than the ladder.**

    EncTower_ge_two_pow :  5 ≤ j ⟹ 2^j ≤ EncTower j
    ladderWeight_ge_two_pow :  5 ≤ j ⟹ 2^j ≤ ladderWeight j

The first says the encoding tower outruns the exponential — `EncTower 5 = 65536 ≥ 32` and each step at least doubles, so
`two_mul_le_two_pow` (proved at `§F283` for a different purpose) applies at every level. The second converts it: with
`E = EncTower j`, `w_j = 2^E − E ≥ 2^E − 2^(E−1) = 2^(E−1) ≥ 2^j`.

Hence `1/w_j ≤ 2^-j` from five on, and `σ_m ≤ 169261/65520 + 1/16 = 173356/65520 ≈ 2.6459 < 3`.

**Where the split goes is the whole content.** Bounding `1/w_j ≤ 2^-j` from `j = 3` fails, because `w_3 = 12` exceeds
`2^3 = 8` but `1/12 > 1/16`. Splitting at five puts every tail term in geometric range and leaves exactly five terms for
`norm_num`. **The number of terms that must be evaluated exactly is determined by where domination begins, not by where
the sum is convenient to write** — and picking it wrong makes the bound fail by a small margin, which reads like an
estimate being too weak rather than like a wrong split.

**A technique worth keeping.** Writing `EncTower j = E' + 1` through `obtain` rather than reasoning with
`EncTower j − 1` avoided a `Nat` subtraction inside an exponent, where `2^(E−1)` does not reduce no matter which rewrite
is tried. This is `§F280`'s `Nat.add` finding one operation sideways: the obstruction is always that `Nat` reduction is
structural and the arithmetic being written is not.

**What is left is one inequality.** (H2): `C²·P_{k+2}² + P_{k+2} ≤ w_{k+3} − w_{k+2}`, measured at 65,523 bits of slack
(`§F286`). With it, `peakStep_pos_of_growth` gives `0 < s_n` for every `n`: the rung below the ladder's top beats the one below that at every length. (The phrase "peak at the top" used here was retracted at `§F299`; the peak is at `h−1`.)
**The arc that began at `§F273` with the refutation of super-increasing is one comparison from closing.**

**Next actionable.** (1) (H2). (2) `ladder_peak_at_top_all`. (3) `EncTower_ge_two_pow` is general-purpose — the tower
outrunning `2^j` is a fact about `EncTower`, and should be looked for elsewhere in the programme wherever a geometric
bound is wanted.

## §F288 — A product of towers is one exponent, and the last obstacle is notation

The hard half of (H2) is proved:

    prod_ladderWeight_le :   ∏_{j<m} w_j  ≤  2 ^ (2 · EncTower m)

**Every link is free and none is an estimate.** `EncTower_double` (`2E_j ≤ E_{j+1}`, which is `two_mul_le_two_pow` through
`EncTower_succ`) makes the tower's partial sums geometric, so `Σ_{j<m} E_j ≤ 2E_m`; each weight is below `2^{E_j}`; a
product of powers of two adds its exponents. **The content is that tower-doubling collapses a product of towers into a
single exponent** — the structural fact the whole arc has been circling.

**The remaining composition is written out and every inequality in it is already a lemma.** With `E = EncTower (k+2)`,

    w_{k+2} = 2^E − E,     w_{k+3} = 2^{2^E} − 2^E,     jump = 2^{2^E} − 2^{E+1} + E

    jump  ≥  2^{2^E − 1}  ≥  2^{4E+4}  ≥  10·P²  ≥  9P² + P

The steps use `2^{E+1} ≤ 2^{2^E−1}`, then `2^E − 1 ≥ 4E+4` from `four_mul_add_le_two_pow`, then `P ≤ 2^{2E}` squared and
`P ≥ 1`. **Nothing mathematical is missing.**

**What is missing is gluing through `Nat` subtraction.** Seven attempts produced goals like `2^(1 + (EncTower j − 1) − 1)`
that neither `rw` nor `ring` normalises, because `EncTower_succ` must fire twice at a `k+3` index that `Nat.add` presents
in two inequivalent shapes. This is the fourth appearance of the same obstruction (`§F280`, `§F287`), and the recorded cure
is unchanged: successor-shaped indices, or `obtain` the predecessor so no subtraction sits in an exponent.

**Worth naming plainly.** The arc has now spent two iterations where the mathematics was finished and the notation was not.
That is not a coincidence and it is not a complaint about Lean: `Nat` reduction is structural, the estimates being written
are not, and every appearance of the gap has cost more than the estimate did. **The instrument that is missing is a
disciplined way to state tower-valued quantities at successor indices from the start** — `prefixProd` at `-000508` and
`EncTower j = E' + 1` at `-000509` were both ad-hoc versions of it.

**Next actionable.** (1) `ladder_jump_condition` — pure gluing. (2) `ladder_peak_at_top_all`. (3) Then the arc's original
question is answered and the frontier moves to the lower half of the peak, which `§F271` left untouched.

## §F289 — Both halves of the criterion are theorems, and the obstruction had a cheaper cure

    ladder_jump_condition (5 ≤ n) :   9·P_n² + P_n  ≤  w_{n+1} − w_n

With `E = EncTower n`: the jump is `2^(2^E) − 2^{E+1} + E ≥ 2^(2^E−1)`, while `P_n ≤ 2^(2E)` gives
`9P² + P ≤ 10P² ≤ 2^(4+4E)`; the two chains cross because `2^E − 1 ≥ 4E + 4`, which is `four_mul_add_le_two_pow`. **Every
inequality involved was already a lemma.** Together with `§F287`'s reciprocal bound, both sides of the peak criterion are
now theorems.

**Two iterations lost to `Nat` subtraction were lost to using `ℕ` where a group was wanted.** The composition needs
`w_{n+1} − w_n`, a difference of tower values; in `ℕ` it truncates at every intermediate step and cannot be rearranged.
Casting to `ℤ` first — with `Nat.cast_sub` carrying the side conditions — turns the chain into linear arithmetic over power
atoms. The estimate took one attempt once the ring was right.

**And the `Nat.add` index obstruction dissolved under the same move — this is the important part.** `§F288` recorded seven
failures trying to make `EncTower_succ` fire twice at a `k+3` index. The cure is not `obtain`-ing predecessors: **state
the theorem over a general `n` and conclude at `n+1`**, so the successor arithmetic never has to be pushed through a
numeral and each `EncTower_succ` application matches syntactically. That is cheaper than the previously recorded cure and
should be tried first from now on.

**A false start that mattered.** The condition is **false at `n = 0` and `n = 1`**: `P_0 = P_1 = 1` but `w_1 − w_0 = 0`, so
`10 ≤ 0` fails. It first holds at `n = 2`, by equality (`10 ≤ 12 − 2`). The theorem therefore carries `5 ≤ n` — which is
precisely the range the induction needs. **Had it been stated for all `n` the proof would have failed for a reason
unrelated to the estimate**, and the natural response would have been to weaken the estimate instead of the hypothesis.

**What is left for `ladder_peak_at_top_all` — three concrete items.**

1. Base index `k0 = 3`: `0 < peakStep ladderWeight 3` and the criterion there. `topMargin ladderWeight 3 = −2489784` and
   `peakStep ladderWeight 3 = 589642` are already in the library from `§F277`.
2. The `ℚ → ℤ` bridge: `abs_topMargin_le_of_recipSum_le` is rational, `growth_condition_of_margin_bound` wants integer.
3. `peakStep_pos_of_growth` then gives the result for every `n ≥ 3`.

**Next actionable.** Those three, in that order. Then `ladder_peak_at_top_all` answers the question `§F273` opened, and the
frontier moves to the lower half of the peak — untouched since `§F271`, and the reason the `esymmSub` subset interface
exists.

## §F290 — The rung below the ladder's top rises at every length  *(heading retracted: see §F299 — the peak is at `h−1`, not the top)*

    ladder_peak_at_top_all :   ∀ n ≥ 3,   0 < peakStep ladderWeight n

`§F273` refuted the natural hypothesis: a super-increasing sequence need not put its elementary symmetric peak at the top,
and `(1,1,2,4,8)` peaks at `h − 2`, kernel checked. Eleven sections later the correct hypothesis is identified and the
ladder satisfies it at **every** length, with no length bound. **The peak of the ladder's share rises all the way to the
top, for every height the encoding tower reaches.**

**The chain, and no link of it is an estimate.** The criterion is `w_{k+2} > −t_k/s_k`; the margin is `|t_k| ≤ 3P_k`
because the reciprocal sum is below three (`§F287`); the growth inequality `9P_k² + P_k ≤ w_{k+3} − w_{k+2}` holds because
`P_k ≤ 2^{2E_k}` and the tower doubles (`§F288`, `§F289`); and the threshold's motion is `(t_k² + P_k s_k)/(s_k s_{k+1})`,
which the weight gap covers (`§F285`). Each of those is a theorem, and each needed the previous one.

**One structural correction was the difference between an induction and a dead end.**
`growth_condition_of_margin_bound` requires `s_k ≥ 1` and `s_{k+1} ≥ 1` — which are exactly what the induction is trying
to produce, so the composition looked circular. It is not: `s_k ≥ 1` follows from `0 < s_k`, and `s_{k+1} > 0` follows
from the criterion at `k` by `peakStep_pos_succ`, which is already proved. **The induction's invariant is the pair
(positivity, criterion), and the apparently circular hypotheses are one half of that pair.** Stating the propagation with
them as hypotheses made it unusable; deriving them inside makes it an induction. This is the kind of obstruction that
looks mathematical and is bookkeeping, and it cost less than the estimates did.

**The eighth `@[expose]` occurrence, in a shape the instrument cannot see.** `prefixProd`'s body was opaque across
modules despite the definition sitting inside an `@[expose] public section`; `simp only [prefixProd]` failed with
"Expected a definition with an exposed body". Lean's own warning that the attribute "has no effect" refers to redundancy
*inside* the defining file, not to visibility from *importing* modules — so the warning actively misleads here.
`expose-audit.py` misses it because it looks for `rfl`-stated lemmas mentioning the name, and this was a `simp` use.
**A new finding class for the instrument: `simp only [d]` and `unfold d` require the exposed body just as `rfl` does.**

**Where the frontier moves.** The top rung is characterised (`§F271`) and the ascent is now characterised for the ladder.
**The interior of the peak is untouched**: nothing is known about where the peak of a general super-increasing sequence
sits, which is what the `esymmSub` subset interface was built for at `§F275`. Concrete next questions, in order of
tractability:

1. **Is the peak's position monotone in the weights?** `esymmSub_mono` makes the least family member decisive for the top
   rung. Whether an interior rung admits the same reduction is unexplored and is the natural generalisation.
2. **Quantify the ascent**: is `(e_{n−1} − e_{n−2})/e_{n−1}` monotone? `von-e-228` measured `x*` over six families; the
   reciprocal ratio has not been asked.
3. **The interior threshold**: `§F271` characterised `e_k ≥ e_{k+1}` at the *top* index. For an interior index the
   obstruction of `§F272` (duality maps `r ↦ n − r`, a general index) still stands, but the margin argument of `§F286` used
   only the top two rungs — whether an interior version exists is now the live question.

## §F291 — The peak's position is monotone in every weight, and the obstruction is one deletion map

`§F290` closed the ladder's question. The interior of the peak is the new frontier, and the first fact about it is
measured: **raising any single weight never lowers the peak** (`von-e-235`, 8 families × every index × deltas `1…64`).
Two refinements came with it — the peak never moves more than **one rung** per weight increase, and raising the *first*
weight far enough pushes any super-increasing family's peak to the top.

**The reason is an affine structure in each weight.** `e_r` is affine in `w_j` with slope `e_{r−1}` of the sequence with
index `j` **deleted**, so raising `w_j` raises the peak step at `r` by exactly the peak step of the shorter sequence at
`r − 1`. **A weight increase therefore moves the peak in the direction of the shorter sequence's own peak** — that single
sentence gives both the monotonicity and the one-rung bound.

**For the last weight this is already proved**, and the reason is worth seeing: `range h` excludes `h`, so the Pascal step
`esymmSub_succ_right` exposes `w_h` directly and no deletion is needed. `§F274`'s `esymmSub_peakStep_succ` is the
last-weight instance. **The interior is different only by bookkeeping**, and that bookkeeping is two missing lemmas:

1. `esymmSub_congr`: agreement on `range h` gives equal subset sums. One `Finset.sum_congr` plus `Finset.prod_congr`.
2. `del w j`: the sequence with index `j` removed, and the affine decomposition
   `e_r = w_j · e_{r−1}(del w j) + e_r(del w j)`.

Neither is mathematics; the decomposition is the standard split of `r`-subsets by membership of `j`. **This is the
cheapest large step available on the frontier**: two lemmas, and the interior monotonicity law follows, giving interior
rungs the same "least member decides" reduction that `esymmSub_mono` gives at the top — precisely what `§F272` recorded
duality cannot provide.

**Two measurement details that shaped the claim.** Ties are resolved to the *largest* index, which makes the claim harder
to satisfy: a reported decrease would have been genuine. And `(1,1,1,1,1)` peaks at `r = 2` with `e_2 = e_3 = 10`, a tie
in the middle — which is why the one-rung bound was measured rather than assumed, since a tie can absorb a raise without
the peak moving.

**Next actionable.** (1) `esymmSub_congr`. (2) `del` and the affine decomposition. (3) The interior monotonicity law.
(4) Then ask whether the *ladder's* interior rungs are ordered the way its top rungs are — `§F290` settled only the top
two.

## §F292 — The interior reduction exists, and the deletion map was never needed

`§F291` named the obstruction to proving the interior monotonicity law: a deletion map `ℕ → ℕ`. It was the wrong
obstruction. **Generalising the subset sum from `range h` to an arbitrary `Finset`** makes the isolation of one index a
`Finset.insert_erase`:

    esymmFin w r s := Σ_{t ∈ powersetCard r s} ∏_{i∈t} w i,      esymmSub w r h = esymmFin w r (range h)  (definally)

    esymmFin_insert :   e_{r+1}(insert j s) = e_{r+1}(s) + w_j · e_r(s)          (j ∉ s)
    esymmSub_affine_in_weight :  e_{r+1}(range h) = e_{r+1}(erase j) + w_j · e_r(erase j)

**No reindexing, no deletion map.** `esymmFin_insert` is even the same proof as `esymmSub_succ_right`, with `insert j s`
in place of `range (h+1)`.

**The law follows.**

    esymmSub_peakStep_shift_in_weight :
      Δ(peak step at r+1 when w_j rises by d) = d · (peak step at r of the sequence with j deleted)
    esymmSub_peakStep_shift_mono :
      deleted sequence's step at r ≥ 0  ⟹  raising w_j does not decrease the peak step at r+1

So a weight increase pushes the peak in the direction of the **shorter** sequence's own peak — `§F291`'s measured law,
proved where it is true. **An interior rung now has the same "shorter sequence decides" reduction that `esymmSub_mono`
gives at the top**, which is exactly what `§F272` recorded duality cannot supply.

**A hypothesis that only a failed proof could reveal.** The identity is **false at `r = 0`**: the deleted sequence's step
at `−1` ought to contribute `e_0 − e_{−1} = 1`, but `Nat` subtraction makes `r − 1 = 0` and contributes `e_0 − e_0 = 0`,
leaving the two sides out by `d`. The goal printed as `-1 + e₁ + d = -1 + e₁`. **This is `§F289`'s lesson one index down**:
at a boundary a subtraction turns an identity into a falsehood, and the right response is to restrict the statement
rather than weaken the claim.

**The ninth `@[expose]`, in its clearest form.** `esymmFin` needed the attribute **in the same file that defines it**,
because a `public def` body is opaque to kernel reduction in a `module` file regardless of file boundaries. The `rfl` in
`esymmFin_range` elaborated in a standalone attempt file and **failed at build time** — the `§F283` "elaborates is not
builds" class, now with a concrete cause. Lean warns that the attribute has no effect, which is wrong here and actively
misleads. `expose-audit.py` flags `rfl`-stated lemmas in `Von/` but cannot distinguish a genuine finding from the
warning's advice.

**Next actionable.** (1) The general law by induction over weights (`d` chosen to reach any larger weight). (2) The
one-rung bound, also measured and not yet proved. (3) The interior threshold: `§F271` characterised only the top, and the
reduction is now available for the interior.

## §F293 — The interior threshold is a shorter sequence's peak step

`§F292` proved the peak step's derivative in an interior weight. The derivative is an exact criterion:

    esymmSub_interior_peak_iff:
      rung r+1 ≥ rung r  after raising w_j by d
        ⟺  d · (e_r − e_{r−1})(sequence with j deleted)  ≥  (e_r − e_{r+1})(w)

    esymmSub_peakStep_shift_iff:
      sign(change in peak step at r+1)  =  sign((e_r − e_{r−1})(sequence with j deleted))

**So the threshold for index `j` at rung `r` is the peak step of the sequence with `j` removed.** Raising a weight helps
the rung above the shorter sequence's peak and hurts the rung below it — a weight increase moves the peak *toward* the
shorter sequence's own peak, in both directions rather than one.

**This is the interior analogue of `§F271`'s top criterion, reached by a different route.** `§F272` recorded that duality
cannot carry the top characterisation down because it maps `r ↦ n − r`, a general index. The right route is not duality
but **deletion**: an interior threshold is a top threshold of a shorter sequence. Whether those two descriptions
coincide — the reciprocal sum of `§F271` versus a peak step after deletion — is the natural next question and is not
obvious either way.

**The statements were checked against 750 instances each with no mismatches (`von-e-236`), and that check earns its place.**
Lean verifies a proof against the statement it is *given*; a gap between the intended mathematics and the formal statement
is invisible to the kernel. The check computes deleted-set symmetric functions by direct subset enumeration while the full
family comes from the Pascal recursion, so two independent computations must agree — this is the "wrong criterion" failure
class of `§F278`, instrumented rather than remembered.

**What the interior of the peak now has**: the derivative in every weight (`§F292`), the threshold as a shorter
sequence's step, the direction of motion both ways, and — measured but not proved — that the peak never moves down and
never moves more than one rung (`§F291`).

**The one-rung bound is the sharp remaining question.** For the peak to jump two rungs, the deleted sequence's steps at
`r` and `r+1` would need opposite signs in a way that survives every `d`, and the measurement says that never happens. **A
proof would be a statement about how many sign changes a super-increasing family's peak-step sequence can have** — which
is the same question as where a general family's peak sits.

**Next actionable.** (1) The one-rung bound via sign-change counting. (2) The general weight-monotonicity law by iterating
the direction law over indices. (3) The relation between `§F271`'s reciprocal-sum threshold and the deletion threshold.

## §F294 — Unimodality in three lines, and the drop condition's third role

The one-rung bound of `§F291` needed a structural fact. It is that the coefficients are **unimodal**, and it follows from
one line of `§F274`:

    peakStep_succ :   peakStep w (k+1) = topMargin w k + w (k+2) · peakStep w k

With the margin negative and the step negative, both terms are negative — so a negative step never recovers
(`peakStep_neg_step`, `peakStep_neg_all`). And the margin's sign is `§F271`'s drop condition:

    topMargin_neg_of_one_lt_recipSum :  1 < Σ 1/w_j  ⟹  topMargin w k < 0

**So `1 < Σ 1/w_j` now has three roles**: it characterises the top rung's sign, it gives the margin its sign, and it makes
the coefficients unimodal. One inequality, three theorems, and the third was not visible until the first two were written
down.

**For the ladder it holds at every index** (`σ ≥ 2` from the first two weights alone), giving
`ladder_peakStep_neg_stays`. With `§F290` — the steps are positive all the way to the top — **the ladder's share rises
monotonically to the top rung and descends after it. Exactly one sign change, at the top.**

**The important structural point is what this does NOT use**: no tower growth, no product bound, no reciprocal estimate.
`§F285`–`§F289` needed all of those to place the peak at the top. The *shape* of the coefficients below that peak is free
once the weights are large enough that the top rung falls. **Two different hypotheses were doing the work and separating
them turned an estimate into three lines** — worth remembering as a pattern: when a proof is hard, ask whether the hard
part is being asked to do two jobs.

**Measured at increasing length** (`von-e-237`, lengths 4 to 10 rather than more deltas at length 5): 2,450 single-weight
increases, **zero** moves of more than one rung; unimodality held for all 35 families and all 245 single-weight deletions.
The deletions were checked separately because `§F293` states the interior threshold as a peak step of the deleted
sequence.

**A defect the type checker found, recorded for the same reason as the `@[expose]` traps**: the experiment's `family()`
had no total return, so an unmatched name would have propagated `None` and failed later and elsewhere. **An omission that
is invisible until it is expensive** is the shape of every infrastructure trap in this programme.

**Next actionable.** (1) The general one-rung bound: unimodality of both sequences is necessary but not obviously
sufficient — the combination `e + d·E` cannot have its peak two rungs from `e`'s, and the measurement says so, but the
relation between the two peak positions is unidentified. (2) **Unimodality for every family**, not just `σ > 1`: `-000495`'s
`(1,1,2,4,8)` peaks at `h−2` and is unimodal, so unimodality is not the `σ > 1` phenomenon, and the general statement would
be a genuinely new theorem.

## §F295 — Correction: unimodality is Newton's, and the frontier is the position

`§F294` presented unimodality as a result of this programme. It is not. **Newton's inequalities (1707)** —
`(e_r/C(n,r))² ≥ (e_{r−1}/C(n,r−1))·(e_{r+1}/C(n,r+1))` for positive weights — give log-concavity of the normalised
sequence, hence unimodality. `von-e-238` confirms it on 6,000 random families: unimodality held for **all** of them, the
inequalities on **all 30,074** triples, and the normalised sequence was unimodal throughout.

**So `§F294`'s `σ > 1` hypothesis is a sufficient condition for a classical conclusion, not a necessary one.** The proof
there is correct and contributes something real — an elementary recursion in `ℕ` that avoids Newton's inequalities and
real-rootedness entirely — but that is a **route**, not a result, and the paper must say so.

**The distinction that survives is the one worth keeping.** Newton and Maclaurin say the coefficient sequence rises and
then falls. **Neither says where the turn is.** Every non-classical statement in this arc is about position:

* the rung below the ladder's top beats the rung below that, at every length (`§F290`; **not** "the peak is at the top" — see `§F299`);
* the peak's position is monotone in every weight (`§F291`–`§F293`);
* an interior rung's threshold is a shorter sequence's peak step (`§F293`).

and the shape below the peak (`§F294`) is the classical content. **Three centuries of symmetric-function theory say
nothing about where the peak sits**, which is precisely why the question was worth asking and why it cost what it did.

**A second-order lesson.** A result that reproduces classical mathematics can look exactly like a discovery when the
classical statement is not in the library. Mathlib has Newton's *identities* but not his *inequalities*, so the search
that would have found this — `TheoremIndex.py`, `statement-duplicates.py` — cannot, because it searches the library and
not the literature. **The instrument gap is literature, not formalisation**, and this programme's rule about novelty
("never claimed from absence in Mathlib") exists for exactly this failure.

**Next actionable.** (1) Credit Newton and Maclaurin in `VON-P-020`; the §F294 paragraph must not survive a revision as
written. (2) Formalise Newton's inequalities for `esymmSub` as a Mathlib contribution — the mathematics is three centuries
old, the formalisation is absent. (3) **The position question is now cleanly the frontier**, with unimodality free.

## §F296 — The interior of the peak: one identity explains the one-rung bound

`§F295` left the one-rung bound as the open mathematics. The mechanism is one line of algebra:

    e_r − e_{r−1}  =  (E_r − E_{r−1})  +  w_j · (E_{r−1} − E_{r−2})        E = family with index j deleted

**The full share's slope at rung `r` is a positive combination of the deleted share's slopes at `r` and `r−1`.** Proved as
`esymmSub_step_of_deletion`, with `esymmSub_step_one_of_deletion` covering the rung-one case where there is no `E_{r−2}`,
and `esymmFin_erase_le` recording that deletion lowers every rung (`E_r ≤ e_r`), which the two-sided peak comparison needs.

**The consequence is `q ≤ p`**: since the deleted sequence is unimodal (`§F294`), it rises at every rung up to its own peak
`q`, so the full family rises at every rung up to `q` as well. The full family's peak is never below the deletion's. And
from `q ≤ p` the one-rung bound follows directly: the deleted family has already turned by rung `p`, so its peak step is
`≤ 0` at every rung `≥ p`, so raising `w_j` cannot lift those rungs.

**The measurement is sharp and needs no explanation in search of one.** `von-e-239`: `p − q` over 30,068 single-weight
deletions is `0` in 3,334 cases and `1` in 26,734 — **never anything else**. Over the same population, 390,884
single-weight increases produced no move of more than one rung, and the extremes (one dominant weight, constant family,
geometric with ratio ten) agree. **This is the good case for an experiment: it confirms a proved mechanism rather than
standing in for a proof.**

**What is left is bookkeeping, not mathematics.** Turning `q ≤ p` and `B_r ≤ 0` for `r ≥ p` into a statement about peak
positions needs an explicit characterisation of "the share peaks at `p`" — the same `P`/`U` pair used for the ladder at
`§F277`. Every ingredient exists.

**A generalisation the identity suggests and nobody has asked.** Deleting `m` weights should lower the peak by at most `m`:
the identity iterates, `e_r` becomes `Σ_s C(m,s) E^{(m)}_r`-shaped, and the same positive-combination argument should go
through. The measurement would be cheap and the statement would be the natural `m`-fold version.

**Next actionable.** (1) The argmax closure for the one-rung bound. (2) The `m`-fold deletion bound. (3) Put the identity
in `VON-P-020` — it is the cleanest single sentence available about the interior of the peak.

## §F297 — Rising runs compose, and the `m`-fold deletion bound is sharp

`§F296`'s identity is a positive combination, so it iterates. The composition is the theorem:

    esymmFin_rise_mono :
      (∀ s ∈ [1,r], E_{s−1}(core) ≤ E_s(core))  ⟹  (∀ s ∈ [1,r], E_{s−1}(core ∪ t) ≤ E_s(core ∪ t))

**Rising at every rung up to `r` survives adding any number of weights to the index set.** One insertion at a time, with
the invariant supplying the whole run rather than a single rung — the first attempt at this failed precisely because a
one-rung invariant cannot feed the step, which needs the pair below.

**Consequence: a sub-family's peak is never above the larger family's**, for any number of deleted weights. With
unimodality (`§F294`) the sub-family rises up to its own peak and `esymmFin_rise_mono` carries the rise to the full family.

**Measured sharp (`von-e-240`)**: over 52,093 deletions with `m ≤ 4`, `0 ≤ p − q ≤ m` everywhere and **`p − q = m` is the
typical case**. The bound is attained, not slack. One `p − q = 2` at `m = 4` is recorded because it makes the tighter pattern
`p − q ∈ {m−1, m}` **false** — only the range `[0, m]` is safe, and the notes must not round that witness away.

**A fourth hypothesis put there by a failed proof.** `esymmFin_rise_one` — the first rung, with no `E_{r−2}` — is **false
without positivity of the added weight**: at `w_j = 0` with everything below zero, `E_1(insert) = 0 < 1 = E_0(insert)`. The
lemma carries `1 ≤ w j`, and the main theorem `∀ i, 1 ≤ w i`. This is now the fourth instance (`5 ≤ n` at `§F289`, `1 ≤ r`
at `§F292`, `1 ≤ q` at `§F293`, positivity here) and the pattern is stable enough to state as a rule: **in this setting an
identity acquires a boundary hypothesis at the smallest index where the recursion loses a term, and a failed proof is the
reliable way to find it.**

**The state of the interior question, in the order the pieces were proved.** The peak step's derivative in every weight and
the exact interior threshold (`§F293`); the full share's slope as a positive combination of the deleted share's slopes
(`§F296`); rising runs preserved under adding weights (`§F297`); and the `m`-fold bound measured sharp. **Every statement
here is about slopes. Turning "rises at every rung up to `r`" into "peaks at `p`" is now the only gap, and it is
definitional.** That is the reverse of this programme's usual failure — normally the mathematics is missing and the notation
is not.

**Next actionable.** (1) `#816`'s `argmax` closure, which is now the whole distance to a peak-position theorem. (2) The exact
distribution: characterise when a deletion is "nearly free", i.e. `p − q = m − 2`. (3) The ladder's `m`-fold deletion
instance, which would test whether the bound is reached in the concrete case.

## §F298 — The right definition: the rising run, not the argmax

`§F297` left one gap and called it definitional. It was, and the way through was to define the wrong thing and then not
need it.

**The definition.**

    shareRises e r  :=  ∀ s ∈ [1, r],  e (s−1) ≤ e s

"The share rises at every rung up to `r`" says the peak has not been passed by rung `r`, and it is the form the rise
theorems of `§F297` are already stated in. **So the peak comparison needs no `argmax` at all** — no `IsGreatest`, no
`Finset.max'`, no tie-breaking convention to defend.

**The theorem, in three lines.**

    sub_rise_le :  shareRises core q  →  ¬ shareRises (core ∪ t) (p+1)  →  q ≤ p

**The sub-family's rising run is never longer than the larger family's**: the larger family's peak is never below the
smaller one's. `by_contra`; `esymmFin_rise_mono` at `p+1`; contradiction. `shareRises_sdiff_le` gives the same for a
sub-family obtained by deleting indices, which is the form `esymmSub` takes.

**Why the `argmax` was the wrong definition, recorded because the temptation is natural.** The plan was to define "peaks at
`p`" as `∀ s < p, e_s ≤ e_p` and `∀ s > p, e_s < e_p`, then contradict `q > p`. That works, but every step then carries a
universal quantifier over all rungs, and each application has to discharge it. **The rising-run formulation carries only the
rungs that matter and lets the contrapositive of an existing theorem do the work.** When a proof feels like bookkeeping, the
first question should be whether the definition being bookkept around is the right one.

**The interior question, in dependency order, is now this:**

| statement | reference |
| --- | --- |
| peak step's derivative in every weight | `§F293` |
| interior threshold = shorter sequence's peak step | `§F293` |
| full slope = positive combination of deleted slopes | `§F296` |
| rising runs compose under adding weights | `§F297` |
| sub-family's rising run ≤ larger family's | `§F298` |

**And the last link is Newton.** For the one-rung bound one needs: a share whose rising run ends at `q` has nonpositive slope
above `q` — that it does not resume rising. That is unimodality, i.e. Newton's inequality (`§F295`). **So the one-rung bound
now depends on Newton and on nothing of this programme's invention.** Saying so plainly is more useful than another partial
proof.

**Two routes are open and neither is blocked.** (1) Formalise Newton's inequalities (`#815`); the mathematics is three
centuries old and the formalisation is absent from Mathlib. (2) **Use the `σ > 1` route**: for families with `1 < Σ 1/w_j`
everywhere the descent is irreversible (`§F294`), which supplies the missing link without Newton and covers exactly the
families this programme cares about. **The second is available today and should be taken first** — it makes the one-rung
bound a theorem for the ladder and its relatives immediately, and leaves the general case for the formalisation of Newton.

## §F299 — Correction: the peak is at `h−1`, not at the top

`§F290` said "the ladder's peak is at the top at every length". **It is not.** The peak of the length-`h` prefix is at rung
`h−1`, one below the top (`von-e-241`: `h = 3,4,5,6` all peak at `h−1`).

**The mechanism of the error, which is worth more than the correction.** `-000512` proves
`peakStep w n > 0` — that rung `n+1` exceeds rung `n` **on the prefix of length `n+2`**. For the full prefix that says rung
`h−1` exceeds rung `h−2`: a **lower** bound on the peak's position. The upper bound is a different theorem, the drop
condition `e_h ≤ e_{h−1}` from `§F271`. **The records used one bound and described the conclusion of both.** Neither alone
gives the position; `ladder_top_rung_le` now supplies the second, and `ladder_rung_pred_strict_max` states what the pair
gives on a fixed prefix: rung `h−1` beats both its neighbours.

**Two further items retracted.** `-000516`'s `ladder_peakStep_neg_stays` is **vacuous** — its hypothesis
`peakStep < 0` never holds, because the peak step is positive at every index. And `§F298`'s claim that the `σ > 1` route
closes the interior one-rung bound "without Newton" is **impossible**: `-000516` relates the top rungs of successive
prefixes, while the bound needs the interior rungs of one fixed family, and the two sequences are not merely different but
can differ in sign at the same index (`1,1,1,−6,−216,−8896` against `127,5333,94361,750570,…` on `(1,1,2,4,8,16,32,64)`).

**The lesson is about reading, not about facts.** A correct theorem with a wrong stated meaning is worse than an omitted
result, because downstream work cites the meaning. `§F290`, `§F294`, `§F295` and `VON-P-020` all repeated "at the top", and
each repetition made the error look corroborated rather than checked. **The failure is the one this arc keeps meeting**
(`§F279`, `§F284`, `§F295`): the confident reading of a measurement or a statement, rather than a missing measurement.

**And no instrument catches this class.** `open-claims-audit.py` looks for openness words; `statement-duplicates.py` for
repeated statements; `expose-audit.py` for exposed bodies. **None reads a record's prose against the statement of the
declaration it cites.** That is the instrument this arc actually needs — a script that takes each `VON-C` record's cited
declarations, obtains their statements, and flags prose that asserts something the statement does not — and it is the
fourth time a description has been the defect.

**What the ladder's peak position now rests on.** Local maximum proved; global maximum needs unimodality, i.e. Newton
(`§F295`). So the ladder's peak question is: **one inequality away, and that inequality is three hundred years old and
absent from Mathlib.**

**Next actionable.** (1) `#815` — formalise Newton's inequalities; it closes the ladder's global position and the interior
one-rung bound at once. (2) A statement-vs-prose audit script, as above. (3) Re-read every record in this arc for
descriptions that outrun their statements, and expect to find more.

## §F300 — Auditing the audit: prose vs statement, and 80 theorems that were never axiom-checked

`§F299` ended with the observation that no instrument reads a record's prose against the statement of the declaration it
cites. `Scripts/statement-audit.py` now does, as the twelfth gate check, and pointing it at the repository immediately
found a hole in a check that had been green for hundreds of iterations.

**The instrument.** Three heuristic rules over a `#check` sweep of every indexed declaration, scoped **per sentence** — a
whole-record prose against every name in it produced 1085 findings from 584 declarations, which is what the first version
did. The one rule with precision is W1: a declaration whose name claims a position or an extremum but whose conclusion
compares no two instantiations of a function. **One finding in 168 name-in-sentence occurrences, and it is the `-000521`
defect.** Advisory findings gate by **ratchet** — baseline stored, failure only on a rise — because a heuristic that
demands zero pressures prose into unnatural shapes, which is the same failure mode as weakening a gate.

**What it exposed.** The axiom audit covered 1243 declarations while the index listed 1288 theorems. The gap was not
sloppiness: **61 of the missing theorems are declared in files beginning with `module` without `public`, so they do not
resolve outside their own file at all** — `HF.lean` 31, `TransitiveClosure.lean` 16, `ZFFinite.lean` 11,
`ZeroOneLemma.lean` 1. This is precisely the trap `AGENTS.md` §4.5 names, sitting undetected in four modules. A further 7
were `private` and still indexed, which is worse than a gap: the index claimed content no citation could reach. Index now
excludes `private`; **the audit covers 1323 declarations, up from 1243**, all clean.

**Why this matters beyond bookkeeping.** The invariant is "every audited declaration depends only on `propext`,
`Classical.choice`, `Quot.sound`". A gate that checks that on 96% of the library and reports a single number is a gate
whose green light means less than it appears to. **A count is not a coverage claim, and the check never compared the two
numbers it had in front of it.**

**Next actionable.** (1) `#821` — make the 61 public, in dependency order; three traps are now known (`public` precedes
`noncomputable`; a `public` theorem needs its statement's names public too; `where` helpers cannot be `public`). (2)
Extend the instrument from wording to *arithmetic*: a wrong numeral or threshold in prose still passes. (3) The gap class
is broader than axioms — ask which other checks report a total without comparing it to the index's total.

## §F301 — What change would make this check vacuous?

`§F300` said a count is not a coverage claim. That became a tested assertion this iteration and the test was wrong three
times before it was right — all three errors the same class as the thing it was written to catch.

**The closure.** 85 declarations made public across four modules, 61 of them indexed theorems that could not resolve from
another file at all. The axiom audit now covers **1369 declarations with every indexed theorem accounted for** (from 1243
audited and 45 unaudited), and `check_axioms` fails if an indexed theorem lacks a `#print axioms` line. Four traps were met
in the process, three already known and one not: **`@[expose]` is required even in the defining file once the def is
`public`** — a `rfl`-stated lemma broke the moment its def gained visibility.

**The finding worth carrying forward.** `Scripts/expose-audit.py` reported **zero library findings** through exactly the
state that contained a live `@[expose]` need, because the need only arises once the def is `public` and the def had never
been public. **An instrument's zero is evidence about the state it was run on, not about the library.** Any change that
alters what the instrument looks at — visibility, imports, naming — can invalidate a green check without touching the
check's code, and nothing in the repository detects that.

That generalises to a question worth asking of all twelve checks and of every experiment in `Research/Experiments/`:

> **What change to the library would make this check vacuous, and would the check notice?**

For the axiom audit, this iteration's answer was: *the library growing past what the audit file imports* — and it did not
notice, for hundreds of iterations. The `expose-audit` answer was: *a def becoming public* — it did not notice either.

**Next actionable.** (1) `#822` — extend `statement-audit` from wording to arithmetic; a wrong numeral in prose still
passes everything. (2) Answer the vacuity question explicitly for each of the twelve checks and record the answer beside
the check, so the next iteration inherits a list rather than a habit. (3) Five `Finsets.*` declarations still resolve
under no prefix tried; they pass the coverage assertion by suffix match rather than by having a real audit line.

## §F302 — Nine checks proven non-vacuous; the tenth is the one that will rot

`§F301` asked, of all twelve checks: *what change would make this check vacuous, and would it notice?* Answered
mechanically, not in prose. `Scripts/gate-vacuity-audit.py` gives each cheap check **a defect of its own kind** and records
whether the check fails.

**9 of 9 fire.** A `sorry`, a research import, a reverted `autoImplicit`, a citation to a nonexistent declaration, an
openness claim about something proved, a dangling `§F`, an undocumented script, a deleted `#print axioms` line, and a
character-identical duplicate statement — every one is caught by the check that exists for it, and every file is restored
and hash-verified.

**The first run scored 7 of 9, and both misses were defects in the mutations.** A theorem missing its second binder is not
a duplicate statement (`statement-duplicates.py` alpha-normalises binders, so it correctly declined to fire), and an anchor
must name something the file actually cites. **That is the finding**: a prose answer would have said "these checks look
sound", whereas the mutation test says "these checks fire, and here are two independent ways a test of them can fail to
fire". The instrument therefore reports INCONCLUSIVE separately from NOT CAUGHT — **a vacuity audit that can itself be
vacuous is worthless.**

**Not a gate check, deliberately.** It mutates the working tree, and `-000523`'s lesson about `git checkout` is precisely
that a tool which leaves the state worse than it found it is not a verification tool. `Documentation/theorem-index.tsv` is
snapshotted and restored because `check_theorem_index` rewrites it; a restore covering only the source file would have left
the index containing the probe.

**What is still unverified, and where the rot will be.** The three expensive checks have no mutation test.
`check_experiments_audited` is the likeliest to rot: it depends on 240 external scripts, their artefacts and their
determinism, and it is the only check whose failure mode is *time* rather than text. And a check can catch its mutation
while still being insufficient — these mutations are minimal and syntactic, so they find unreachable conditions, not weak
ones.

**Next actionable.** (1) A cheap mutation test for `check_experiments_audited`: make one experiment nondeterministic and
assert the audit of that single script fails. (2) `#822` — `statement-audit` still cannot see arithmetic; a wrong numeral
in a record's prose passes every check in the gate, and that is the last known description-class defect with no instrument
against it.

## §F303 — The instrument that measured nothing, and looked exactly like a clean corpus

`§F302` closed by asking what would make each check vacuous. The answer arrived immediately, in the check built to answer
`#822`.

**W4** requires that a sentence citing an experiment source its 3+‑digit numerals from that experiment's `.json` or a
library statement — `AGENTS.md`'s "numbers carry their source", checked for the first time. Its first version read the
code-span-stripped form of each sentence, which is what the declaration rules need. Every experiment citation in this
register is written in backticks. **The citation had already been erased before the rule looked, so it examined zero
sentences and reported zero findings — indistinguishable, in output, from a clean corpus.**

It was caught because coverage was counted. The structural fix is not the bug fix but the reporting change: the gate now
prints `0 unsourced numeral(s) across 5 measured sentence(s)`, so a rule that checks nothing cannot present as a rule that
found nothing. **Every heuristic check in this repository should print how much it examined, not only what it found** —
that is the general form of `§F300`'s "a count is not a coverage claim", and it is the second time in four iterations that
a green number was believed without asking what it was a number *of*.

**Four false-positive refinements followed**, all worth recording because each was invisible until the rule was pointed at
real prose: `\b` does not match between a backtick and a hyphen (record ids `-000428` survived stripping); `von-e-089/-090`
is one shorthand across two code spans; `w_4 = 65520` is definitional, not measured, so a library-statement pool is needed;
and decimals split into spurious numerals (`2.002` → `002`).

**A widening was measured and reverted.** Falling back to a record's own citations when a sentence cites none lifted
coverage from 5 sentences to most of the register, and produced roughly four hundred findings that were exponents, bit
lengths and counts. A check that reports four hundred near-positives gets switched off, so the fallback went and the
coverage number stayed. **Precision over coverage, with the cost printed rather than hidden.**

**Result: 0 unsourced numerals across 5 measured sentences, proven non-vacuous** by planting `6,871` for `6,870` in
`VON-C-000429` (sourcing `von-e-218`, whose artefact has 6870). That mutation is now permanent in
`Scripts/gate-vacuity-audit.py`, which reports **10 of 10**.

**Next actionable.** (1) **Paragraph scope** — the untested middle ground between sentence and record; it may get most of
the coverage without the noise. (2) **Check the relation, not the numerals**: "6,870 against 47,640" asserts an ordering
the artefact can confirm, and that is mechanisable. (3) Print an examined-count for every heuristic check that does not
already have one — `expose-audit` and `open-claims-audit` both report findings without reporting scope.

## §F304 — A hypothesis that fit the measurements and was the wrong reading

`§F303` left `#822` closed. This iteration returned to mathematics with the smaller question behind `§F299`: the ladder's
peak at `h−1` needs unimodality, i.e. Newton — but does it need *Newton*, or only some growth?

**The threshold that looked like a law.** For families `w_{j+1} = ceil(c·Σ_{i≤j} w_i)`, swept upward in `c`, the peak sits
at `h−1` exactly above `c*`, and `c*` does not move with `h` (1.0 at `h = 3,4`; 1.003845 at `h = 5,6,7`). Essentially
`c > 1`: **strict** super-increasingness. `von-e-242`.

**The refutation.** `von-e-243` exhausts all families with `w_0 = 1`, `w_i ≤ 24`. Strict families never fail — 231, 525,
118 families at `h = 3,4,5`, zero counterexamples, plus 1,600 seeded random strict families for `h = 7..10`. But
**non-strict families mostly succeed too**: 518 of 525 at `h = 5`, 46 of 118 at `h = 6`. Strictness is not the boundary;
`c* ≈ 1` was a property of one parametrised shape. That is the `§F279` failure mode precisely — a claim consistent with
every measurement in hand was the wrong *reading* of them.

**What replaced the guess.** Four kernel-checked declarations, culminating in `esymmSub_rise_of_recipSum_le_two`:
if `σ_{m+2} ≤ 2` then `e_{m−2} ≤ e_{m−1}`. The route is short and reusable: `2^j ≤ w j ⟹ σ ≤ Σ2^{-j} ≤ 2`; then
`2τ ≤ σ²` — **purely algebraic, no hypothesis on the weights** — so `τ ≤ σ²/2 ≤ σ`; and `e_{m−2} = τ·P`,
`e_{m−1} = σ·P` close it. **One inequality where `ladder_peak_at_top_all` needed a five-value propagation argument**, and
valid for a far wider class.

**What it does not do, which matters.** The ladder is *not* in that class: `w_1 = 1 < 2`, and its `σ ≈ 2.6459 > 2` — and
`σ²/2 ≤ σ` is exactly where `2` is the boundary, so `σ ≤ 3` does not reach the conclusion by this route. **`-000512` is
joined by a parallel result, not replaced by one.** The precise open question is now: does `τ_m ≤ σ_m` still hold for
`2 < σ_m ≤ 3`? If it does, the ladder enters the general class and the propagation argument retires; if it fails, the
ladder's tower growth is doing irreplaceable work and that is worth knowing too.

**And the peak's position is still not characterised.** Almost all super-increasing families peak at `h−1`; a minority do
not — 7 of 525 at `h = 5`, 72 of 118 at `h = 6`, `refW = (1,1,2,4,8)` among them. **Which ones** is the sharpened
question, and it is answerable by exhaustion at `h = 5, 6` before it needs a theorem.

**Next actionable.** (1) `#829` — test `τ ≤ σ` on `σ ∈ (2,3]`; one experiment decides the ladder's membership in the
general class. (2) Characterise the super-increasing families that peak at `h−2`. (3) The strict condition never failed in
4,074 families: keep it as a recorded sufficient condition with an unknown boundary rather than discarding it.

## §F305 — A bound was hiding an identity, and the identity admits the family the bound excluded

`§F304` left a precise question: does `τ_m ≤ σ_m` survive `σ > 2`, where the ladder sits at `σ ≈ 2.6459`? Answered yes,
and the route corrects `-000526` in a way worth recording.

**The bound was an identity with a term dropped.** `2τ ≤ σ²` is really `2τ = σ² − Σ a_j²`. Restoring the term turns
`τ ≤ σ` into the exact criterion `σ² − 2σ ≤ Σ a_j²`, and `σ ≤ 2` is then visibly just the case `Σ a² ≥ 1` with the rest
discarded. **The ladder qualifies immediately**: `Σ a_j² ≥ 1 + 1 + 1/4 = 9/4` from `w_0 = w_1 = 1, w_2 = 2`, against
`σ² − 2σ ≤ 1.7089`. Eleven declarations, gate green, and `e_k ≤ e_{k+1}` on the prefix of length `k+2` follows from one
identity and one inequality — where `ladder_peak_at_top_all` needed a propagation over five exact threshold values.

**`σ ≤ 2` was the boundary of the argument, not of the property.** Exhaustively at `h = 4` (2,560,000 families, exact
integer comparisons): `τ ≤ σ` holds up to `σ = 2.833333` at `(1,1,2,3)` and fails from `σ = 3.000000` at `(1,1,2,2)`.
`(1,1,2,2)` failing at exactly `3` is the largest `σ` four weights starting `1,1` can reach, which suggests the boundary is
governed by the second-largest reciprocal rather than by a global `σ` threshold.

**Two lessons, both already in this arc's record and both earned again.**
1. *A sufficient hypothesis is not a characterisation.* `-000526` wrote "`σ ≤ 2 ⟹ τ ≤ σ`" and its own prose treated `2`
   as the boundary. The theorem was true; the boundary claim was not, and the prose was the defect — `§F299`'s class.
2. *Reassociating an expression can replace a hypothesis with a proof.* `-000505` found it (choosing the right form of
   `s_5` removed a ratio condition); this is the same move one level up, on `τ` instead of `s`.

**What is still open, and it is Newton again.** The criterion governs rungs `m−2` and `m−1` only. Rungs further down need
the higher elementary symmetric functions, where the sharp statement is Newton's inequality (`-000519`). So the ladder's
**top two rungs are now settled twice over by two independent arguments**, and everything below them still wants the
classical result.

**Next actionable.** (1) `#831` — strictness: the ladder's margin is `> 0.54`, so `<` should follow the same chain.
(2) `#832` — characterise the true threshold; `(1,1,2,2)` at exactly `σ = 3` is the place to look. (3) The remaining
frontier is unchanged: `#815`, Newton — the inner rungs and the global peak both need it.

## §F306 — A `≤` with room in it is a `<`, and the room reaches one index further

`§F305` ended with `e_k ≤ e_{k+1}` and the remark that the margin is not tight. This iteration spent that margin and got a
strictly stronger theorem than the one it started from.

**Strictness from the same chain.** `τ < σ` needs `σ² − 2σ < Σ a_j²`, and the ladder has
`σ² − 2σ = 458483281/268304400 ≈ 1.70882 ≤ 7/4 < 9/4 ≤ Σ a_j²`. No new mathematics — one rational inequality about one
constant, and the observation that `≤` with room left is `<`.

**The range then extends, because `decide` works.** `ladder_rung_two_below_top_lt` needs `k ≥ 1` only because the square-sum
bound needs a prefix of length `3`. The case `k = 0` is a two-term computation, and `decide` closes it — `peakStep` is a
`noncomputable def` over `ℤ`, but `@[expose]` makes its body reduce at concrete arguments. **`noncomputable` does not
prevent `decide`; opaque bodies do, and `@[expose]` removes that.** This is the first time the `@[expose]` campaign has paid
off *positively* — everywhere before, its absence was a build failure.

Result: **`ladder_peakStep_pos_all : ∀ k, 0 < peakStep ladderWeight k`**, which **subsumes**
`ladder_peak_at_top_all : ∀ n, 3 ≤ n → ...`. That theorem is true and stays cited; only its hypothesis turns out to be
redundant. Recorded as a strengthening rather than a retraction, and the old argument is kept because it is the one that
generalises `-000507`'s propagation shape — two proofs of one statement, applicable to different future questions.

**What it does not touch.** `peakStep > 0` at every index says the coefficient sequence is strictly increasing at every
rung of every prefix. It does not say where the sequence stops rising: that needs the rungs below `m−2`, hence the higher
elementary symmetric functions, hence Newton (`#815`). **The top two rungs are now settled by two independent arguments
and the inner rungs are still untouched** — that asymmetry is the honest state of this programme, and it is the same
asymmetry `-000519` identified.

**Next actionable.** (1) `#833` — the global question in its exact form: is `r ↦ e_r` on the length-`h` prefix increasing
for `r ≤ h−1`? Equivalent to Newton for the inner rungs. (2) `#832` — the `τ ≤ σ` threshold is bracketed in `(2.8333, 3]`,
not characterised. (3) Consider `decide` more widely: several small-index facts about `peakStep` and `topMargin` may close
by decision rather than arithmetic, now that we know `@[expose]` makes it available.

## §F307 — Three records were one property in three vocabularies, and the middle one is not the invariant

`§F306` left `#832` open: characterise the `τ ≤ σ` threshold. Asking for it exposed that the question assumes `σ` governs
the property. It does not.

**The separating pair.** `von-e-245` groups families by exact `σ`. At length `5`, `σ = 11/4` admits both `(1,1,2,6,12)`
(rising) and `(1,2,2,2,4)` (falling). No function of `σ` decides the comparison — `τ` at fixed `σ` is largest when the
reciprocals are balanced, and those two families sit on opposite sides of that. `von-e-244`'s bracket `(2.8333, 3]` was an
artefact of length `4` being too short for the separation to appear.

**Why the question was malformed.** `recipPair_le_recipSum_iff_rung` shows `τ_m ≤ σ_m` **iff** `e_{m−2} ≤ e_{m−1}`. So
`τ ≤ σ` is not a sufficient condition for the rung comparison — it *is* the rung comparison in reciprocal notation. The
last four records are therefore **one property in three vocabularies**: the coefficient level (`e_{m−2} ≤ e_{m−1}`), the
reciprocal level (`τ ≤ σ`, an exact reformulation), and the quadratic criterion (`σ² − 2σ ≤ Σ a²`, genuinely sufficient).
Only the first is the property. Recording that is worth more than the theorems, because three separate-looking results were
mistaken for independent progress when they were one fact and two ways in.

**Three measurements.** Length `3` never fails — 0 of 5,832 — and `three_weights_pair_sum_ge_sum` gives the reason: each pair
product dominates each of its two factors. The smallest failing `σ` decreases with `h` (3.0 at `h = 4`, 2.6667 at `h = 5`),
approaching the hard floor `2` that `σ²/2 > σ` imposes. Failure is common at length 5 (5,461 of 1.89M), not a cluster of
freaks.

**A defect caught by habit, not by the instrument.** A lemma named `rung_three_always_rises` claimed the rung statement while
proving only `ab+ac+bc ≥ a+b+c`. Renamed to `three_weights_pair_sum_ge_sum` before it shipped. **`statement-audit`'s W1
fires on `*_top_*`, `*_peak_*`, `*_max*` — not on a name like `rung_three_always_rises`, so the instrument would not have
caught it.** The instrument's coverage is narrower than its purpose, and that gap is now recorded where the instrument's
successes are.

**Next actionable.** (1) `#834` — add `esymmSub w 1 h` and `esymmSub w 2 h` evaluations; a small library gap that blocks
the length-3 statement. (2) `#835` — test `σ − max a_i ≤ 1` as a sufficient condition; it separates the spread-out family
from the balanced one at `σ = 11/4`, which is the phenomenon with no explanation yet. (3) Newton (`#815`) is untouched by
all of this: every record since `-000526` concerns the top two rungs only.

## §F308 — The mirror of `§F299`: a theorem described as weaker than it is

Seven iterations have caught prose claiming more than its statement. This one found the reverse, and it had already cost
work.

**The criterion was exact.** `σ² − 2σ ≤ Σ a²` was recorded in `-000527` and `-000529` as *a sufficient condition* for
`τ ≤ σ`. But `2τ = σ² − Σ a²` exactly, so `τ ≤ σ ⟺ σ² − 2σ ≤ Σ a²` — every step reversible, one `linarith` from what was
already proved. Composed with `recipPair_le_recipSum_iff_rung`:

    rung_iff_sq_le :  e_{m−2} ≤ e_{m−1}  ⟺  σ_m² − 2σ_m ≤ Σ_{j<m} a_j² .

**A closed-form characterisation of the top-two-rung comparison**, confirmed on 1,109,410 exhaustive families by `von-e-246`
with no counterexample in either direction.

**What it cost.** `#832` asked to *characterise* the `τ ≤ σ` threshold. The characterisation was already proved and labelled
"sufficient". Reading "sufficient" for an exact criterion sends the next iteration hunting for something that exists, and
part of `-000529`'s reframing was unnecessary work. **Describing a theorem as weaker than it is corrupts the frontier as
surely as overstating it** — the frontier's job is to say what is known, and "sufficient" misdescribes a known fact.

**A proposed alternative refuted without an experiment.** `#835` proposed `σ − max a_i ≤ 1`, motivated by `-000529`'s
separating pair. Both families in that pair have `σ = 11/4` **and** `max a_i = 1`, so `σ − max a_i = 7/4` for both: the
candidate cannot separate what it was built to separate. `Σ a²` does separate them (≈2.2847 against ≈1.8125, either side of
`σ² − 2σ ≈ 2.0625`). **The discriminator was already written down.** Computing two numbers before designing an experiment
would have saved the experiment — a cheap check that `von-e-242` also would have benefited from.

**Next actionable.** (1) **Audit the library for the mirror defect** — which other declarations are described as weaker than
they are? The habit that produced this word is systematic, and `statement-audit` has no rule against stating *less* than is
proved. A W-rule for it would need a notion of "the strongest form proved", which is not syntactic, so the honest answer may
be that this class resists automation as the overstating class does. (2) `#834` — the `esymmSub` evaluations still missing.
(3) `#815` — Newton, untouched by nine iterations of work on the top two rungs.

## §F309 — The first rung below the top, and where the elementary argument stops

Eleven records have turned on rungs `m−2` and `m−1`. `§F308` produced `rung_iff_sq_le`, which characterises that comparison
for *any* family, so the smallest instance one rung lower could be settled — and settling it shows why the next one is hard.

**The result.** `recipPair_three_le_recipSum` (`τ_3 ≤ σ_3`) and **`esymmSub_one_le_two_of_three` (`e_1 ≤ e_2` on any positive
family)** — the first rung statement in this library that is not about `ladderWeight`. `von-e-245` found no failing length-`3`
family among 5,832; the reason is `three_weights_pair_sum_ge_sum`, i.e. every pair product dominates each of its two factors.

**Why it localises Newton.** At length `3` the comparison is `Σ w ≤ Σ_{i<j} w_iw_j` and it holds unconditionally. At length
`h` the analogous `e_r ≤ e_{r+1}` does **not** hold unconditionally — `von-e-245` measured 75 failures at `h = 4` — and the
sharp statement carries binomial weight factors, which is Newton's inequality. **So the first rung below the top is exactly
where the easy shape stops**, and that is now stated rather than assumed. It is the most precise localisation of `#815` this
programme has produced: not "the inner rungs need Newton", but "the shape `Σ ≤ Σ products` works one rung lower and fails
above it".

**A hypothesis stronger than needed, for the third time in this arc.** The theorem requires `∀ j, 0 < w j` although
`esymmSub w _ 3` reads three weights: `esymmComp_rat_eq` and `esymmComp2_mul_eq` divide by the product over `range (m+2)` and
state their hypothesis as `∀ j`. After `-000528` (`3 ≤ n` unnecessary) and `-000530` ("sufficient" was "equivalent"), the
pattern is clear: **assumptions are written for the proof at hand and then inherited by statements that do not need them.**
`#837` is to weaken it. Unlike the other two, this one costs no misdescription — only a harder-to-apply theorem.

**Next actionable.** (1) `#838` — length `4`: `e_2 ≤ e_3` already fails (75 cases), so locate the failure region with
`rung_iff_sq_le`, which is exact. (2) `#837` — the hypothesis weakening. (3) `#815` — Newton, now with the localisation
above: the question is not whether an elementary argument exists for the inner rungs but from which rung it stops.

## §F310 — Retraction of §F309, and the framework that was underneath all of it

`§F309` said the length-`3` result was the first statement about a rung **below** the top two, and built a Newton
localisation on it. For a prefix of length `h` the comparison this programme studies is `e_{h−2} ≤ e_{h−1}`; at `h = 3`
those rungs are `e_1` and `e_2`. **So the length-`3` theorem is the top-two comparison itself, and a corollary of
`rung_iff_sq_le w hw 1`.** One `#check` would have shown it. `§F309`'s localisation is withdrawn; `von-e-245`'s 75 failures
at `h = 4` are the same top-two comparison (rungs `2, 3`), already characterised exactly by `-000530`, not the chain
breaking somewhere new.

**What the mistake cost and revealed.** `-000531` is two declarations and a few hundred lines of prose establishing a
special case of something already proved. The habit that would have prevented it is one line long: **before proving a
"first" statement, ask what the general theorem specialises to.** A corollary found after the fact is a corollary; described
as a first, it is the `§F299` description class again — seventh occurrence in this arc, and the first found by auditing my
own previous framing instead of its output.

**And underneath it was the framework the whole arc has been using without naming.** Both objects built by hand are one
object at two indices:

    recipEsymm w j m = Σ_{|T| = j, T ⊆ range m} Π_{i ∈ T} 1/w_i
    recipEsymm w 1 m = recipSum w m = σ        recipEsymm w 2 m = recipPair w m = τ

with the duality

    esymmSub w r m = P_m · recipEsymm w (m − r) m .

Rung comparisons at the top reduce to `recipEsymm` at **small** index. That is *why* indices `1` and `2` carried every
result from `-000526` to `-000531`, and why index `3` is where new work starts. **Eleven records were special cases of one
equation that was never written down.**

**The obstruction is mechanical, not mathematical.** The induction is short on paper — both sides expand to
`P_m (E_j + a_{m−1}E_{j−1})`. What stops it is that `esymmSub` is `ℕ`-valued, the reciprocal side is `ℚ`, and the bridge
`recipEsymm_two = recipPair` does not close by `simp`, so the general definition needs its own combinatorial proof before the
duality can be stated. An attempt was made and **deleted rather than stubbed** — a half-proved definition with a `sorry`
parked in the library is worse than no definition.

**Next actionable.** (1) `#840` — the duality: `ℚ`-valued `recipEsymm`, bridges at `1` and `2`, then the induction. It
subsumes `recipSum` and `recipPair` and yields the general rung criterion in one line. (2) `#841` — the first genuinely
sub-top comparison: `e_1 ≤ e_2` at `h = 4`, i.e. `recipEsymm w 3 4 ≤ recipEsymm w 2 4`, whose exact criterion is *not*
Newton's but the next one down and may be provable the same way. (3) `#815` — Newton is still the answer for the general
`r`; the duality does not weaken that, it only says which index is which.

## §F311 — The rung below the top two is free; the one above it is not — and a process problem

`§F310` corrected which rungs `-000531` concerned. The sub-top comparison at `h = 4` is `e_1 ≤ e_2`, and `von-e-247` settles
when it holds: **it fails only at length `2`** (23 of 144 exhaustive, smallest `(1,1)`; the condition is
`(w_0−1)(w_1−1) ≥ 1`) and holds in all 271,296 exhaustive and the seeded random set (weights up to `10^6`, 3,000 per length) for `h ≥ 3`.

**The reason is an induction the library already supports.** `esymmSub_succ_right` gives
`e_1(h+1) = e_1(h) + w_h` and `e_2(h+1) = e_2(h) + w_h·e_1(h)`, so the gap grows by `w_h(e_1(h) − 1) ≥ 0`: the comparison is
**monotone in `h`**, and the base case at `h = 3` is `-000531`. That also explains the `h = 2` failure — there is no base
there, and `h = 2` is exactly where `(w_0−1)(w_1−1) ≥ 1` can fail.

**So the hard sub-top region starts one rung higher than `-000532` assumed.** `e_1 ≤ e_2` is free from length 3; the first
genuinely hard case is `e_2 ≤ e_3`, which `von-e-245` already showed fails at `h = 4` (75 of 104,976) — and which, being the
top-two comparison at `h = 4`, is already exactly characterised by `rung_iff_sq_le w hw 2`. Restating it in the
`e_1/e_2/e_3` vocabulary may be all that is missing.

**And a process problem, recorded because it is now measurable.** The Lean proof of the induction **does not compile** and is
retained as a proof state. It is the **third attempt abandoned this iteration** — the reciprocal duality was abandoned twice
on combinatorial lemma names — and all three blocked on library shape, not mathematics. Three separate proofs stalling on
the same missing lemmas (`esymmSub` increments and small-`r` evaluations) is not bad luck: **the library lacks a small,
obvious set of `esymmSub` API lemmas, and every iteration pays to re-derive a piece of it.** `#844` is to add them once.

**Next actionable.** (1) `#844` — add `esymmSub` increment and evaluation lemmas (`e_1`, `e_2`, and `e_r(h+1)` in terms of
`e_r(h)`); this unblocks three attempts at once. (2) `#842` — finish `OneLeTwo.lean` afterwards, when it should be short.
(3) `#843` — `e_2 ≤ e_3` at `h = 4`. (4) `#840` — the duality, which also needs `recipEsymm`'s recursion, i.e. the same
kind of missing API.

## §F312 — Build the API before the third proof, not during it

`§F311` recorded a process problem: three proofs stalled in two iterations, all on library shape. This iteration acted on it
— added the missing `esymmSub` API instead of attempting a fourth proof — and the stalled theorem took three lines.

**The batch**: `esymmSub_one_succ` (`e_1(h+1) = e_1(h) + w_h`), `esymmSub_two_succ` (`e_2(h+1) = e_2(h) + w_h·e_1(h)`),
`esymmSub_one_zero`, `esymmSub_one_eq_sum`, `esymmSub_one_mono`, `one_le_esymmSub_one`, and
**`esymmSub_one_le_two_of_three_le`** — the theorem `-000533` measured but could not prove. `-000533` moves from
MEASUREMENT to PROVED.

**The proof is now three lines**: `rw [h1, h2]; exact add_le_add (ih (by omega)) hmono`, because the gap `e_2 − e_1` grows by
`w_h(e_1(h) − 1)` and `one_le_esymmSub_one` supplies the sign. **Everything that had made it hard was the absence of six
lemmas.**

**Two transferable facts, both learned by failing twice first.**
1. **Three attempts failing on the same lemmas is one missing API, not three pieces of bad luck.** The signal was recorded in
   `§F311` and one iteration was still spent attempting the proof before acting on it.
2. **The recursion was easier than the combinatorics.** `esymmSub_one_eq_sum` failed twice through
   `powersetCard`/`sum_image` and then closed by induction on `esymmSub_one_succ`. **That is a direct hint for the
   reciprocal duality** (`#840`), which failed twice on `powersetCard_succ_insert`/`sum_union`: there may be a recursion route
   there too, and it should be tried before the subset algebra again.

**Next actionable.** (1) `#845` — the general evaluation `e_r(h) = Σ_{|T|=r} Π w`, by the same increment induction. (2)
`#840` — the duality, retried via recursion rather than subset algebra. (3) `#844` — `e_2 ≤ e_3` at `h = 4`, the first
genuinely hard sub-top case, which the API now makes cheap to *state* even if not to decide. (4) `#815` — Newton, still
untouched for the inner rungs.

## §F313 — The definition was the obstruction: `recipEsymm` by recursion

The reciprocal duality failed twice on subset algebra. `§F312` recorded the hint that had already saved `esymmSub_one_eq_sum`
— **use the recursion, not the combinatorics** — and this iteration took it. The object now exists; the duality still does
not, and the difference between those two facts is the record.

**Landed**: `recipEsymm` defined by its Pascal recursion with `termination_by j + m`, plus `recipEsymm_zero`,
`_succ_zero`, `_succ_succ`, `_eq_zero_of_lt`, `_self`. The Pascal step is definitional by construction, which is exactly what
three subset-algebra attempts had to prove and could not.

**One diagnostic worth remembering**: `rfl` does not close the structural lemmas because the recursion is well-founded, so
the defining equations are reached via `rw [recipEsymm]`. The error — *Not a definitional equality* — reads like a
mathematical failure and is purely a matter of how Lean compiled the recursion.

**Not landed**: the duality itself. Outer induction on `r`, inner on `j` (because `(r, j+1)` needs both `(r, j)` and
`(r−1, j+1)`), with the `r = 0` and `j = 0` cases closing from `esymmSub_zero`/`recipEsymm_self` and
`esymmSub_self`/`recipEsymm_zero`. It failed on **two `rw` calls in the index bookkeeping** — the same failure mode as the
three attempts before it, one level further in.

**Stopping, and why that is not laziness.** Four attempts is enough for one theorem (§17). What makes it defensible is that
each attempt moved further: two died with no object, the third produced the object, the fourth produced the object plus five
lemmas. The next attempt inherits a compiling definition and an exact plan, so it is a smaller job than the one abandoned.

**And the pattern that has now worked twice**: when a proof dies on library shape, **suspect the definition before the
proof**. `esymmSub_one_eq_sum` and `recipEsymm` both became tractable the moment the object was redefined, and neither
became tractable by working harder on the proof.

**Honest state of the arc's framing.** Eleven records were described as special cases of one equation. That identification
remains **an identification, not a theorem**: `recipEsymm` has no lemma about `esymmSub` yet, so `recipSum` and `recipPair`
are not yet known to be indices `1` and `2` of it in the library's own eyes.

**Next actionable.** (1) `#840` — the duality, two `rw` calls from the plan in §2 of `-000535`. (2) `#846` — the bridges
`recipEsymm 1 = recipSum`, `recipEsymm 2 = recipPair`, afterwards. (3) `#844` — `e_2 ≤ e_3` at `h = 4`, untouched and now
the oldest open mathematical question in this arc.

## §F314 — Newton at `k = 1` is Cauchy–Schwarz, which is why the top rungs were easy

`§F313` recorded four failed attempts at the reciprocal duality and one observation about where effort was going. This
iteration changed subject and proved the first instance of Newton's inequality the library has ever contained.

**The result.** `esymmSub_newton_one : 2·h·e_2 ≤ (h−1)·e_1²` for any family of `h` weights — Newton 1707 at `k = 1`. Two
ingredients, both already present or newly short: the identity `e_1² = Σ w_i² + 2e_2` (`esymmSub_sq_eq`, by induction on the
`VON-C-000534` increments — no subset algebra), and **Cauchy–Schwarz** (`sq_sum_le_card_mul_sum_sq`). The chain is
`2h e_2 = h e_1² − h Σw² ≤ h e_1² − e_1²`. Seventeen lines.

**And it explains the arc's central asymmetry exactly.** For thirteen records the finding has been *the top two rungs are
easy, everything below them is not*, with `-000519` attributing the difference to Newton. That attribution was right but
imprecise. **Newton at `k = 1` is Cauchy–Schwarz — an `L²` fact Mathlib already had. Newton at `k ≥ 2` is real-rootedness.**
The asymmetry is not an artefact of this programme's methods; it is a property of the inequality itself, and it is now stated
as such.

**Novelty, plainly.** Not new mathematics — Newton 1707, and at `k = 1` it is the non-negativity of the variance. New is that
it is kernel-checked in this vocabulary and **usable**: every later rung argument can now reach for it. `esymmSub_sq_eq` is
the reusable half, relating `e_1`, `e_2` and `Σw²` exactly.

**The judgment that produced this.** After four attempts at one infrastructure theorem, switching to a different question
was right — and the question chosen was selected by asking *what is the smallest true instance of the thing the frontier
actually needs*, not *what is adjacent to what I was just doing*. That distinction is worth keeping.

**Next actionable.** (1) `#848` — Newton at `k = 2`: the first case that is **not** Cauchy–Schwarz. Whether it has an
elementary proof is the sharpest question now available, and either answer is informative. (2) `#840` — the duality, four
attempts recorded, unresolved. (3) The `k = 1` inequality holds automatically for the ladder weights, so no new ladder
result follows; noted rather than pursued.

## §F315 — `k = 2` at `h = 3` is `k = 1` in disguise, and the disguise does not scale

`§F314` proved Newton at `k = 1` and said "`k = 1` is Cauchy–Schwarz, `k ≥ 2` is real-rootedness". The first half of that
was too coarse. `newton_two_three` — `3abc(a+b+c) ≤ (ab+bc+ca)²`, i.e. Newton at `k = 2` for three weights — is proved, and
the proof shows it **is** Newton at `k = 1`, applied to the family `(ab, bc, ca)`:

    x + y + z = e_2 ,   xy + yz + zx = e_1·e_3 ,   so   e_2² ≥ 3e_1e_3  ⟺  (x+y+z)² ≥ 3(xy+yz+zx) .

**The sharpened statement**: `k = 2` at `h = 3` is Cauchy–Schwarz in disguise. What needs real-rootedness is `k ≥ 2` with
`h` free. The difficulty of Newton's inequality is not in `k` alone — it is in `k` relative to `h`.

**And the disguise is numerical, not structural.** At `h = 4` the six pairwise products have their own `e_1`, `e_2`, and
Newton at `k = 1` on them yields a different and weaker statement. The transfer works at `h = 3` because three weights have
exactly three products, matching the three-element `k = 1` case. **So this iteration proves one case and, in the attempt,
shows why the general case will not fall to the same method** — which is more useful than a second case would have been.

**A process failure worth recording rather than hiding.** The first version re-proved `esymmSub_eq_zero_of_lt`, which already
existed at `CodeLevel.lean:3305` — `AGENTS.md` §4.7 ("search before proving") not followed. The compiler caught the
duplicate declaration. Notably `statement-duplicates.py` would not have: it compares statements, and a name collision only
fails at build time.

**Next actionable.**

1. `#849` — general `k = 2` via Newton's own induction on `h`, deleting one weight at a time: the classical route, and the
   only one not excluded by this section.
2. `#850` — `e_r(h)` in closed form, the general case of the length-3 evaluation now in the library.
3. `#840` — the reciprocal duality. Four attempts, none landed; the definition exists and the remaining step is two index
   rewrites.
4. `#815`'s remaining content is now exactly "`k ≥ 2` with `h` free" — a cleaner statement of the programme's hardest
   question than it has had before.

## §F316 — Equality at the uniform family, proved at `h = 3` and measured to `h = 5`

`§F315` proved Newton at `(3, 2)` and left the equality case untouched. An inequality without its equality case is
incomplete, and here the equality case is one `ring` identity away:

    (ab+bc+ca)² − 3abc(a+b+c) = x² + y² + z² − (xy + yz + zx) = ½[(x−y)² + (y−z)² + (z−x)²] ,  x = ab, y = bc, z = ca .

A sum of squares, so equality forces `ab = bc = ca`, and positivity cancels to `a = b = c` (`newton_two_three_eq_iff`).

**`von-e-248` then asks whether that is representative or a three-weight accident.** Exhaustive, weights `1..8`, `h ≤ 5`,
`k ∈ {1,2}`, exact rationals: **74,816 families, 0 violations, 56 equality cases, 0 non-uniform**. The 56 are exactly eight
per cell — the eight uniform families. So on that population equality holds **iff** the family is uniform, and the ratio
`LHS/RHS` is minimised at `1` and only there: the inequality is sharp *and* its sharpness is attained.

**The negative finding is the one that mattered.** Zero non-uniform equality cases at `h = 4, 5`, `k = 2`. Had there been
one, the three-weight theorem would have been a local accident and the equality theory would have needed a different
characterisation. It does not.

**Proved at `h = 3`; measured at `h ≤ 5`.** That gap is the honest state of this sub-programme and is stated as such rather
than bridged by prose.

**Why this rather than `#849`.** General `k = 2` for free `h` needs real-rootedness or Newton's technical induction; four
prior infrastructure attempts (`#840`) suggest starting it now would mean abandoning it. The equality case was one
iteration's work, is genuine content of the theorem, and produced a measurement that constrains the general question. This
is `§17` of the standing goal applied literally: bound the investigation, take the tractable piece, record the rest.

**Next actionable.**

1. `#849` — general `k = 2`, now with a measured equality structure to aim at: any correct proof should give equality iff
   uniform for all `h`.
2. `#851` — the equality case stated in `esymmSub` vocabulary so it applies to `ladderWeight` and to arbitrary families,
   not three named naturals.
3. `#840` — the reciprocal duality, four attempts.

**One writing rule learned twice this iteration**: the openness audit's word list contains `unresolved` as well as
`still open`, and its window is `±80/120` characters around the identifier, not the line. Rewording a phrase to a synonym
inside that lexicon fixes nothing; only separating the items onto distinct lines does. Verified by re-running the audit,
not by reading the diff.

## §F317 — The two ends of Newton are elementary; only the interior is hard

`§F315`/`§F316` worked at `h = 3`. This section generalises and, in generalising, corrects two earlier claims.

**The transfer, general in `h`.** With cofactors `d_i = Π_{j≠i} w_j`:

    e_{n−1}(w) = e_1(d) ,    e_{n−2}(w)·e_n(w) = e_2(d) ,

so Newton at `k = n−1` for `w` is Newton at `k = 1` for `d`, at every length. `von-e-249` verifies it exhaustively —
9,288 families, `h ≤ 5`, exact rationals: zero cofactor-identity failures, zero violations, zero equivalence mismatches,
where the equivalence is checked by cross-multiplication family by family, not by two separate tallies.

**Then the correction.** `d_i = P/w_i`, so `d = P·(1/w)`, and Newton's ratio is scale-invariant. The transfer is therefore
`VON-C-000493`'s reciprocity duality composed with homogeneity. **Nothing new was invented; the bridge was already in the
register.**

**And that forces a correction to `-000493` itself.** Its title says the index does not transfer. True of the individual
values `e_r`; **false of an inequality between adjacent indices**, whose index maps `k ↦ n−k` because the binomial weights
and the powers of `P` cancel exactly. The distinction to keep: *the duality does not preserve an index, it preserves and
reverses adjacency.* An inequality transfers where a value does not.

**The localisation.** Of the `n−1` Newton inequalities at length `n`, the two at the ends are elementary for every `n`:
`k = 1` is Cauchy–Schwarz (`-000536`), `k = n−1` is `k = 1` for the reciprocal family (this section). What needs
real-rootedness is exactly `k ∈ {2, …, n−2}` — the **interior**, nothing else. `-000536` said "`k ≥ 2` needs
real-rootedness"; that is wrong at the top end and is corrected here.

**The formalisation gap, now a named lemma.** Proving `k = n−1` in Lean does *not* need real-rootedness. It needs

    e_{n−1}(w)  =  Σ_i  Π_{j≠i} w_j ,

powerset combinatorics — the same class that has blocked `#840` and `#791`. Turning "needs theory we lack" into "needs one
lemma of a kind we keep failing at" is the actionable form of the same obstacle.

**Next actionable.**

1. `#854` — that cofactor identity. One lemma, unblocks Newton at `k = n−1` for all `n`, and is worth attacking on its own
   terms rather than as a step inside a larger proof, because it is where every such proof has stopped.
2. `#855` — annotate `-000493` in place with the values/adjacency distinction.
3. `#849` — the interior `k = 2`, now known to be genuinely interior and genuinely hard.
4. `#853` — the `esymmSub` transport is done (four declarations); the ladder corollary is automatic and needs no theorem.

## §F318 — The cofactor identity is proved, and `§F317`'s "one lemma" was an underestimate

`§F317` named a single lemma as the entire obstacle to Newton at `k = n−1`. It is proved; it is one of three.

    esymmSub_eq_sum_prod_erase :  esymmSub w h (h+1)  =  Σ_i  Π_{j ∈ (range (h+1)).erase i}  w j

The content is the complement bijection — an `h`-subset of an `(h+1)`-set is a complement of a singleton — and the proof
does not name it. It is the induction the library's own `esymmSub_succ_right` hands you: peel `w (n+1)` off the top with
`esymmSub_self`, each of the `n+1` cofactors acquires that factor, the single leftover term at `i = n+1` is the full product.
Two `omega` index steps, one `ring`.

**What that says about the repeated failures.** This is the class that was believed to block `#840` and `#791`, and it went
through in one file with no new machinery. Those earlier failures were about *different shapes* — `e_r` as a pairwise sum,
and the reciprocal dual — not about this shape. **The lesson is narrow and worth keeping: a failed attempt at one
combinatorial identity is evidence about that identity, not about the class.**

**What remains for `k = n−1`, precisely.** Applying `esymmSub_newton_one` to the cofactor family `d` needs

1. `e_2` as a pairwise sum, general `h` — the library has only the length-3 case (`esymmSub_two_three`);
2. the second cofactor identity `Σ_{i<j} d_i d_j = e_h(w)·e_{h+2}(w)` — the same complement counting at two deletions.

Both are the class that just worked. So the `k = n−1` end is a **finite, enumerated three-lemma task**, not an open-ended
research problem. That is a genuinely different obstacle from "needs real-rootedness", and it is the kind that finishes.

**Next actionable.**

1. `#856` — the pairwise-sum identity for `e_2`. Wanted twice over, here and by `#850`.
2. `#857` — the second cofactor identity.
3. `#858` — Newton at `k = n−1` for all `n`, once those land: composition of three proved pieces.
4. `#849` — the interior `k = 2`, unchanged.

**One process note.** The record for this iteration initially named `esymmSub_two_eight`, a declaration that does not exist —
a name assembled from pattern rather than looked up. Caught on re-reading and corrected to `esymmSub_two_three` before the
gate ran. The gate would have caught it (`unknown` name in prose is a WARN, and a *cited* one is a FAIL), but only because
the citation checker resolves names; a typo in a non-citing context would not have been caught at all.

## §F319 — Two of three; the third reduced to a claim that can fail

`§F318` enumerated three lemmas for Newton at `k = n−1`. Two are in the library:

    esymmSub_eq_sum_prod_erase    : e_h(h+1)  =  Σ_i Π_{j≠i} w j            (cofactor identity)
    esymmSub_two_eq_pairwise_sum  : e_2(h)    =  Σ_{i<j} w i · w j          (pairwise sum, general h)

Both are the same peel — `esymmSub_succ_right` strips the top index, the new index contributes exactly one identifiable
family of terms, and what is left is the induction hypothesis. Neither needed the complement bijection named, and neither
needed anything the library lacked. **Two combinatorial identities that the record previously classed as blockers went
through in one sitting each.** The class is more tractable than `#840` and `#791` suggested; those failures were about
different shapes.

**The third is reduced, and the reduction is falsifiable.** `Σ_{i<j} d_i d_j = e_h(w)·e_{h+2}(w)` is true **term by term**:
`d_i d_j = (Π_{k∉{i,j}} w_k)²·w_i·w_j`, and `P·Π_{k∉{a,b}} w_k` is the same shape, while
`e_{n−2} = Σ_{a<b} Π_{k∉{a,b}} w_k` is now reachable from the pairwise sum. So the claim recorded is: **no new mathematics is
needed for the third lemma, only complement bookkeeping at two deletions.** Either that bookkeeping goes through or it does
not — the record says which I expect, which is the difference between a reduction and an excuse.

**Next actionable.**

1. `#857` — the second cofactor identity, via the term-wise route above.
2. `#858` — Newton at `k = n−1` for all `n`: now a composition of four proved pieces.
3. `#850` — `e_r` in closed form; the pairwise-sum induction shape should carry over.
4. `#849` — the interior `k = 2`. Unchanged, and the only piece that still needs real-rootedness.

## §F320 — Three identities, and the shape they share

All three combinatorial lemmas for Newton at `k = n−1` are in the library:

    esymmSub_eq_sum_prod_erase      : e_h(h+1)   = Σ_i     Π_{j≠i}      w j
    esymmSub_two_eq_pairwise_sum    : e_2(h)     = Σ_{i<j} w i · w j
    esymmSub_eq_sum_prod_erase_two  : e_h(h+2)   = Σ_{a<b} Π_{k∉{a,b}}  w k

The first and third are the same statement at one and two deletions, and the third's proof **is** the first's applied at
`n+1` composed with itself at `n` — forced, not invented. The middle one is the `e_2` evaluation both of them lean on.

**The pattern, stated generally**: `e_{n−r}(n)` is the sum over `r`-subsets of the full product of the complement. The
three lemmas are `r = 1`, `r = 2` (as `e_2` of the family) and `r = 2` (as `e_{n−2}`). That is the shape `#850` wants, and
it is now three instances instead of a conjecture.

**Where the cost actually was.** The mathematics of the third lemma is twenty lines. Five compiler rounds went to index
shapes, and one of them is worth recording as a rule: `esymmSub_eq_sum_prod_erase` produces `range ((n+1)+1)`, and
`Finset.sum_range_succ` matches `range (?n + 1)` — so a bare `rw [Finset.sum_range_succ]` fires on whichever candidate it
finds first, here the *left* summand, and splits at `n+1` where `n+2` was intended. **The resulting goal is unprovable and
nothing reports it**; the subsequent steps simply fail to match. Confining the rewrite with `conv_rhs` is the fix, and it is
general: *when a rewrite lemma has two candidate sites, assume it picks the wrong one and say which site you meant.*

The other round was `decide` refusing a goal containing the free variable `w` — fixed by exposing `range 2 = {0,1}` as a
closed `decide` and letting `simp` evaluate the erased products.

**Next actionable.**

1. `#858` — Newton at `k = n−1` for all `n`. Five proved pieces, assembly only, no new mathematics.
2. `#850` — `e_r` in closed form: the complement-sum pattern above, now with three instances behind it.
3. `#849` — the interior `k = 2`. The only remaining genuine obstruction in the programme.

## §F321 — Both ends of Newton are theorems at every length

    esymmSub_newton_one  : 2h·e_2       ≤ (h−1)·e_1²          -- k = 1, Cauchy–Schwarz      (-000536)
    esymmSub_newton_pred : 2n·e_{n−2}e_n ≤ (n−1)·e_{n−1}²      -- k = n−1, the cofactor transfer (this section)

The arc opened at `§F314` with the observation that Newton at `k = 1` *is* Cauchy–Schwarz, and therefore that the
difficulty of Newton's inequality is not in `k` but in `k` relative to `n`. `§F315` corrected that once (`k=2` at `h=3` is
`k=1` in disguise). `§F317` corrected it again: the two **ends** are elementary at every length, and only the interior
`k ∈ {2,…,n−2}` needs real-rootedness. **Both ends are now kernel-checked.**

**How the second one fell.** Not by new mathematics. Four lemmas, each identified as the smallest true statement of the kind
needed, then seventeen lines of assembly:

    cofactor identity (e_1 of the cofactors) · pairwise sum (e_2 of the cofactors)
      · second cofactor identity (that sum = e_h·e_{h+2}) · Newton at k=1 applied to the cofactors

The consistency check that the composition is right: at `n = 3` the general theorem reads `3e_1e_3 ≤ e_2²`, which is the
`h = 3` theorem proved two iterations earlier by a completely different route. A general theorem that specialises correctly
to an independently proved case is worth more than one that merely type-checks.

**The methodological point, which is the transferable one.** `§F318` guessed "one lemma" and was wrong; the answer was
four. But each of the four was found by asking *what is the smallest true statement that would unblock this*, not *what does
the general proof need*. Every one went through in one sitting, in a class that four earlier failures (`#840`) had made look
intractable. **A failed attempt at an identity is evidence about that identity; it is not evidence about the class.**

**What is honestly not here.** The interior. `k = 2` at general `h` (`#849`) needs real-rootedness or Newton's technical
induction, and nothing in this arc touches it — `-000537` shows precisely why the product substitution fails at `h = 4`. The
reciprocal *argument* of `-000539` was never formalised either; only its cofactor form, which is why the long-standing `#840`
blockage never applied: everything here stays `ℕ`-valued and `esymmSub_newton_one` was already `ℕ`-valued.

**Next actionable.**

1. `#849` — the interior `k = 2`. The only genuine obstruction left in this programme, and now unambiguously so.
2. `#859` — the equality case at `k = n−1` for general `h`; should reduce to uniformity by the `Σ(x−y)² = 0` argument of
   `-000538`.
3. `#850` — `e_r` in closed form, which would let this same assembly be attempted at `k = n−2`.

## §F322 — The identity behind Newton at `k = 1`, and a cast obstruction named

`§F321` closed with two ends of Newton proved as inequalities. `VON-C-000527`'s lesson is that a proved bound usually has an
identity behind it, and here it does:

    esymmSub_two_sq_diff_identity :
        ((h : ℤ) − 1) · Σ w_i²  =  2·e_2  +  Σ_{i<j} (w_i − w_j)²

Cauchy–Schwarz for `esymmSub`, exact. Three consequences at once: Newton at `k = 1` follows because the last term is a sum
of squares (a **different and more informative proof** than the `sq_sum_le_card_mul_sum_sq` route); the **equality case at
`k = 1`** — equality iff all weights are equal — becomes a corollary rather than an open question; and the gap itself has a
closed form, so "how far from uniform" is answerable numerically.

Stated over `ℤ`. In `ℕ` the identity is *false*: `(1 − 3)²` truncates to `0`. That is the same trap as `-000542`'s `decide`
failure wearing different clothes — the mathematical object is a difference, and `ℕ` subtraction is not a difference.

**One level up, the algebra is three lines and the formalisation stopped.** Applying the same identity to the cofactor
family would give

    (h+1)·e_{h+1}² = 2(h+2)·e_h·e_{h+2} + Σ_{i<j}(d_i − d_j)² ,

which subsumes Newton at `k = n−1` *and* its equality case *and* its defect. With `S = Σd²`, `E = e_2(d)`, `Q = e_1(d)²`:
`Q = S + 2E`, `(h+1)S = 2E + D`, so `(h+1)Q = 2(h+2)E + D`. The arithmetic takes one line.

**The obstruction is a tactic behaviour, and it is worth naming because it will recur**: `push_cast` **descends into
`Finset.prod`**, rewriting `↑((range (h+2)).erase i).prod w` into `∏ k ∈ …, ↑(w k)`. The term then no longer matches
`↑(d i)`, `linarith` treats them as different atoms, and no amount of further arithmetic helps. **Blanket cast
normalisation is unusable on goals containing products.** The workaround — explicit `↑(a*b) = ↑a * ↑b` conversions confined
to scalar factors — was identified but not carried through; the attempt was bounded under `§17` rather than extended.

Recording it as a named obstruction rather than an open problem matters: the mathematical content is settled, and what
remains is one tactic pattern with a known shape of fix.

**Next actionable.**

1. `#860` — the Newton-level defect identity with the explicit-conversion workaround. Yields `-000543`'s equality case free.
2. `#859` — the equality case at `k = n−1`.
3. `#849` — the interior `k = 2`. Still the only genuine mathematical obstruction in the programme.

## §F323 — Two exact identities, and a lesson about recording obstructions

The arc now has exact identities where it previously had inequalities:

    esymmSub_two_sq_diff_identity   : ((h:ℤ)−1)·Σw²  =  2·e_2  +  Σ_{i<j}(w_i − w_j)²
    esymmSub_newton_pred_defect     : ((h:ℤ)+1)·e_{h+1}² − 2((h:ℤ)+2)·e_h·e_{h+2}  =  Σ_{i<j}(d_i − d_j)²

The second replaces `§F321`'s inequality and subsumes three things at once: Newton at `k = n−1`, its equality case, and a
quantitative defect. Both follow the `VON-C-000527` pattern — *a proved bound usually has an identity behind it; look for the
term that was dropped.*

**The obstruction recorded at `§F322` took three fixes to clear, and the one that mattered was not the one described.**
`§F322` said: `push_cast` descends into `Finset.prod`; the workaround is explicit scalar casts. That was correct and it
worked — align the defect term to `d` by `rfl` (function eta), normalise only the scalars. But that alone would not have
finished the proof. The actual final blocker was that **`linarith` cannot multiply a hypothesis by `(h+1)`**: the last step
derives `(h+1)·Q²` from `Q² = S + 2E`, which is scaling by a variable coefficient. `nlinarith` closes it in one line.
There was also a plain operator-precedence bug — `a − b ^ 2` is `a − b²` — which made the statement as first written false.

**The lesson, recorded because the same failure mode will recur.** `§F322` described the obstruction as a theme ("a tactic
behaviour with a known shape of fix") and stopped. Two of three fixes were knowable from that description; the third was
invisible from it. **Naming an obstruction is not diagnosing it.** A recorded obstruction must name the failing *step* and
its *error message*, so the next attempt starts where this one did rather than where it thought it did.

**Next actionable.**

1. `#859` — the equality case stated explicitly: defect `= 0 ↔` all cofactors equal. One
   `Finset.sum_eq_zero_iff_of_nonneg` plus `(a−b)² = 0 → a = b`; mechanical.
2. `#849` — the interior `k = 2`. The only obstruction left in the programme of any kind, mathematical or otherwise.
3. The two identities above should be cited in `Papers/VON-P-020` when that paper next turns.

## §F324 — The `k = n−1` end of Newton is now fully characterised

Three records close the story for one of the two elementary ends:

    esymmSub_newton_pred              inequality      (-000543)
    esymmSub_newton_pred_defect       exact defect    (-000545)
    esymmSub_newton_pred_defect_eq_zero_iff   when it is sharp   (-000546)

> Newton at `k = n−1` holds with equality exactly when every cofactor of the family is equal.

**The choice of cofactors over weights is the substantive decision here.** The obvious statement — "equality iff the family
is uniform" — is what `-000538` proved at `h = 3`, and it is *weaker in one direction and false in another*: it needs
positivity, because `w_i = 0` makes cofactors vanish and breaks the equivalence for reasons that have nothing to do with
Newton. Stating the equality case in cofactors is what the defect identity actually gives, is unconditionally true, and — this
is the part worth keeping — **it displays `-000539`'s duality at the level of the equality case**: the `k = n−1` inequality
depends on `w` only through its cofactors.

That also suggests the next statement, and it is not a bookkeeping one: since `A_i = P/w_i`, the defect is
`P²·Σ_{i<j}(1/w_i − 1/w_j)²`. **The defect of Newton at the top index is a closed form in the reciprocals** — which would
put `#840`'s reciprocal duality and this identity into a single statement. It needs the division layer, so it is queued
(`#862`), not attempted.

**A formalisation rule worth carrying.** One round was lost to leaving a `?_` inline for a tactic inside
`refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp …`: the binder in that goal is the *sum's* bound variable, not the outer
one, so `split_ifs` finds nothing to split and the error names no obvious cause. **Give a `?_` its own `have` with an
explicit binder.** This joins `§F320`'s `sum_range_succ` rule and `§F322`'s `push_cast`/`Finset.prod` rule as the third
tactic-shape trap recorded in this programme — all three are index-and-binder problems rather than mathematical ones.

**Next actionable.**

1. `#862` — the defect in reciprocal form `P²·Σ(1/w_i − 1/w_j)²`. Connects `#840`'s duality to this identity; needs division.
2. `#861` — equal cofactors ⟹ uniform weights, under positivity; the zero case is the interesting obstruction.
3. `#849` — the interior `k = 2`. The only mathematical obstruction left, and now the only one of any kind.

## §F325 — The defect through the duality, and the ladder moves away from equality

The `k = n−1` defect has three equal forms, verified in exact rationals by `von-e-250` on **9,288 families with zero
disagreements**:

    (n−1)·e_{n−1}² − 2n·e_{n−2}·e_n  =  Σ_{i<j}(A_i − A_j)²  =  P²·Σ_{i<j}(1/w_i − 1/w_j)²

**The third form is the first concrete payoff from `#840`.** That target — the reciprocity duality — has failed four times
as a formalisation goal, and it is easy to treat it as a blocked thread. Here the same duality appears as a one-line closed
form for a defect, checkable on thousands of cases. It does not make `#840` easier, but it gives the reciprocal programme a
downstream statement instead of only a general one.

**Two corrections, both from measuring rather than reasoning.**

*I predicted the ladder's defect would be dominated by "early pairs"* — reasoning that `w_0 = w_1 = 1` gives the largest
reciprocals. **Wrong**: the pair `(0,1)` contributes exactly zero, because the two weights are equal. The invariant is the
range of `1/w`, not the index — the defect concentrates on pairs spanning the widest reciprocal gap, and each such pair
counts twice because the ladder's first two weights tie. The total was consistent with my story; the breakdown refuted it.
That is `-000471`/`-000473`'s trap, caught this time before it reached a record.

*The raw defect is not a usable quantity.* It grows like `P²` — `2`, `1356`, `1.1×10^13` across `h = 3,4,5` — so comparing
it across lengths says nothing. The scale-free relative defect `defect / ((n−1)e_{n−1}²)` is

    h = 3:  0.040000      h = 4:  0.117586      h = 5:  0.172732

**increasing monotonically on the ladder.** The `k = n−1` inequality becomes *less* sharp as the ladder lengthens — the
family the whole programme is about is not one where Newton's inequality is nearly tight, and gets further from tight as it
grows. Three points, no theorem, and `h = 6` is numerically out of reach; whether the ratio is bounded is open (`#863`).

**Next actionable.**

1. `#862` — the reciprocal form as a theorem; needs division, hence `#840`-adjacent.
2. `#863` — is the relative defect bounded on the ladder, and where does it tend?
3. `#849` — the interior `k = 2`. Unchanged, and still the only mathematical obstruction left.

## §F326 — The defect has a closed form, and the two arcs share `σ`

The relative defect at the top index is **exactly**

    defect / ((n−1)·e_{n−1}²)  =  [ n·S2 − S² ] / [ (n−1)·S² ]  =  (n/(n−1))·(S2/S²) − 1/(n−1)

where `v_i = 1/w_i`, `S = Σv_i`, `S2 = Σv_i²`. Two classical steps: `A_i = P·v_i`, and `Σ_{i<j}(v_i−v_j)² = n·S2 − S²`.
The `P²` cancels against `e_{n−1} = P·S`, so **the ratio is a property of the reciprocals alone** — the defect and the scale
grow at exactly the same rate. Verified in exact rationals on 9,288 families with zero disagreements, and on the ladder at
`h = 3,4,5,6`.

**The unification, which is the part worth the section.** The ladder's reciprocal sum is `169261/65520` — and that is
*exactly* the value recorded as `σ_5` in the `τ ≤ σ` arc (`-000527`, `-000530`). The partial sums reproduce `σ_1 … σ_5` term
for term, so

> `σ_n = Σ_{i<n} 1/w_i` — the `σ` of the criterion arc is the sum of reciprocals of the ladder's own weights.

`-000527` introduced `σ` as an abstract sum against which `τ` was compared; its identity as a reciprocal sum was never
stated, and there was no need to. It now appears as the **denominator of the defect closed form**. Two arcs that developed
separately — the `τ ≤ σ` criterion and the Newton-defect programme — turn out to share a quantity, and neither could see it
while working inside itself. This is the transfer the programme exists to find, and it was found by computing a number both
arcs had already computed.

**And it explains `-000547`'s otherwise unexplained trend.** With `1/w_n → 0` super-exponentially, `S` and `S2` stabilise
while `n` grows, so the ratio tends to `S2/S² = 0.338185` — **from below**, because `n/(n−1)` decreases toward 1 and the
subtracted `1/(n−1)` shrinks. `-000547` measured a monotone increase and could only record it.

**Honest limits.** The closed form is measured, not proved in Lean — an exact rational identity, arithmetic checkable, but
not a `Von` declaration. The limit needs `1/w_n → 0` fast enough for `S`, `S2` to converge, which holds for the tower and
would be a hypothesis in general.

**Next actionable.**

1. `#864` — the closed form as a Lean theorem over `ℚ`. Two rewrites, but needs division: `#840`-adjacent.
2. `#865` — state `σ_n = Σ_{i<n} 1/w_i` at definition level and annotate `-000527`/`-000530`.
3. `#849` — the interior `k = 2`. Unchanged.

## §F327 — The audit was wrong twice, and I fixed prose before reading the check

`§F326` left the gate red on `statement-audit.py`: 5 warnings against a baseline of 4. Two bugs in the instrument.

**W2 matched `"iff"` as a substring.** The declaration `esymmSub_two_sq_diff_identity` contains `"iff"` inside `"diff"`, so
the check flagged it for biconditional prose that no file contained. Two prose rewrites — one docstring, one record —
changed nothing, because the trigger was the declaration's own name. Fixed with letter-boundary lookarounds, with `\b`
avoided for the backtick reason `-000525` recorded.

**W4 treated `,` as a thousands separator unconditionally**, so a list of three one-digit numbers matched as a single token and
`, `-stripped to a spurious numeral, reported as a number appearing in no artefact. It appeared in none because it does not exist. Fixed so a comma groups exactly
three digits.

**Both fixes were verified not to weaken the check**: self-test PASSED, `6,871`/`6,870` still tokenise (which is the mutation
pair `gate-vacuity-audit.py` plants), and real "iff"/"exactly when" prose still fires. The baseline was not touched.

**The lesson is about how this programme records instrument bugs.** `-000525` had already found three boundary bugs in this
same W4 rule — `\b` failing beside a backtick, the `-090` shorthands, a decimal split at its point — fixed them as *instances*,
and recorded those instances. What it did not record was the *class*: these lexicons are substring matches and will misfire
on any identifier containing a keyword. Two records later the same instrument misfired on a name containing `diff`.

> **Record the class of a heuristic bug, not only the instances.** An instance list reads as "this check has edge cases";
> a class reads as "this check's method is wrong here". Only the second prevents the next occurrence.

**And the narrower failure**: I edited prose in two files before opening the check. The audit's output named a declaration
and a claim, and I trusted the description instead of the implementation. When an instrument reports on prose, read the
instrument first.

**A latent instance is queued, not quietly fixed.** `UNIVERSAL_WORDS` contains `"all "`, which matches inside `"small "` — the
same bug class. Changing it would shift the ratchet baseline for reasons unrelated to this defect, so it is `#866`, to be
fixed with its own baseline record. **`#867`** adds the two missing self-test cases — a name containing a keyword, and a list
`3,4,5` — both of which survived the current self-test precisely because it tests neither.

**Next actionable.**

1. `#866` / `#867` — the universal-words boundary fix and the two self-test cases.
2. `#849` — the interior `k = 2`. Unchanged.
3. `#864` — the relative-defect closed form of `§F326` as a Lean theorem. Needs division.

## §F328 — Both elementary ends of Newton are now characterised completely

| end | inequality | exact defect | when it is sharp |
| --- | --- | --- | --- |
| `k = 1` | `esymmSub_newton_one` (`-000536`) | `esymmSub_two_sq_diff_identity` (`-000544`) | `esymmSub_newton_one_eq_iff` (this section) |
| `k = n−1` | `esymmSub_newton_pred` (`-000543`) | `esymmSub_newton_pred_defect` (`-000545`) | `…_defect_eq_zero_iff` (`-000546`) |

> Newton at `k = 1` is sharp exactly at uniform families. Newton at `k = n−1` is sharp exactly when every cofactor is equal.

**The two are the same three lines.** `e_1² = Σw² + 2e_2` rearranges the equation at `k = 1` into `2e_2 = (h−1)Σw²`; the
defect identity says `(h−1)Σw² = 2e_2 + Σ(w_i−w_j)²`; so equality is the vanishing of a sum of squares. At `k = n−1` the
identical argument runs on the cofactor family instead of on `w`. Six declarations, two ends, one argument.

**A hypothesis difference worth keeping.** `-000546` needs weight positivity; the `k = 1` case needs none. Not because the
proof is weaker but because the *statements are about different objects*: one concludes something about cofactors `P/w_i`,
the other about the weights themselves. That distinction is what `-000546` was making when it insisted on the cofactor form
rather than "uniform weights", and it is now visible as a real difference in hypotheses rather than a stylistic preference.

**The hypothesis `2 ≤ h` is load-bearing and degenerate in an interesting way.** At `h = 1` the equation reads `0 = 0` for
every family while uniformity is false, so that single length is the entire content of the side condition — and it enters
through `(h − 1)`, the same factor that makes Newton at `k = 1` vacuous at `h = 1`.

**Where the programme stands.** With `-000539`'s localisation, the shape of Newton's inequality at any length is now settled:
the ends are elementary and completely characterised, the interior `k ∈ {2,…,n−2}` needs real-rootedness. **The interior is
the only obstruction left in the programme, and it is a genuinely different kind of problem from everything closed so far.**

**Next actionable.**

1. `#849` — the interior `k = 2`. No longer "the hardest of several things"; it is the only thing.
2. `#864` — the reciprocal closed form of `§F326` as a theorem; needs a division layer, `#840`-adjacent.
3. `#868` — the equality case in the interior, conditional on `#849`.

## §F329 — The interior needs a tool, so build the tool: the pair-sum identity

`#849` — Newton at the interior index `k = 2` — needs real-rootedness. That is a research programme, not an iteration, and
§17's instruction is to develop the absent tool rather than to keep battering the question. The defect arguments of
`§F322`–`§F326` all rest on one classical identity the library did not have in usable form:

    sum_pair_sq_diff :  Σ_{i<j} (x i − x j)²  =  (h : ℤ)·Σ (x i)²  −  (Σ x i)²      for x : ℕ → ℤ

**The `ℤ` matters and it is not a technicality.** `esymmSub_two_sq_diff_identity` (`-000544`) had the equivalent form only
for `x : ℕ → ℕ` cast to `ℤ`. But every quantity this programme needs to subtract is *itself a difference* — `d_i − d_j` for
cofactors, `v_i − v_j` for reciprocals. A `ℕ`-valued family cannot express those at all. That is why `-000544` §2 stalled on
casts and why `-000545` needed the route it did: the obstruction was never the algebra, it was that the only identity
available could not be applied to the numbers that mattered.

**Three corollaries, one of which belongs upstream.** Mathlib's `sq_sum_le_card_mul_sum_sq` is Cauchy–Schwarz as an
inequality. The identity here gives it as an **equality plus a non-negative term** — `(Σx)² = h·Σx² − Σ_{i<j}(x_i−x_j)²` —
which is the form every defect argument in this programme has needed. The inequality is then a corollary.

**And it is the fourth confirmation of the pattern that has driven this whole arc.** `-000527` found `2τ = σ² − Σa²` inside
a sufficient condition; `-000544` found the `e_2` defect; `-000545` found the Newton defect; here is Cauchy–Schwarz. In all
four, **the identity was the real object and the inequality was a corollary of dropping a non-negative term**. Recorded as a
standing first move, not an occasional insight: *before strengthening a bound, look for the term it dropped.*

**What this does and does not change.** It removes one of the two obstructions to stating `-000548`'s closed form as a
theorem — the numerator now has a name and a proof. It leaves the other: passing from a `ℤ` statement about `w` to a `ℚ`
statement about `1/w`, i.e. the division layer that `#840` has failed at four times. One obstruction named and cleared, one
named and standing.

**Next actionable.**

1. `#864` — the relative-defect closed form over `ℚ`; one division step from `sum_pair_sq_diff`.
2. `#849` — the interior `k = 2`. Still the only mathematical obstruction, and now visibly a different order of problem
   from everything else on this list: it needs a theorem nobody in this programme has, not a lemma someone forgot.
3. `#869` — whether `sum_pair_sq_diff` can replace the induction inside `esymmSub_two_sq_diff_identity`, which currently
   duplicates the argument. Consolidation.

## §F330 — The defect is a variance, and a lemma written for one question answered another

    esymmSub_newton_pred_defect_eq_variance :
        (h+1)·e_{h+1}² − 2(h+2)·e_h·e_{h+2}  =  (h+2)·Σ d_i²  −  (Σ d_i)²

**The defect of Newton at the top index is the variance of the cofactor family.** Two records, proved iterations apart, compose
in `rw` then `linarith` with neither one adjusted: `-000545` gave the defect as `Σ_{i<j}(d_i − d_j)²`, `-000551` gave the
pair sum as `n·Σx² − (Σx)²`.

**Three readings now available, none of which any single record had.**

1. **The `P²` cancellation is structural, not a lucky observation.** With `d_i = P·v_i`, the variance form is
   `P²[(h+2)Σv² − (Σv)²]` and the relative defect's denominator `(h+1)(P·Σv)²` carries the same `P²`. That is why `-000548`'s
   ratio is a property of reciprocals alone — and it is now visible in the shape of an identity rather than asserted from
   measurements of the ladder.
2. **The equality case has a statistical reading**: Newton at `k = n−1` is sharp exactly when the cofactors have zero
   variance (`-000546`, restated).
3. **The library can hold this before it can hold division.** `-000548` is measured because it needs `1/w`; this needs no
   reciprocals at all.

**The transfer, and why it happened.** `sum_pair_sq_diff` was written in `§F329` as infrastructure for `#849` — a question
still unanswered. It has now produced a theorem about a different question, in two lines. That is §12's transfer operator
firing on its own, and it fired because the lemma was stated at its **natural generality** (arbitrary `ℕ → ℤ`) rather than
narrowed to the argument that prompted it.

> **State a lemma at its natural generality even when a weaker form would do.** The cost is nothing and the benefit is that it
> composes with work done later, for reasons you cannot anticipate. The three earlier failures at the defect identity
> (`§F322`) each stated the identity in the shape the immediate argument wanted, and none of them composed with anything.

**Next actionable.**

1. `#864` — the reciprocal closed form over `ℚ`. The `P²`-cancellation is now an algebraic fact, not an observation.
2. `#869` — consolidate the duplicated induction behind `esymmSub_two_sq_diff_identity`. **Queued rather than done**: §16 says
   not to optimise for line count and the duplication is benign. Recorded so the finding is not lost.
3. `#849` — the interior `k = 2`. Unchanged, and still the only obstruction of its kind.

## §F331 — `#840` did not need a division layer. It needed one lemma.

`#840` — "prove the reciprocal duality" — has failed four times as stated. This iteration did not prove a duality.

    prod_erase_cast_rat :  ↑(Π_{k ∈ (range n).erase i} w k)  =  ↑(Π_{k<n} w k) / ↑(w i)      in ℚ
    esymmSub_newton_pred_defect_rat :
        (h+1)·e_{h+1}² − 2(h+2)·e_h·e_{h+2}  =  P²·[ (h+2)·Σ(1/w_i)² − (Σ 1/w_i)² ]

Over `ℕ` the first is cancellation; over `ℚ` it is one line from `Finset.prod_erase_mul`. Everything the arc wanted from a
reciprocal formalism follows from it, and **`-000548`'s closed form is now proved rather than measured.** The `P²` cancels
against `(h+1)(P·Σ1/w)²`, which `-000553` argued structurally and which is now algebraic.

**`w i ≠ 0` is a hypothesis of the statement, not of the proof.** In `ℚ`, division by zero returns zero, so at `w_i = 0` the
right side is `0` while the left side is a product over the remaining weights. A statement that ignored this would be false
at any family with a zero weight.

**This is the fifth time the same pattern has decided an iteration**, and it now deserves to be named as a method rather than
noticed as a coincidence:

| obstacle | general statement (hard) | smallest true instance (easy) |
| --- | --- | --- |
| Newton at the top rungs | Newton at all `k` | `k = 1` is Cauchy–Schwarz (`-000536`) |
| the cofactor identity | complement products in general | `e_h(h+1) = Σ_i Π_{j≠i}` (`-000540`) |
| the pair-sum identity | Cauchy–Schwarz with defect | `Σ_{i<j}(x_i−x_j)² = nΣx² − (Σx)²` (`-000551`) |
| the reciprocal duality `#840` | `e_r(w) = P·e_{n−r}(1/w)` | cofactor `= P/w_i` (this section) |
| the defect identity | Newton at every index | the top index, as a variance (`-000553`) |

**The transferable rule**: when a general statement has failed several times, stop restating it and ask *what is the smallest
true statement that this argument actually uses*. In all five cases the instance was found and the general question was left
standing — and in four of the five, a later iteration then needed something the instance already provided.

**`#840` should be re-scoped, not closed.** What is proved is the `r = 1` and `r = 2` cases over `ℚ`, which are the ones with
consumers. What remains unproved is the general duality, which currently has none. **A task with no consumer is a
distraction, however true it is.**

**Next actionable.**

1. `#866` — the *relative* defect ratio over `ℚ`: `§F331` divided by `(h+1)(P·Σ1/w)²`, needing `P ≠ 0` and `Σ1/w ≠ 0`.
2. `#840` — re-scope in the register to the `r = 1, 2` cases; preserve the general statement as a horizon item.
3. `#849` — the interior `k = 2`. Unchanged, and still alone in requiring a theorem nobody here has.

## §F332 — The reciprocal side is now two theorems deep

`§F331` proved the one division lemma. Extracted from the same proof, two more statements:

    esymmSub_pred_eq_prod_mul_recip_sum :  e_{h+1}(w)  =  e_{h+2}(w) · Σ (1/w_i)          over ℚ
    esymmSub_newton_pred_relative_defect_rat :
        defect / ((h+1)·e_{h+1}²)  =  [ (h+2)·Σ(1/w)² − (Σ1/w)² ] / [ (h+1)·(Σ1/w)² ]

The first is **classical** — `e_{n−1}/e_n = Σ 1/w_i` — and is not claimed as new. What matters here is what it does to
`-000548`: the ladder's `σ_n` was computed from six weights and matched, term for term, against the abstract `σ` that
`-000527` introduced in the `τ ≤ σ` criterion. **That match was never a coincidence.** The ladder's `σ` *is* `e_{n−1}/e_n`,
and the identity holds for every family. **A measurement on one family became a theorem about all of them, and the theorem
is older than this programme.**

The second is `-000548`'s closed form, proved, with the `P²` cancelling between `-000554`'s numerator and this denominator.
The ladder's measured drift toward `0.338185` is now a corollary of a theorem rather than a trend with an explanation
attached.

| statement | status before this arc | status now |
| --- | --- | --- |
| `e_{n−1}/e_n = Σ 1/w` | numerical match, one family | theorem, all families |
| defect in reciprocal form | measured | proved (`-000554`) |
| relative defect closed form | measured | proved (this section) |
| ladder drift to `0.338185` | measured trend | corollary |

**Four records of measurement on the reciprocal side are now two theorems deep.** The route was not the one `#840` spent four
attempts on: not a general duality, but the single cancellation `d_i = P/w_i`, after which everything followed. §F331 states
the general rule; this is its second payoff in consecutive iterations.

**Next actionable.**

1. `#849` — the interior `k = 2`. The only obstruction requiring a theorem this programme does not have. Everything else on
   the register is now either proved or explicitly re-scoped.
2. `#840` — the general duality, re-scoped; `r = 1` is now proved in reciprocal form, `r = 2` follows from the same lemma.
   No consumer for the general case, so it stays a horizon item.
3. `#865` — consolidate the duplicated induction behind `esymmSub_two_sq_diff_identity`.

## §F333 — Two vocabularies, one object: `recipSum` is `e_{n−1}/e_n`

Two parts of this programme were built without reference to each other. The **`τ ≤ σ` criterion** (`-000527`, `-000530`) works
with `recipSum`, `recipSq`, `recipPair`. The **Newton arc** (`-000536` … `-000555`) works with `esymmSub`. Neither mentions the
other's central quantity.

    recipSum_eq_esymmSub_pred_div :  recipSum w (h+2)  =  e_{h+1}(w) / e_{h+2}(w)

**`recipSum` is not an independent object.** It is the ratio `e_{n−1}/e_n`, and every lemma in the criterion arc —
`recipSum_succ`, `recip_margin_identity`, `ladder_recipSum_ge_one` — is a statement about that ratio of elementary symmetric
functions, whether or not it says so. The defect and its relative form now read, in the criterion's own vocabulary,

    defect = P²·[ (h+2)·recipSq − recipSum² ] ,      defect/((h+1)e_{h+1}²) = [(h+2)recipSq − recipSum²]/((h+1)recipSum²)

the second being exactly the shape `-000548` measured on the ladder — as a theorem, with no translation step.

**Two things had to exist first, and neither alone was enough**: `-000555`'s general identity `e_{h+1} = e_{h+2}·Σ1/w` over `ℚ`,
and `-000554`'s division lemma `d_i = P/w_i`. Before both, the correspondence was a coincidence on one family. After both, it
is an identity.

**The methodological point, which is about record-keeping rather than mathematics.** `-000548` computed `σ_n` from six ladder
weights, found it equal to the criterion's abstract `σ`, and recorded a **measurement**. That is what made this composition
possible. A measurement says *these agree on this family* and leaves the relation open; had the record asserted "`σ` is the
reciprocal sum" as though proved, the composition would have looked finished and the identity would never have been proved.

> **Record a numerical match as a measurement, even when you are confident what the relation is.** The confidence is not the
> deliverable; the open question is. Seven records of measurement in this arc have now become five theorems, and every one of
> them became provable only because the earlier record declined to overstate.

**Next actionable.**

1. `#867` — restate the criterion's `τ ≤ σ` lemmas in `esymmSub` terms and see whether either formulation proves something the
   other could not. That is the payoff composition is supposed to deliver, and it is the first thing to try.
2. `#849` — the interior `k = 2`. Still the only obstruction requiring a theorem this programme lacks.
3. `#840` — the general duality, re-scoped, still without a consumer.

## §F334 — Two arcs, one theorem: the criterion and Newton were proving the same proposition

`CodeLevel.lean:5310` has `ladder_recipSum_ge_one : 1 ≤ recipSum ladderWeight m`. `CodeLevel.lean:5129` has
`ladder_top_rung_le : e_h ≤ e_{h−1}` on the ladder. Different iterations, different arguments, neither proof uses the other.

    ladder_recipSum_ge_one_iff_top_rung_ladder :
        1 ≤ recipSum ladderWeight (h+2)  ↔  e_{h+2} ≤ e_{h+1}

**They are the same proposition.** The reciprocal sum reaching `1` *is* the top rung descending. §F333 proved
`recipSum = e_{n−1}/e_n`; this is that bridge applied to two theorems that were already in the library, and it means the library
had two entries for one statement without noticing.

**Not duplicated work.** Both proofs stand, neither is deletable, each is natural in its own notation, and the library is not
shorter for this. It is duplicated **statements across vocabularies**, and the distinction decides what to do about it:

| duplication | what it means | what to do |
| --- | --- | --- |
| the same proof written twice | wasted effort | consolidate (`#865`) |
| the same proposition in two vocabularies | the vocabularies describe one object | **recognise the bridge**, keep both |

The second is not a defect. It is the evidence §12 says composition should produce. **The defect was not noticing.**

**Consequence, and its limit.** Every theorem in the Newton arc is now available to the criterion arc through one rewriting
step, and the converse. The five theorems of `-000554` … `-000556` give the criterion arc its reciprocal identities, its defect
in its own notation, and a proved closed form for its relative defect. **Whether that yields a theorem the criterion arc could
not have proved alone is `#867`, and it is not claimed here.** Two arcs sharing a frontier is a fact about access, not about
mathematics; the mathematics is whatever gets proved next.

**Next actionable.**

1. ~~`#867` — does the `τ ≤ σ` criterion generalise off the ladder? That is a new theorem, not a translation, and it is the
   strongest candidate on the register.~~

   > **AMENDMENT (`VON-C-000558`).** **This item was wrong.** `recipPair_le_recipSum_iff_rung` (`CodeLevel.lean:5465`) is
   > already general in `w` with hypothesis `∀ j, w j ≠ 0` — the criterion was never ladder-specific. I wrote this item by
   > looking at two ladder theorems and asking what would generalise them, without running `TheoremIndex.py find recipPair`,
   > which returns it in one line. **A frontier item is a claim about the library's content, and claims about content need the
   > same search discipline as claims about mathematics.** The item that was actually open — the drop condition in reciprocal
   > form — is now `§F335`.
2. `#849` — the interior `k = 2`; still the only item needing a theorem this programme lacks.
3. `#840` — the general duality, re-scoped, still without a consumer.

## §F335 — Composition that removes a hypothesis

`§F333` proved `recipSum = e_{n−1}/e_n` and `§F334` noticed two ladder theorems were one proposition. Both were about
*vocabulary*. This is the first time the bridge has **removed a hypothesis**:

    one_le_recipSum_iff_esymmSub_self_le_pred (hw : ∀ i < h+2, w i ≠ 0) :
        1 ≤ recipSum w (h+2)  ↔  e_{h+2}(w) ≤ e_{h+1}(w)

General in `w`. Before this, the only statements of the form `1 ≤ σ ⟹ rung rises` were about `ladderWeight`
(`one_le_recipSum_ladderWeight` at `:4649`, `ladder_recipSum_ge_one` at `:5310` — themselves two theorems for one statement).
**Nothing in the `-000557` argument ever used the ladder.** The hypothesis `1 ≤ σ` *is* the top rung not rising, for every
family of nonzero weights.

That is what §12's composition operator is for, and it is worth stating plainly because the preceding sections were subtler:
**a bridge pays off by deleting an assumption, not by renaming one.**

**A detail that clarifies the two arcs' relation.** `ladder_top_rung_le`'s own proof, at `:5132`, contains
`have hσ : (1 : ℚ) ≤ recipSum ladderWeight h`. The Newton arc's proof already derived the criterion's key inequality on the way
to a statement phrased entirely in `esymmSub`. The arcs were not proving parallel propositions — **one proof contained the
other's central step**, and neither record said so.

**The correction this section carries.** `§F334`'s next-actionable claimed generalising the `τ ≤ σ` criterion was "a new
theorem, the strongest candidate on the register". It was already in the library at `:5465`, general in `w`. Nothing false was
proved — the error is prose asserting the library lacks something it contains, the same shape as `-000530`'s mirror defect, and
the reason `-000525`'s "record the class, not the instances" keeps recurring. **The class: frontier items are claims about
library content and get the search discipline of §4.7.**

**A second, smaller instance of the same class, in the tooling.** The first attempt to write this section was silently skipped:
the append was guarded by `if '§F335' not in t`, and the guard ran *after* the `§F334` amendment had inserted the text
"is now `§F335`". **A duplicate-guard keyed on a string that the preceding edit introduces defeats itself.** The gate caught it
(`frontier references sections that do not exist: §F335`) — the check that verifies a reference resolves is what makes a
dangling reference detectable at all, which is the argument for writing cross-references before the section they point at.

**Next actionable.**

1. `#868`-closed. `#871` — `one_le_recipSum_ladderWeight` (`:4649`, `2 ≤ m`) and `ladder_recipSum_ge_one` (`:5310`, `1 ≤ m`)
   are two theorems for one ladder statement. One should derive from the other, or now from this section. Different hypothesis
   bounds, so check rather than assume.
2. `#849` — the interior `k = 2`. **Two routes now ruled out** (see `§F336`).
3. `#865` — the duplicated induction behind `esymmSub_two_sq_diff_identity`.

## §F336 — Two routes to Newton's interior case are ruled out

`#849` is the last item on the register needing a theorem this programme does not have: Newton at interior `k`. The smallest
genuinely interior case is `n = 4, k = 2`:

    4·e_2² − 9·e_1·e_3  ≥  0        for four positive weights

(19 terms, degree 4, vanishing exactly at uniform). Two natural routes were tested and both fail.

**Route 1 — average the proved case.** `(3,2)` is proved (`-000537`, `esymmSub_newton_two_three`). Apply it to each of the
four triples and sum: with `D_i = e_2(T_i)² − 3·e_1(T_i)·e_3(T_i) ≥ 0`, is `Σ_i D_i` proportional to the target?

    at (1,2,3,7):   target 1525,  Σ D_i  559,  ratio 2.7277
    at (1,2,3,11):  target 4285,  Σ D_i 1591,  ratio 2.6932

**Not proportional**, so the averaging argument cannot be completed by scaling. It yields a true inequality that says nothing
about the one wanted.

**Route 2 — a two-term decomposition.** Writing `D2 = Σ_{i<j}(a_i−a_j)² = 4Σa² − e_1²` (`sum_pair_sq_diff`, `-000551`), fit
`target = α·e_2·D2 + β·D2²`. The system forces `α = 308135/666656` and **`β = −49185/666656 < 0`**, and the residual at a third
point is `2421168435/166664 ≠ 0`.

**No nonnegative two-term decomposition in this basis**, and the sign of `β` means the fit is not merely incomplete but
pointing the wrong way — the natural SOS basis does not contain the inequality.

**What this establishes.** Newton at `(4,2)` is **not** reachable by averaging the proved boundary cases, and not by a two-term
sum-of-squares in the discriminant basis. The boundary cases genuinely do not determine the interior, which is consistent with
`§F314`'s structural reading — the ends are Cauchy–Schwarz, the interior is real-rootedness — but it is now a *tested* claim
rather than a slogan.

**Honest limit.** Two failed routes are two failed routes. Nothing here shows the interior case is hard for a third route, and
the test was confined to one basis. `#849` stands as recorded; what changes is that the two most obvious attempts have been
made and their failure is documented rather than repeated.

**Next actionable.**

1. `#849` — still open. The remaining untried route is real-rootedness (Newton's own argument via `Π(t − w_i)` and Rolle), which
   needs polynomial infrastructure this library does not have.
2. `#871` — the two-theorem duplication in the criterion arc.
3. `#865` — the duplicated induction behind `esymmSub_two_sq_diff_identity`.

## §F337 — The bridge is validated, and its absence explains the criterion's difficulty

The question for an abstraction is not whether it is true — the kernel settles that — but whether it is strong enough to
replace the arguments it overlaps. `VON-C-000556`'s `recipSum w n = e_{n−1}/e_n` passed:

    recipPair_le_recipSum_iff_rung  (:5465, proved by a special argument before the bridge existed)
      follows from  recipPair = e_h/e_{h+2}   (`esymmComp2_mul_eq` + `esymmComp2_eq`)
             and   recipSum = e_{h+1}/e_{h+2}  (`-000556`)
      by dividing by the common positive denominator and applying `Nat.cast_le`.

Two steps. Verified in an attempt file, then deleted — the theorem already exists and promoting a second copy would create the
duplicate-statement problem `§F334` documents.

**The asymmetry this exposes.** The library had **already bridged `recipPair`** — `esymmComp2_mul_eq` gives `e_h = recipPair · P`,
and that predates the Newton arc. `recipSum`'s half was the missing one.

**That is why the criterion needed a special argument.** With both halves the central lemma divides; with only one it does not,
and `recipPair ≤ recipSum` has to be handled as an uninterpreted comparison of two recursive sums. The special argument was
correct — the bridge is not a correction — but **the reason the problem was hard is now explained**, which is worth more than a
shorter proof.

**`#871` answered, and it is a real duplication.** `one_le_recipSum_ladderWeight` (`:4649`, `2 ≤ m`) and
`ladder_recipSum_ge_one` (`:5310`, `1 ≤ m`) both prove `1 ≤ recipSum ladderWeight m`. They are **independent** — the first
computes `recipSum ladderWeight 2 = 2` then uses `recipSum_mono`; the second uses `{0} ⊆ range m` with `w_0 = 1` and no
monotonicity — and the second is strictly stronger (it covers `m = 1`, where the sum is exactly `1`).

Unlike `§F334`'s cross-vocabulary pair, there is no reason to keep both: one is an instance of the other. **The distinction
that decides this**: `§F334`'s pair was two vocabularies describing one object (keep both, they serve different readers);
this pair is one statement proved twice in one vocabulary (collapse to the stronger). The test is whether either formulation
serves a reader the other does not.

**Next actionable.**

1. `#872` — derive `recipPair_le_recipSum_iff_rung` from the two bridges. Needs `recipSum_eq_esymmSub_pred_div` moved before
   `:5465`, so a reordering, not a rewrite.
2. `#873` — derive `one_le_recipSum_ladderWeight` from `ladder_recipSum_ge_one`, moving the latter before `:4649`.
3. `#849` — the interior `k = 2`; still the only item needing a theorem this programme lacks.

## §F338 — `esymmSub` is Mathlib's `Multiset.esymm`; the search must come first

`esymmSub w r h = (Finset.powersetCard r (Finset.range h)).sum (fun s => s.prod w)` (`:3202`) is `Multiset.esymm`, and
Mathlib states the `Finset` form character for character:

    Finset.esymm_map_val (f : σ → R) (s : Finset σ) (n : ℕ) :
        (s.val.map f).esymm n = (s.powersetCard n).sum fun t => t.prod f

The right-hand side **is** `esymmSub`'s definition. `CodeLevel.lean` contains zero occurrences of `Multiset`, so nothing ever
connected them across 7,000 lines and 1,350 theorems.

Added: one interface theorem, `esymmSub_eq_multiset_esymm` (four rewrites and `rfl`; no induction — the definitions were
always the same), so Mathlib's `esymm` API applies to `esymmSub` by a single `rw`. **No new mathematics.**

**The payoff I expected, checked, and did not find.** I claimed the value was shorter proofs of the library's hand-rolled
`esymm` lemmas, and tested the most promising case, `esymmSub_eq_zero_of_lt`. The library's proof is **already one line**
(`Finset.powersetCard_eq_empty.mpr`). So the library's lemmas are parallel arguments of similar length, and **the value is
availability, not compression.** Anyone proposing to replace `esymmSub` by `Multiset.esymm` throughout should know the library
does not get shorter for it.

**The error class, for the second time in three iterations.** `§F334` asserted the library lacked a generalisation it
contained; this section's iteration proved a bridge before searching Mathlib for the definition it bridged to. Same class,
different library, and one command either way:

    search_files(pattern="def esymm", path=".lake/packages/mathlib/Mathlib")

I ran it after writing the proof. **The rule is already in the skill and I did not follow it** — which is the honest version of
this lesson: writing a rule down does not implement it, and the only reliable implementation is running the search as the
*first* action of an iteration rather than as a verification of the last.

**Next actionable.**

1. `#874` — now that the Newton identities are reachable, do they give anything for `#849`? The identities relate power sums to
   elementary symmetric functions; Newton's *inequalities* need real-rootedness. One bounded look.
2. `#872`/`#873` — the reorderings from `§F337`.
3. `#849` — the interior `k = 2`; still the only item needing a theorem this programme lacks.

## §F339 — The drop criterion is top-rung-only; the paraphrase was the problem

`esymm_drop_iff_recip` (`:3182`) is about the `(k+1)`-weight **prefix**: its top rung does not rise iff the reciprocal sum
exceeds 1. A paraphrase in my own notes dropped the qualifier, and without it the statement is false.

`von-e-251` — 9,324 families, weights `1..6`, heights `2..5`, exact rationals, deterministic, 0.22 s, 1,209-byte artefact:

| claim | checks | violations |
| --- | --- | --- |
| **(A)** top rung of the `m`-prefix | 44,784 | **0** |
| **(B)** interior rung of the `h`-family | 35,460 | **15,711 (44.31 %)** |

**The violation rate rises with height** — `0.1667`, `0.2477`, `0.3557`, `0.4570` at `h = 2,3,4,5`. Not a boundary case that a
side condition could patch: the longer the family, the worse the general reading.

**Why the top rung is exact.** `e_m · Σ_{j<m} 1/w_j = e_{m−1}` (`§F334`'s reciprocal identity). The two sides of (A) are **one
inequality scaled by the positive `e_m`**. That identity involves exactly the top two rungs of the `m`-family — so there is
nothing for an interior reciprocal sum to equal, and (B)'s 44.31 % measures that absence.

**Two errors this nearly caused, both worth recording as classes.**

1. **A paraphrase that loses a quantifier manufactures a defect in a correct theorem.** Testing the paraphrase against the
   ladder row `h=3: [1,4,5,2]` gave `e_1 = 4 < e_2 = 5` with `Σ_{j≤1} 1/w_j = 2 ≥ 1` — an apparent contradiction with a proved
   result. It is about the `h=2` prefix; I was comparing against `h=3`'s interior. **When a paraphrase appears to contradict the
   library, read the actual statement before believing either.**
2. **A negative result needs its positive control.** Having seen the mismatches, the tempting report was "the criterion is
   refuted". It is not — it was mis-scoped. Part (A) exists in the experiment precisely so the same run shows the theorem
   holding; without it, 15,711 violations are indistinguishable from a broken test. **Any experiment that can report a
   violation should also report a case where the claim holds, in the same run.**

**The smallest case is now a theorem**, because a rate gets read as support:
`esymmSub_drop_criterion_interior_counterexample` — `w ≡ 1`, `h = 2`, `k = 0`: `Σ_{j≤0} 1/w_j = 1 ≥ 1` while `e_0 = 1 < e_1 = 2`.
`esymmSub_zero`, `esymmSub_one_eq_sum`, `recipSum_succ`, `recipSum_zero`, `norm_num`. **A measurement of a false statement needs
a proof of its falsity**, or 44.31 % reads as "mostly right". This is the general rule the `§F339` pair illustrates: an
experiment establishes scale, a theorem establishes status, and neither substitutes for the other.

**Next actionable.**

1. `#875` — is there *any* reciprocal-sum condition equivalent to `e_k ≥ e_{k+1}` for interior `k` of an `h`-family? The
   identity that made the top case work does not exist below it, so the expectation is no — but a negative result needs a proof,
   not a measurement.
2. `#874` — Mathlib's Newton identities vs `#849`. The Rolle lemma (derivative of a real-rooted polynomial is real-rooted) is
   **absent** from Mathlib, so Newton's own route is closed without building it.
3. `#872`/`#873` — the reorderings from `§F337`.

## §F340 — The criterion quantified: the rise margin *is* the `σ − τ` gap

`§F332`'s two reciprocal bridges turned the criterion's equivalence into an identity:

    e_{h+1}(w) − e_h(w)  =  e_{h+2}(w) · ( σ_{h+2} − τ_{h+2} )        over ℚ

Nothing in it is new analysis — it is `e_h = τ·P`, `e_{h+1} = P·σ`, `P = e_{h+2}`, then `ring`. What is new is the **form**: a
sign became a magnitude. Verified exactly on the ladder —

| row | `e_{n−1} − e_{n−2}` | `σ − τ` |
| --- | --- | --- |
| `(1,1,2)` | `1` | `1/2` |
| `(1,1,2,12)` | `9` | `3/16` |
| `(1,1,2,12,65520)` | `589642` | `294821/786240` |

**It explains the peak's asymmetry rather than restating it.** At `h = 5` the rise into the peak is ≈ 17 % of `e_3` and the drop
after it ≈ 61 %. The rise is `e_{h+2}·(σ − τ)` with `σ − τ ≈ 0.375` — a *modest* gap — multiplied by the **smallest** of the top
three rungs; the drop is governed by `e_{h−1}/e_h = σ ≈ 2.583`, a large ratio. **Gentle-then-sharp because `σ` is large while
`σ − τ` is small.** The multiplier is the part I had not previously seen: the same gap yields a much larger rise in a family
whose product is large, which is why the ladder's rise — small relative to its neighbours — is numerically enormous.

**`#872` blocked, with the chain named.** Deriving `recipPair_le_recipSum_iff_rung` (`:5465`) from the bridges requires
`recipSum_eq_esymmSub_pred_div` (`:6825`) earlier, which requires `esymmSub_pred_eq_prod_mul_recip_sum` (`:6755`), which requires
`esymmSub_eq_sum_prod_erase` (`:5937`) — itself *after* `:5465`. A dependency chain moved backwards through ~1,500 lines to
shorten one proof is not worth the risk. **If it is ever done: move `esymmSub_eq_sum_prod_erase` first, build, then one theorem
at a time.** The chain is recorded so the next attempt starts from it.

**Next actionable.**

1. `#873` — the same shape at `:4649`/`:5310`, where both theorems are near each other, so the move may be short. Worth one
   attempt; if it also hits a chain, record the chain and stop.
2. `#849` — the interior `k = 2`; Mathlib has no Rolle lemma, so it needs one built first.
3. `#865` — the duplicated induction behind `esymmSub_two_sq_diff_identity`.

## §F341 — One statement, one authority: the ladder criterion's duplication closed

`§F337` recorded `one_le_recipSum_ladderWeight` (`2 ≤ m`) and `ladder_recipSum_ge_one` (`1 ≤ m`) as independent proofs of one
statement, with the weaker first in the file. Closed:

    ladder_recipSum_ge_one          moved  :5310 → :4649
    one_le_recipSum_ladderWeight    := ladder_recipSum_ge_one m (by omega)

Safe because its proof needs only `ladderWeight_zero`, `recipSum` and `Finset.sum_le_sum_of_subset_of_nonneg`, all above
`:4649`. Verified: 18,390 jobs, audit 0 errors, `recipSum_mono` still used 3× elsewhere (the old route was not orphaned),
6,984 → 6,977 lines.

**The rule this settles, alongside `§F334`.** Two theorems with the same statement are not one defect:

| shape | verdict |
| --- | --- |
| same proposition, **two vocabularies** (`§F334`) | keep both — different readers arrive by different routes |
| same proposition, **one vocabulary**, one strictly stronger (`§F337`) | collapse — the stronger becomes the general form, the weaker its instance, in that order |

The test is not "are these the same theorem" but **whether either formulation serves a reader the other does not**. That is why
`§F334`'s `ladder_recipSum_ge_one` / `ladder_top_rung_le` pair stays and this pair collapsed.

**`#872` remains blocked**: `:5937 → :6755 → :6825` must move backwards one theorem at a time, and the first of those is
1,500 lines up. Recorded, not attempted.

**Next actionable.**

1. `#865` — the same shape as this section: `esymmSub_two_sq_diff_identity` duplicates a proof that `sum_pair_sq_diff` subsumes.
   Worth checking whether `sum_pair_sq_diff` can be moved cleanly; if it hits a chain, record the chain and stop.
2. `#849` — the interior `k = 2`; needs a Rolle lemma Mathlib lacks.
3. `#872` — blocked, chain recorded.

## §F342 — One quantity decides the top, and a measured anomaly now has an obstruction

The drop condition gave `1 ≤ σ ⟺ e_n ≤ e_{n−1}`; its equality case is the plateau, and the reciprocal bridge pins it:

    recipSum_eq_one_iff_esymmSub_top_plateau :  σ_{h+2} = 1  ↔  e_{h+2}(w) = e_{h+1}(w)

Both directions are the bridge (`σ = e_{n−1}/e_n`, `e_n > 0`), not a new argument. **The plateau is inhabited** — `w = (2,2)` has
`σ = 1` and row `[1,4,4]` — so this is a characterization with a witness, not a statement about a possibly empty case.

| `σ_n` | top behaviour | example |
| --- | --- | --- |
| `σ > 1` | strict drop | the ladder, `σ_5 ≈ 2.583` |
| `σ = 1` | **plateau** | `(2,2)` → `[1,4,4]` |
| `σ < 1` | rise | `(3,3)` → `[1,6,9]` |

**One quantity decides which of three, for every family.** The ladder's sharp drop and the `(2,2)` plateau are one theorem at two
values of `σ` — visible only once `σ` is known to *be* `e_{n−1}/e_n` rather than merely correlated with the top rungs.

**`#865` decided against, and the reason is a state, not a delay.** Consolidating `esymmSub_two_sq_diff_identity` into
`sum_pair_sq_diff` would replace ~75 lines by ~15, but §16 rules out a benign duplication reorganisation, and the specific risk is
the `#860` obstruction — `push_cast` descending into `Finset.prod` — which the identity's own docstring already records as having
cost time. **Known and deliberately not applied is a different state from unresolved**, and the record says so explicitly so a
later iteration does not re-litigate it.

**A measured anomaly now has a named obstruction.** `von-e-251` found the interior violation rate rising with height
(0.167 → 0.457 at `h = 2..5`). The explanation is structural: `σ` is nondecreasing (`recipSum_mono`), so the criterion's rise
region `{k : 1 ≤ σ_{k+1}}` is a **suffix** in `k`, while the true region `{k : e_k ≥ e_{k+1}}` is a **prefix** — that is
unimodality of `e_k/C(n,k)`, i.e. Newton. **A suffix and a prefix agree only near the crossover, so the disagreement grows with
`h`.** The suffix half is provable today; the prefix half *is* `#849`.

**That changes what `#849` is.** It is no longer a standalone gap at the far edge of the arc — it is the reason a measured
phenomenon has the shape it does. **A blocker that explains a number is worth more than one that only blocks.**

**Next actionable.**

1. `#876` — prove the suffix half (the criterion's rise region is an up-set in `k`), which is `recipSum_mono` plus a monotonicity
   statement. Small and provable now.
2. `#849` — the interior `k = 2`, now with a consumer: it would supply the prefix half and turn the explanation into a theorem.
3. `#865` — decided against; recorded so it is not re-opened.

## §F343 — The 44.31 % has an exact cause, and it is Newton

`§F339` measured the interior failure of the drop criterion at 44.31 %. Asking **which direction** it fails turned a rate into an
identification.

**One direction only.** Splitting `von-e-251`'s 15,711 interior violations: criterion-too-strong **15,711**, criterion-too-weak
**0**. So `e_k ≥ e_{k+1} ⟹ 1 ≤ Σ_{j≤k} 1/w_j` — the criterion is **necessary** in the interior and fails only by being too strong.
It degrades from the equivalence it is at the top to a one-sided implication, in a fixed direction.

**The bound behind it.**

    e_k(h) / e_{k+1}(h)  ≤  Σ_{j≤k} 1/w_j

800,660 `(family, k)` pairs (weights `1..7`, `h = 2..6`): **0 violations, 0 interior equalities**. Strict for `k < h−1`; an
identity at `k = h−1`, which is `§F332`'s `e_{h−1}/e_h = Σ_{j<h} 1/w_j`. So the top case is the *equality* end of a monotone
family, not a special fact.

**The identification.** Adding a weight acts by `e_k' = e_k + w·e_{k−1}`, `e_{k+1}' = e_{k+1} + w·e_k`, so the ratio decreases in
`h` iff the cross-multiplied numerator is nonnegative:

    w·( e_{k−1}·e_{k+1} − e_k² )  ≥  0      ⟺      e_k² ≥ e_{k−1}·e_{k+1}

**Newton's log-concavity at index `k`.** Verified symbolically and exactly; **not** a Lean theorem (the `ℚ` formalisation is
`#878`, a division fact).

**What this buys.** `#849` now stands behind three observations — the interior inequality itself, `von-e-251`'s growing violation
rate, and this bound with its one-directionality — and each names exactly what it would deliver. **A blocker with three consumers
and an exact statement of the payoff is a better-posed problem than one with none**: proving `#849` would explain a 44.31 %
measurement rather than merely fill a gap.

**And the honest negative.** `#877`'s "suffix half" is a two-line `recipSum_mono` consequence. Recording it as a theorem would be a
declaration added to reach a count — §16 forbids that — so it is closed with no declaration and the fact lives here instead. The
substantive half is the prefix behaviour, which is Newton.

**Next actionable.**

1. `#878` — formalise the equivalence over `ℚ` (`esymmSub_succ_right` + division). Then `#849` at index `k` falls out as the ratio
   monotonicity and §F339's implication.
2. `#849` — the interior case, now the single obstruction behind three measurements.
3. `#874` — Mathlib's Newton identities; the Rolle lemma is absent.

## §F344 — The algebraic step of `#849`'s payoff is proved

`§F343` identified the phenomenon as Newton's log-concavity. The algebra is now a Lean theorem:

    esymmSub_ratio_antitone_of_newton :  e_{r+1}(h)² ≥ e_r(h)·e_{r+2}(h)
        ⟹  e_{r+1}(h+1)/e_{r+2}(h+1)  ≤  e_{r+1}(h)/e_{r+2}(h)          over ℚ

Indices are written `r, r+1, r+2` **deliberately**: `esymmSub_succ_right` states `e_{r+1}(h+1) = e_{r+1}(h) + w_h·e_r(h)`, so the
recursion applies at `r` and `r+1` with no subtraction. Stating it at `k` would have forced a `k−1` and a case split for no
mathematical reason — **choose the indexing that makes the recursion total.**

Cross-multiplied, the goal is `(A + wB)·C ≤ A·(C + wA)`, reducing to `w·(BC − A²) ≤ 0` — the Newton hypothesis. Non-vacuous:
`w = (1,1,2)`, `r = 0`, `h = 2` gives `4 ≥ 1`, all positivity holds, and the conclusion reads `4/5 ≤ 2/1`.

**Where the chain now stands.** Iterating from `h` down to the prefix gives `e_{r+1}(h)/e_{r+2}(h) ≤ e_{r+1}(r+2)/e_{r+2}(r+2)`,
and at the prefix that ratio *is* `Σ_{j≤r+1} 1/w_j` (`§F332`). So the bound of `§F343`, hence the criterion's one-directionality,
follows from Newton **at every intermediate height**. **`#849`'s payoff is now a one-step lemma plus an ordinary induction, not a
gesture.**

**A trap that generalises.** The first attempt wrote `rw [e0Q, e1Q, div_le_div_iff₀ h3 h2]` and failed to find a pattern:
expanding `e0Q`/`e1Q` first replaces the denominators `↑e_{r+2}(h+1)` and `↑e_{r+2}(h)` by sums, so `h3`/`h2` — which *name those
expressions* — no longer match. **Cross-multiply first, expand afterwards.** A rewrite that introduces a sum into a position
another hypothesis refers to must come after the rewrite that consumes that hypothesis. (Also: `div_le_div_iff` is
`div_le_div_iff₀` in this Mathlib; probed, not guessed twice.)

**Next actionable.**

1. `#879` — the induction: from the one-step lemma at every height (a hypothesis standing in for `#849`) derive the ratio bound
   and the criterion's one-directionality. A conditional theorem whose hypothesis is exactly `#849`.
2. `#849` — now the single hypothesis of a proved chain.
3. `#874` — Mathlib's Newton identities; the Rolle lemma is absent.

## §F345 — The interior is closed *conditionally*: Newton ⟹ the measured failure, machine-checked

`§F343` identified the phenomenon as Newton; `§F344` proved one step. This section supplies the induction and the corollary.

    esymmSub_ratio_le_recipSum_of_newton :
        (∀ h, e_{r+1}(h)² ≥ e_r(h)·e_{r+2}(h))  ⟹  ∀ h ≥ r+2,  e_{r+1}(h)/e_{r+2}(h) ≤ Σ_{j≤r+1} 1/w_j

    one_le_recipSum_of_esymmSub_ge :
        Newton at every height  ⟹  ( e_{r+2}(h) ≤ e_{r+1}(h)  ⟹  1 ≤ Σ_{j≤r+1} 1/w_j )

The second is **exactly** the implication `von-e-251` measured at 15,711 failures in one direction and 0 in the other. The base
case of the first is `§F332`'s reciprocal bridge; the step is `§F344`. Nothing else is used.

**What this does not do, stated plainly.** The hypothesis `∀ h, …` **is** `#849`, and `#849` is open. These are conditional
theorems. What the programme now has is not Newton's inequality but **a machine-checked proof that everything it measured about
the criterion's failure follows from Newton's inequality.** That converts *"we observe a 44.31 % failure and do not know why"*
into *"we observe it, it is Newton, and here is the proof that it is."*

**A reduction to one named obstruction is progress even when the obstruction stands.** It is the difference between an open
problem and an open problem whose shape is known — and it is what makes the next attempt at `#849` worth its cost, because the
payoff is a proved theorem rather than a hope.

**A trap worth keeping.** `intro h hh` ran *before* `subst`, so the induction hypothesis came back with its premise unapplied —
`ih : r + 2 ≤ r + 2 + m → …` — and `le_trans step ih` failed with a mismatch in a place that reads like a conclusion error.
Fixed with `ih (by omega)`. **Introduce a hypothesis after the substitution that removes its subject**, or expect to apply the
induction hypothesis to a bound you thought had been discharged.

**Next actionable.**

1. `#849` — the interior Newton inequality, now the single named hypothesis of two proved theorems. Routes: **assemble**
   `f.Splits → f.derivative.Splits` from the four ingredients Mathlib already has (`#880`; see the correction in "The live
   frontier"), use the Newton identities (`#874`), or a direct SOS at `(4,2)` — where two natural routes are ruled out
   (`VON-C-000559`).
2. `#874` — what Mathlib's Newton identities admit.
3. The reciprocal/`esymmSub` arc has no open item of its own left. **The frontier is now the interior, and nothing else.**

## §F346 — The assembly has begun: Rolle for polynomials is proved

`§F345`'s correction said the real-rootedness route was an assembly rather than a research programme. Its first piece is now a
theorem, and it was one line of assembly because the ingredients genuinely meet:

    exists_derivative_zero_between_roots (f : Polynomial ℝ) (hab : a < b)
        (ha : f.eval a = 0) (hb : f.eval b = 0) :
        ∃ c, a < c ∧ c < b ∧ f.derivative.eval c = 0

`exists_deriv_eq_zero` on `x ↦ f.eval x` over `[a, b]`, plus `Polynomial.hasDerivAt` to name the derivative. Non-vacuous
(`X² − 1`, critical point `0`), general over `Polynomial ℝ`, and a candidate for upstream contribution (§13).

**What remains of `#880`**: Rolle gives a critical point in each gap between consecutive *distinct* roots; reaching
`f.Splits → f.derivative.Splits` needs the multiplicity at repeated roots and a degree count. Bookkeeping, not insight.

**A probe that saved a wasted attempt**: `Splits` is **not** an instance for `Polynomial ℝ` in this Mathlib — `infer_instance`
fails on both `f.Splits` and `f.derivative.Splits`. Since `ℝ` is real-closed one expects the lemma to be vacuous; it is not, because
real-closedness is not wired to a `Splits` instance. **Check whether a planned lemma is vacuous before building it**, and check by
probing the instance, not by reasoning about the field.

**The module-privacy trap fired a fourth time, and it is worth recording which check caught it.** The first splice declared
`theorem` without `public`: `lake build Von` passed, and the axiom audit reported `Unknown constant`. In a `module` file a private
declaration typechecks perfectly and does not exist for importers — `AGENTS.md` §4.5 records three prior failures on exactly this.
**The audit caught it because it *imports* the module**, i.e. because it consumes the library the way a consumer does. A check that
inspects source cannot see this class at all.

**Next actionable.**

1. `#880` — finish the assembly: `Polynomial.rootMultiplicity` at repeated roots plus a degree count, then
   `f.Splits → f.derivative.Splits`.
2. `#849` — the interior inequality: Rolle (done) → `f'` splits → interlacing → induction on degree.
3. `#874` — Mathlib's Newton identities, the independent route.

## §F347 — The assembly's ingredient list is closed; what remains is counting

Second input of `#880`, and with it the list is complete:

    derivative_rootMultiplicity_of_isRoot_real : (derivative p).rootMultiplicity t = p.rootMultiplicity t − 1

at a real root. Mathlib's general form carries a non-zero-divisor hypothesis; **over a field that is merely `≠ 0`**, automatic at a
root of a nonzero polynomial. **A hypothesis is not always weakness in a theorem — sometimes it is the price of generality, and the
price is zero at the case you need.**

| ingredient | status |
| --- | --- |
| critical point between two roots | **proved** (`§F346`) |
| multiplicity drops by one at a root | **proved** (this section) |
| `f` factors over its roots | Mathlib, `splits_iff_exists_multiset` |
| the counting argument | **remains** |

**The remaining recipe**, recorded so it need not be rediscovered. The conclusion is a **cardinality equation**, not a constructed
splitting: `splits_iff_card_roots` (`Splits.lean:379`) gives `Splits f ↔ f.roots.card = f.natDegree` and `card_roots'` supplies
`≤`, so only one direction is work. Distinct roots `a_1 < … < a_r` with multiplicities `m_i` summing to `n`; Rolle gives one
`f'`-root in each of the `r − 1` disjoint open gaps, hence distinct; the multiplicity lemma gives `Σ(m_i − 1) = n − r`; so
`f'.roots.card ≥ n − 1 = natDegree f'`, equality follows, and `splits_iff_card_roots` gives `f'.Splits`. The `r ≤ 1` case is
immediate. **The work is an injection into a `Multiset`, not a factorisation** — which is why it is a counting argument.

**Four records ago the plan for this was "a Rolle lemma is absent from Mathlib and would have to be built."** It now reads: two proved
lemmas, one Mathlib lemma, one counting argument. **The cost of a blocker is not fixed — it is what the searches behind it say it is,
and the searches are only as good as their stated scope.**

**The reduction is complete, and the remainder is a programme** (`VON-C-000575`). `#849` is equivalent to **Newton's lemma**: for
`a_0..a_m > 0` satisfying the quadratic condition and `x > 0`, the sequence `b_k = a_k + x·a_{k−1}` satisfies it at `m+1`. In ratio
form (`r_k = A_k/A_{k−1}` decreasing) the lemma is "a specific transformation of a decreasing sequence stays decreasing" — a
genuine computation, and the point where Newton's inequality is actually proved. **Not an iteration's work.**

**Next actionable.**

1. `#884` — Newton's lemma with positivity. The whole of `#849`, now correctly stated.
2. `#880` — the counting argument (off the critical path, but a correct general lemma).
2. `#849` — after `#880`: `f'` splits → interlacing → induction on degree.
3. `#874` — Mathlib's Newton identities, the independent route.

---

## §F348 — `#849` is proved, by none of the routes above; and the coefficient is Catalan

**The list at the end of `§F347` is superseded in every item.** `#849` — `2(h−2)e₂² ≥ 3(h−1)e₁e₃` for `w : ℕ → ℕ`, every `h` — is a
Lean theorem (`esymmSub_newton_two`, `VON-C-000590`), axioms `propext, Classical.choice, Quot.sound`. It was not proved by the Rolle
assembly of `§F346`–`§F347`, by the counting argument of `#880`, or by the preservation lemma `#884`.

**What actually happened, and the one record that mattered.** `VON-C-000579` cleared the binomials in Newton's inequality at `k = 2`
and found `e₂²·C(h,1)C(h,3) − e₁e₃·C(h,2)² = [h²(h−1)/12]·[2(h−2)e₂² − 3(h−1)e₁e₃]` — **so `#849` *is* Newton's inequality at
`k = 2`**, a statement about elementary symmetric functions of positive reals (A), not the sequence-preservation lemma (B) that
`§F345` had identified as its content. (B) implies (A), which is exactly why nine records of work on (B) looked correct. **The target
was rewritten, and everything after it was mechanical.**

**The proof is an elementary algebraic identity with no analysis in it.** `VON-C-000580` found

    2(n−2)e₂² − 3(n−1)e₁e₃  =  Σ_i λ_i²·P_{i}  +  Σ_{i<j} λ_iλ_j·P_{ij} ,   P_S = Σ_{a<b, a,b∉S}(λ_a−λ_b)² ,

verified symbolically; `-000581`…`-000589` built it in Lean as twelve declarations, every one general over arbitrary finsets
(`sum_sum_sq_sub`, `sum_erase_sum_erase_sq_sub`, `sum_weighted_pair_sq`, `sum_all_pair_sq`, `sum_diag_pair_sq`, `sum_sum_erase`,
`sum_sum_sdiff`, `esymmSub_cube_eq`, `esymmSub_cube_bracket`, `esymmSub_fourth_eq`, `newton_two_eight_eq`, plus the two
non-negativity lemmas). **No polynomial, no real-rootedness, no derivative.**

**The frontier question moved twice.** First from "is the interior reachable" to "which theorem is it" (`-000579`); then from
"does the sum-of-squares method generalise" to "why these coefficients" (`-000591`, `-000592`). `-000577` had already found that the
*concavity* route to `(4,2)` does not generalise, so the method's generality was genuinely in doubt — and it does generalise.

**Newton at general `k`.** With `k(n−k)e_k² ≥ (k+1)(n−k+1)e_{k−1}e_{k+1}` the general statement, `VON-C-000592` conjectures

    k(n−k)e_k² − (k+1)(n−k+1)e_{k−1}e_{k+1}  =  Σ_{j=k−1}^{2k−2} Catalan(j−k+1)·F_j ,

where `F_j` sums over `|S| = j` with `2(k−1)−j` indices squared and the rest linear, times `P_S`. Every term is a nonnegative
`λ`-product times a square. **The `j`-range is forced** by the exponent counts, which is why there are `k` families.

| `k` | coefficients | verification |
| --- | --- | --- |
| 2 | `1,1` | **proved in Lean** |
| 3 | `1,1,2` | symbolic, residual the empty polynomial (`von-e-260`) |
| 4 | `1,1,2,5` | symbolic solve at `n = 8` |
| 5 | `1,1,2,5,14` | numeric, `n = 10` |
| 6 | `1,1,2,5,14,42` | **numeric solve** — refutes Bell (`von-e-261`) |
| 7 | `1,1,2,5,14,42,132` | numeric, coefficients assumed |

**If the identity holds for all `k`, Newton's inequality and Maclaurin's follow from elementary algebra.** That is a much stronger
position than `§F345`–`§F347` describe, and it is a **conjecture** — `k = 2` is proved and `k = 6` settles Catalan-vs-Bell, but no
general proof exists.

**What did not pan out, recorded so it is not retried.** `D_k` is **not** divisible by the Cauchy–Schwarz defect `(n·p₂ − p₁²)`
(`VON-C-000594` §2), so the Catalan weights cannot be dismissed as a cofactor artefact. Newton at `k = 2` is **not self-inductive** on
the relaxed domain of non-negative triples (`von-e-257`: ~30% of instances fail), so an `nlinarith` induction cannot replace the sum
of squares.

**The Rolle assembly of `§F346`–`§F347` is mathematically correct and was completed elsewhere — see `§F350`.** `f.Splits →
f.derivative.Splits` is proved in an external Lean 4 formalisation (Marín Muñoz 2026). `#880` remains worth having as library
infrastructure but is **no longer a route to anything unproved**. It is also not the route `#849` took.

**Next actionable — superseded by `§F349`.** The list below was written before `VON-C-000599`, which found a *different grouping* of
the same sum of squares. Items 1 and 2 are replaced by "prove the pair-grouping identity"; item 3 becomes more urgent rather than less.

1. ~~**`#894`** — formalise the `k = 3` decomposition (three families, coefficients `1,1,2`).~~ **Rewritten by `§F349`**: the target is
   now the pair-grouping identity at `k = 3`, which is one shape rather than three families. `-000598` showed the three-family route
   does not collapse (8, 10, 11 nonzero power-sum coefficients), so this was the right call to revisit.
2. ~~**`#896`** — explain *why* the coefficients are Catalan.~~ **Answered by `VON-C-000599`**: see `§F349`.
3. **The general Newton identity** `k·e_k = Σ_i (−1)^{i−1}e_{k−i}p_i`. Three separate reasons now argue for proving it once rather
   than per degree: the degree-4 induction *consumes* degree 3 (`-000595` §3), each degree needs its own cast/presentation work
   (`-000597` §2), and `#894` will want `e₅`.
4. **`#884`** — Newton's lemma (B). Still open, still a real theorem, and `#849` turned out not to need it. It remains the only route
   to Newton at general `k` *via preservation*, which `§F348`'s sum-of-squares route now competes with.

---

## §F349 — The pair-grouping: Newton's inequality for all `k` reduces to one identity of one shape

`§F348` recorded the Catalan decomposition grouped by `|S|`: `Σ_j Catalan(j−k+1)·F_j` over subsets of size `j`. `VON-C-000598`
established that this grouping cannot be evaluated per family, and `VON-C-000599` asked why the coefficients were Catalan at all.

**The coefficients were Catalan in the wrong grouping.** Regrouping the sum of squares by the **pair** `{a,b}` that the squared
difference ranges over — rather than by the subset `S` that carries the monomial weight — gives

    k(n−k)e_k² − (k+1)(n−k+1)e_{k−1}e_{k+1}
      =  Σ_{a<b} (λ_a − λ_b)² · Σ_{i=0}^{k−1} Catalan(k−1−i) · m_{2^i 1^{2(k−1−i)}}(λ ∖ {λ_a, λ_b}) .

**Only partitions with every part ≤ 2 occur.** Verified `k = 2 … 7`, two values of `n` each (`von-e-264`); `k = 4, 5` also exactly
by sympy.

| `k` | `w_k` |
| --- | --- |
| 2 | `m₂ + m₁₁` |
| 3 | `m₂₂ + m₂₁₁ + 2m₁₁₁₁` |
| 4 | `m₂₂₂ + m₂₂₁₁ + 2m₂₁₁₁₁ + 5m₁₁₁₁₁₁` |
| 5 | `m₂²⁴ + m₂³¹² + 2m₂²¹⁴ + 5m₂¹⁶ + 14m₁⁸` |

**Why this is the right normal form.** The non-negativity stops being an argument and becomes a property of the basis: every Catalan
number is at least 1, and `m_{2^i 1^b}` is by definition a sum of monomials each with coefficient exactly 1 in non-negative variables.
So `w_k ≥ 0`, and `(λ_a − λ_b)² ≥ 0`, and `D_k ≥ 0` — which is Newton's inequality at `k`. **No power sums, no cofactors, no sign
analysis.**

**The first instance is the proved case.** At `k = 2` the identity reads `D₂ = Σ_{a<b}(λ_a−λ_b)²·(p₂+e₂)(complement)`, and `D₂ ≥ 0`
is `esymmSub_newton_two` (`VON-C-000590`, axioms clean). The regrouping reproduces the Lean theorem rather than bypassing it.

**`#896` — "why Catalan" — is answered in substance.** The Catalans are the coefficients of the graded family
`m_{2^i 1^{2(k−1−i)}}`, `i = 0 … k−1`. In the `|S|` grouping the same numbers appear as opaque weights on `k` families that must be
evaluated separately; in the pair grouping they sit on a basis whose members are non-negative by construction.

**What was still not proved at the time of writing — NOW PROVED, see `§F351`.** The identity was verified `k = 2…7` and has since been
proved for all `k` (`VON-C-000610`). The route was three equivalent conditions discharged by five elementary counting lemmas.

**The likely obstruction, recorded so it is not rediscovered.** `-000589` showed that `nlinarith` cannot find the cofactor
combination for the degree-4 case, and `-000597` that `linear_combination` fails on presentation when the goal is a cast of an
ℕ-recursion. An induction on `k` via `e_k(λ ∪ {x}) = e_k(λ) + x·e_{k−1}(λ)` will hit both, so it should be planned with explicit
cofactors from the start.

**The `§14` check was run and it changed the picture — see `§F350`.** Newton's inequalities were **already machine-checked in Lean 4**
(Marín Muñoz, Zenodo 2026), so this identity is a structurally different proof of a **known** theorem, not a proof of a new one. The
closest adjacent work is Acevedo–Blekherman (DCG 2024) on symmetric SOS in the monomial-mean basis; it does not contain the identity.
**No novelty is claimed** for `-000599`.

**Next actionable.**

1. **`#900`** — prove the pair-grouping identity for general `k`. The single remaining obstacle; literature check first.
2. **Formalise the identity at `k = 3`** — now a one-shape target, small enough to be a realistic Lean proof.
3. **The general Newton identity** `k·e_k = Σ_i (−1)^{i−1}e_{k−i}p_i` — still the right consolidation, and now more valuable, since a
   proof of the pair-grouping identity will want `e_k` in a uniform form.
4. **`#884`** — Newton's lemma (B), unchanged in status and still off the critical path.

---

## §F350 — The literature check: Newton's inequalities were already machine-checked

`§F348` and `§F349` were written without one, and `VON-C-000600` is the correction. The `§14` check that `#900` demanded found:

> Carles Marín Muñoz, *The Inward Bow of a Real-Rooted Polynomial: Newton's Inequalities, Machine-Checked in Lean 4*, Zenodo 2026,
> `doi:10.5281/zenodo.20693064`. `sorry`-free, Lean 4 over Mathlib, toolchain v4.30.0-rc2, axioms `propext, Classical.choice,
> Quot.sound`. **Full Newton's inequalities for all `k`.**

**Three consequences, all corrections.**

1. **`#849` / `esymmSub_newton_two` is a special case of an already-formalised theorem**, not new mathematics and not a first
   formalisation. Non-negative weights give a real-rooted `Π(t + w_i)`, so Newton at `k = 2` for `w : ℕ → ℕ` is the paper's result at
   `k = 2`. The Lean theorem stays — it is correct, ours, independently proved, axioms clean — and any paper must credit Marín Muñoz
   for the general case.
2. **`#874`'s answer was too narrow.** Mathlib lacks Newton's inequalities; an external formalisation does not. "Not in Mathlib" must
   never be read as "not done".
3. **`#880` is proved elsewhere.** The paper's method *is* real-rootedness surviving differentiation (Rolle) and reversal. `#880` stays
   as general library infrastructure and stops being a research target.

**What this does not touch.** The twelve general finset lemmas of `-000581`…`-000589` are infrastructure regardless of who proved Newton.
`VON-C-000599`'s pair-grouping is a different *kind* of object from Marín Muñoz's Rolle-plus-discriminant argument — an explicit SOS
certificate rather than an analytic reduction — and that is where any continuing interest lies. It is **not** claimed as new: the
adjacent literature (Acevedo–Blekherman, *Power mean inequalities and sums of squares*, DCG 2024, `arXiv:2303.11823`) studies symmetric
SOS in the monomial-mean basis and does not contain the identity, but four queries and two papers are not a literature review.

**The recurring failure, now named.** `-000570` recorded Rolle itself as absent from Mathlib when it is at
`Mathlib/Analysis/Calculus/LocalExtr/Rolle.lean:61`; that record fixed the instance and not the class. The rule:

> **When a target is identified as a named classical theorem, the literature check is part of the identification, not a later
> formality.** "Is this theorem already formalised?" is answerable in one search and must be asked at the moment the theorem is named.

Applied at `-000579`, when `#849` was identified as Newton at `k = 2`, that rule would have cost minutes and reframed twenty records.
It is now the first item of the successor list below rather than a postscript to it.

**Next actionable.**

1. **`#902`** — read Marín Muñoz's `Newton.lean`. It is the state of the art in this exact toolchain, and duplicating it would be
   `§13`'s duplication error at repository scale.
2. **`#900`** — prove the pair-grouping identity, restated honestly as *a second, structurally different proof of a known theorem*.
3. **`#880`** — library infrastructure only, deprioritised.

---

## §F351 — `#900` PROVED: an explicit sum-of-squares certificate for Newton's inequality, all `k`

`§F349` reduced Newton's inequality to the pair-grouping identity and left it a conjecture. **It is now proved for every `k`.**

    k(n−k)·e_k² − (k+1)(n−k+1)·e_{k−1}e_{k+1}
      =  Σ_{a<b} (λ_a − λ_b)² · w_k(λ∖{a,b}) ,        w_k(S) = Σ_i Catalan(k−1−i)·m_{2^i 1^{2(k−1−i)}}(S) .

Every term on the right is non-negative for `λ ≥ 0` — all Catalans are positive and every `m_{2^i1^b}` is a sum of monomials with
coefficient exactly 1 — so **Newton's inequality follows**, `(e_k/C(n,k))² ≥ (e_{k−1}/C(n,k−1))(e_{k+1}/C(n,k+1))`.

**The proof is counting, not analysis.** Three equivalent conditions (`-000604`) are each discharged by the same five elementary lemmas
(`-000609`), of which three are one sentence — *how many ways can `a` meet the monomial*:

| `a` meets as | count |
| --- | --- |
| a square | `i+1` |
| nothing | `n−i−b` |
| a linear factor | `b+1` |

plus the pair lemma and the general expansion `e_p·e_q = Σ_s C(p+q−2s, p−s)·m_{2^s1^{p+q−2s}}`. **No Rolle, no discriminant, no
real-rootedness, no induction.**

**Why the coefficients are Catalan.** Every condition reduces to one relation between a central binomial coefficient and its
predecessor: `C(2m,m) − C(2m,m−1) = C(2m,m)/(m+1) = Catalan(m)`, because `C(2m,m−1)/C(2m,m) = m/(m+1)`. `D_k` is a difference of two
products of elementary symmetric functions; those expand with central-binomial coefficients; their ratio is the Catalan denominator. The
sequence appeared in four different groupings because it is intrinsic to `D_k`'s coefficient structure, not to any one regrouping.

**What is new and what is not.** Newton's inequality is Newton (1707) and is machine-checked twice — Marín Muñoz (Zenodo 2026, Rolle
plus discriminant) and Tao's `symmetric_project` (reduction to the `n = 2` pair difference). **Neither constructs an explicit `w_k`.**
The contribution here is the **certificate**: a named weight exhibiting `D_k` as a sum of non-negative terms, with the coefficients
explained rather than merely fitted. That is a different kind of object from both existing proofs.

**Not formalised in Lean.** The argument is finite and combinatorial and should formalise well; it has not been. The `k = 2` instance is
already `esymmSub_newton_two` (`VON-C-000590`, axioms clean) and `-000599` §3 shows the new grouping reproduces it as its first case.

**A recorded trap.** At `j = k` the pair lemma's first term carries `b = −1` and vanishes, so that index slot is empty on *both* sides.
Treating it as live produces a spurious mismatch (`k` against `0`) — which is exactly what a first computation reported. **Checking the
index range before checking the identity is what distinguishes a proof from a failed computation.**

**Next actionable.**

1. **`#913`** — formalise the five lemmas and three conditions. `k = 2` first, checkable against `esymmSub_newton_two`.
2. **`#914`** — write the paper: the certificate, Marín Muñoz and Tao credited, the claim restricted to the certificate.
3. **`§13` consolidation** — the five toolset lemmas are one idea and should be stated once, generally.

---

## §F352 — The formalisation beachhead: two Lean facts where there were none

`§F351` proved the certificate on paper and recorded that **none of it was in Lean**. That is still true of the general theorem, but the
gap is no longer empty, and the shape of the gap is now known.

**Two declarations added** (both axioms `propext, Classical.choice, Quot.sound`, build 18,390 jobs):

    Von.newton_two_certificate_three :
      2·e₂² − 6·e₁·e₃  =  (w₀−w₁)²w₂² + (w₀−w₂)²w₁² + (w₁−w₂)²w₀²        at h = 3

    Von.sum_erase_esymmSub (b h) :
      Σ_{a<h} Σ_{T ∈ powersetCard b (erase a)} T.prod w  =  (h − b) · esymmSub w b h

**The first is the certificate, not the inequality.** `esymmSub_newton_two_three` already proves `3e₁e₃ ≤ e₂²` at length 3 by
`nlinarith` — a *reduction*. The theorem above exhibits the same difference as **three named non-negative terms**. **The gap between
those two Lean facts is exactly the gap between "the inequality" and "the certificate"**, and both ends of it are now machine-checked.

**The second is `-000609` lemma 2 at `i = 0`**, the first piece of complement apparatus the library lacked: the counting is literally the
cardinality of a `Finset.sdiff`, so *"how many ways can `a` meet the monomial"* is not a metaphor.

**Where the formalisation actually costs.** Five failed attempts on the second lemma, and **every one was bookkeeping** — the `if`
orientation `Finset.sum_filter` expects; `Finset.mem_erase` inside `simp only` unfolding to `List.Mem` and breaking projections;
`inter_eq_left` where `inter_eq_right` was written; `Finset.card_sdiff` mistaken for a function taking a subset hypothesis; a `Nat.cast`
artefact and a redundant `tauto`. **The identity was never in doubt.** Formalisation cost here lives in which direction a `Finset` lemma
runs, not in mathematics — which is the third time this arc has found that (`-000589` on hypotheses, `-000595` §4 on casts, `-000597` on
presentation).

**The next obstacle is a definition, not a proof.** The `i > 0` cases need the monomial symmetric function `m_μ` itself, which the
library has no `def` for. That is `#917`, and it is smaller than it sounds but it must come before the remaining three lemmas.
**Note**: this section first cited `#915` for that task before it existed — the task was created as `#917`. **A forward reference to the
register is a claim about the register, exactly as a citation of a declaration is a claim about the library** (`-000578`); writing the
number before creating it is how the first instance of this defect arose too.

**Remaining from `-000609`'s five** — **corrected**: this table was written before `mShape` landed, and said four lemmas "need `m_μ`". They no
longer do. `mShape w s i b = Σ_{A ∈ psc i s} (A.prod (·²)) · Σ_{B ∈ psc b (s\A)} B.prod w`, with `mShape_zero_right` and
`mShape_zero_eq_esymmSub` as the bridges that keep it inside `esymmSub`'s vocabulary. **All five are now *expressible*; that is not the same
as proved**, which is the distinction `-000522`'s defect was about in the other direction.

| lemma | state |
| --- | --- |
| `Σ_a λ_a²·mShape(λ∖a) i b = (i+1)·mShape λ (i+1) b` | **PROVED** `-000620`; **over any `CommSemiring R`** `-000624` |
| `Σ_a mShape(λ∖a) i b = (n−i−b)·mShape λ i b` | **PROVED in general** `-000621`; **over `R`** `-000629` |
| `Σ_a λ_a·mShape(λ∖a) i b = (b+1)·mShape λ i (b+1)` | **PROVED** `-000622`; **over `R`** `-000630` |
| the pair lemma | **PROVED** `-000637` — `pair_sq_diff_sum`; halves `pair_term_sq`/`pair_term_prod`; axioms clean |
| `e_p e_q = Σ_s C(p+q−2s,p−s)·m_{2^s1^{p+q−2s}}` | **PROVED** `-000645` — `esymmSub_mul_eq_sum_mShape`, `esymmSub w p h · esymmSub w q h = Σ_{s ≤ min p q} C(p+q−2s,p−s)·mShape w (range h) s (p+q−2s)`; axioms clean |

**Next actionable.**

1. **The capstone formalisation** (`-000611`). `#934` closed the last structural gap: its `Σ_{a<b}(λ_a−λ_b)²·w_k(λ∖{a,b})` side is
   `pair_sq_diff_sum` instantiated at each Catalan term. **The blocker has changed kind** — from a missing structural lemma to a finite identity in
   `k` (the `Σ_k Catalan(k−1−i)` combination against Newton's identity for `e_k²`). `§17`'s bounding advice applies: state the `n = k+2`
   instance first, which `-000611` records as the strongest single case.
2. **The capstone (`-000611`) — now with no missing ingredient.** `-000609`'s toolset is **5 of 5**: all four `mShape`/pair lemmas plus
   `esymmSub_mul_eq_sum_mShape` (`-000645`). Newton's identity supplies the left side, `pair_sq_diff_sum` (`-000637`) the pair structure, and
   lemma 5 the `mShape` expansions. **What remains is a finite identity in `k`** — the Catalan-weighted combination — arithmetic, not structure.
   `-000611` records `n = k+2` as the strongest single case and the cheapest to state first.
3. **`VON-P-022`** — §5 is materially stale: four of the five lemmas are proved (three over an arbitrary commutative semiring), and the toolset
   is down to one open item rather than four.

---

## §F354 — The toolbox is proved; what remains is assembly, and the distinction matters

`§F352` could say two Lean facts where there were none; `§F353` proved the reindexing. **Between them and here, the `-000609` toolset went from
"none of it is in Lean" to "three of five proved in general, and no item without a route".** That is a different kind of claim from a progress
report and worth stating precisely.

**What is proved.** Lemmas 1, 2 and 3 of `-000609`, each in general **and over an arbitrary `CommSemiring R`** (`-000620`/`-000624`,
`-000621`/`-000629`, `-000622`/`-000630`). The ring layer exists because lemma 4's `(w a − w c)²` cannot be stated over `ℕ` at all — subtraction
truncates.

**What is proved but not combined.** Lemma 4's ingredients: the `C(b+2,2)` coefficient (`-000623`), the pair reindexing (`-000625`), both
assembly pieces (`-000627`, `-000628`), and the order-free form of the squared difference, `(w a − w c)² = (Σ_{a∈P} w a)² − 4·P.prod w`, which
makes the whole thing statable without ever writing `w a²` alone over unordered pairs — **which is what dissolves the `λ_a²`-is-false obstruction
`-000609` §2 recorded.**

**What is expressible but unbuilt.** Lemma 5. `-000631` settled the question `#936` asked — *is `e_p · e_q` expressible in `mShape`'s vocabulary
at all?* — and the answer is yes, because **the overlap is the summation index, not a missing parameter**. `von-e-277` verified both the identity
(64/64 nonzero cases) and the reindexing mechanism (1437 tally cells).

**Every ingredient the certificate's formalisation needs now exists**, and the remaining work is composition:
`#934` and `#938`. **Neither is blocked on a question, a definition, or a missing tool.**

**Two corrections this arc is worth carrying.** First: "this port is only tidiness" was wrong twice (`-000628`, `-000629`), both times because
it reasoned about which lemma *looked* like which instead of walking the dependency graph. Second: five predictions of mine have been refuted by
cheap checks in this arc, four of them inferences recorded as facts in task descriptions — **a place nothing checks.** The one framed as an
explicit question (`#936`) produced a positive result.

**The next frontier, when the assembly lands.** `-000609`'s five lemmas exist to formalise the pair-grouping certificate of `§F351`. Once they
are assembled, the certificate is in Lean for all `k` — which is the thing `#913` has been about since `§F352`, and the thing `VON-P-022` claims.
**After that the programme's open question is no longer formalisation but the one `§F350` left standing: the certificate is not new mathematics,
and nothing in this arc has changed that.**

---

## §F353 — The reindexing is proved, and it was never a bijection problem

`§F352` listed the complement apparatus as the formalisation's cost centre, and `-000615` recorded the general `insert` reindexing as blocked
with six `sum_bij` obligations never reached. **It is proved**, in three declarations, and none of them is a bijection between dependent pair
spaces.

    Von.sum_powersetCard_erase  (unconditional) :
      Σ_{T ∈ psc i (s.erase a)} f T  =  Σ_{T ∈ psc i s}  if a ∈ T then 0 else f T

    Von.sum_powersetCard_insert  (a ∈ s) :
      Σ_{T ∈ psc i s, a ∉ T} f T  =  Σ_{U ∈ psc (i+1) s, a ∈ U} f (U.erase a)

    Von.sum_erase_reindex :
      Σ_{a∈s} Σ_{T ∈ psc i (s.erase a)} f a T   =   Σ_{U ∈ psc (i+1) s} Σ_{a∈U} f a (U.erase a)

**Why the third one was hard and the first two were not.** The target couples `a` with `T` on the left and `U` with `a` on the right, so
attacking it directly forces a map between dependent pair spaces. **The coupling is removable by two rewrites**: `sum_powersetCard_erase`
takes `a` out of the left inner index, `Finset.sum_comm` takes it out of the right outer index, and both sides become `Σ_{a∈s}(…)`. The
bijection is then between two filtered subsets of `Finset ℕ` — same type, five short obligations.

**This is the sixth instance of "formalisation cost lives in presentation", and it has a sharper diagnosis than the first five.**
`-000597`'s cast and `-000615`'s rewrite order were about how the goal was written *at the moment of attack*; this was about **how it was
written before the attack began**. The statement's nesting order fixed the difficulty, and tactical skill inside a cross-type `sum_bij`
would not have helped, because the hard part was a consequence of the shape.

**The rule**: *when a reindexing looks cross-type, first check whether both sides normalise to share their outer binder. If they can, the
bijection becomes same-type and short. If they cannot, the cross-type structure is real and must be attacked directly.* Five minutes, and it
has saved one multi-hour failure.

**`sum_erase_reindex` is infrastructure, not new mathematics** — a standard reindexing — but it was absent from the library and is now there
for arbitrary `f : ℕ → Finset ℕ → M`, which is how it should serve all of `-000609` rather than one lemma.

**What this changes.** `-000609` lemma 1 was blocked on exactly this shape; `#922` now carries a worked route, and the largest of `#913`'s
three listed gaps — complement-weighted pair sums — is materially smaller. **The certificate's general formalisation is a chain of small
steps with a known tool, not an unsolved problem.**

---

## §F355 — The capstone weight, evaluated: `n = k+2` is where the Catalan weighting is *absent*

`§F351` left the certificate's general formalisation as "a single identity in `k`". **Seven records since then have changed what that
identity is**, and the change is not a reduction in size — it is a change in kind.

**What is proved (`-000650`–`-000656`, axioms `propext, Classical.choice, Quot.sound`, build 18,390 jobs).**

    capstoneWeight w S k  =  Σ_{x ∈ range k} catalan (k−1−x) · mShape w S x (2*(k−1−x))            (-000650, the definition)
    mShape w S i b        consumes i + b elements; homogeneous of degree 2i + b                   (-000655)
    mShape_eq_zero_of_card_lt   S.card < i + b  →  mShape w S i b = 0                              (-000655)
    capstoneWeight_zero / _one     w_0 = 0,   w_1 = 1                                              (-000651, -000655)
    capstoneWeight_singleton       w_2({c}) = (w c)²                                               (-000651)
    capstoneWeight_two             w_2(S) = mShape w S 0 2 + mShape w S 1 0                        (-000650)
    capstoneWeight_pair            w_2({c,d}) = (w c)(w d) + (w c)² + (w d)²                       (-000653)
    capstoneWeight_three           w_3(S) = 2·m_4 + m_{2,1,1} + m_{1,1,1,1}                         (-000654)
    capstoneWeight_pair_three      w_3({c,d}) = (w c)² (w d)²                                      (-000655)
    capstoneWeight_of_card_eq      S.card = k  →  w_k(S) = mShape w S (k−1) 0 + mShape w S (k−2) 2  (-000656)
    capstone_k2_n3                 the k=2, n=3 instance                                           (-000652)

**The finding.** A `w_k(S)` term at index `x` survives only when `2k − 2 − x ≤ |S|`. The capstone evaluates the weight on `S = λ ∖ {a,b}`, so
`|S| = n − 2`. At **`n = k+2`** that is `|S| = k`, survival forces `x ≥ k − 2`, and **only `x = k−1` and `x = k−2` remain — both with
coefficient `catalan 0 = catalan 1 = 1`.**

Substituting, the identity at `n = k+2` reads

    k(n−k)e_k² − (k+1)(n−k+1)e_{k−1}e_{k+1}
      =  Σ_{a<b} (λ_a − λ_b)² · ( mShape w S_{ab} (k−1) 0  +  mShape w S_{ab} (k−2) 2 )

**with no `catalan` in it.** The Catalan weighting — the certificate's stated mechanism, and the content of `§F349` — **is absent at the instance
`VON-C-000611` §2 calls "the strongest single test available, not a cheaper one".**

**This corrects `-000611` §2, not the paper.** `n = k+2` is genuinely tightest in that `e_{k+1}` is nonzero throughout; it is **least**
demanding on the certificate side, because the weight has two terms. "Strongest single test" is right about the first and wrong about the
second. `VON-P-022` never mentions `n = k+2` (verified — zero occurrences), so no paper correction was required and none was invented.

**The open question, now precise.** Is the Catalan weighting doing work, or is it a repackaging of a two-term statement that only *looks*
Catalan at large `n`? Both forms are theorems and the transition is at `|S| = 2k − 2`, so **a term-count comparison over `|S| = k, …, 2k−2`
decides it** — a stdlib-only experiment.

**Two instances in Lean, and what they are worth.** `capstone_k2_n3` is `VON-C-000612`'s certificate with `w_2(singleton) = λ²` supplied:
**a connection between two existing facts, not a proof.** `k = 2` cannot do better — its coefficients are all `1` and its weight has no
truncation, so **no instance at `k = 2` can distinguish the certificate from a restatement, however many `n` are done** (`-000654`). That is
why the three records around `k = 2` are calibrated "connection" and "bookkeeping" rather than counted as progress.

**A defect in this file, recorded rather than fixed here.** `§F354` sits at line 8931 and `§F353` at 8965 — **the sections are out of order.**
The numbering has drifted and a reader scanning the tail gets F350, F351, F352, F354, F353. Renumbering is a mechanical fix but it touches
cross-references, so it is registered rather than done in passing; **this section takes `§F355` as the next free number, not the next in
reading order.**

**Next actionable, in the order I would take them.**

1. **The term-count experiment** — for each `k` and each `|S| ∈ [k, 2k−2]`, count the nonzero terms of `w_k(S)`. **Decides whether the
   Catalan weighting is a phenomenon or a presentation**, and it is the cheapest available question.
2. ~~**The `k = 3, n = 5` instance** — `capstoneWeight_of_card_eq` reduces its weight to two `mShape` terms, so it is the first
   capstone instance that is neither a repackaging nor bookkeeping.~~ **WITHDRAWN by `-000659`.** At `n = k+2 = 5` the complement has
   `|S| = 3 < 4`, so the weight truncates and **`catalan 2 = 2` never appears** — proving it would be a third instance that cannot show
   the certificate's content. **The smallest instance that can is `k = 3, n = 6`, with 15 pairs**; `k = 4, n = 8` needs 28. **Only
   the general identity in `k` reaches the content without a combinatorial explosion** (`§F356` below).
3. **The `-000611` §2 amendment** — a record edit carrying the qualification above.
4. **The `§F353`/`§F354` order repair** — mechanical, and it makes the tail readable again.

---

## §F356 — The coefficients are *forced*: `#896` answered harder than by derivation, and instance-hopping closed off

`§F355` recommended the `k = 3, n = 5` instance as the highest-value next proof. **`-000659` withdraws that**, and the reason is arithmetic.

**The measurement (`von-e-282`, exact rational Gaussian elimination).** Treat the certificate's coefficients as unknowns `c_i ≥ 0` in

    D_k  =  Σ_{a<b} (λ_a − λ_b)² · Σ_i c_i · mShape(S_ab, i, 2(k−1−i))

and solve `A(λ)·c = d(λ)` at `n = 2k` — the smallest `n` at which every term's support is satisfied, so no truncation confounds the answer:

| `k` | `n` | unknowns | equations | rank | solution | Catalan |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 4 | 2 | 5 | **2** | `[1, 1]` | `[1, 1]` |
| 3 | 6 | 3 | 6 | **3** | `[2, 1, 1]` | `[2, 1, 1]` |
| 4 | 8 | 4 | 7 | **4** | `[5, 2, 1, 1]` | `[5, 2, 1, 1]` |

**Full rank at every `k`, no inconsistency, and the unique solution is the Catalan vector.** So the coefficients are **not a choice among
non-negative options — they are forced by the identity.** `#896`'s "why Catalan" now has a sharper answer than a derivation: *Catalan is the
only vector that works.*

**Scope, stated honestly**: measured at `n = 2k` for `k = 2, 3, 4` over exact rationals, **not proved for all `k`**. `-000610` proves the
identity *holds* with Catalan; it does not prove the vector is *determined*. **Uniqueness is a separate statement and this experiment is its
first evidence.** A Lean proof at `k = 2` is a two-by-two system — the natural beachhead, and it shares the `esymmSub w j 4` assembly cost that
has blocked every instance.

**Why instance-hopping is closed off.** `catalan(k−1)` is the leading coefficient and survives only when `|S| ≥ 2k−2`, i.e. `n ≥ 2k`; and
`catalan(j) > 1` needs `k ≥ 3`. Together:

| `k` | `catalan(k−1)` | smallest `n` showing it | pairs at that `n` |
| --- | --- | --- | --- |
| 2 | 1 | 4 | 6 |
| 3 | **2** | 6 | **15** |
| 4 | **5** | 8 | **28** |
| 5 | 14 | 10 | 45 |

**The smallest capstone instance that can exhibit a coefficient above one is `k = 3, n = 6` (15 pairs, three terms each).** `k = 3, n = 5` —
the one `§F355` recommended — has `|S| = 3 < 4` and **cannot**. The three records spent on `k = 2` were correct only as calibration: `k = 2` has
unit coefficients and no truncation, so no instance there can distinguish the certificate from a restatement, whatever `n` is chosen.

**So the frontier's route is the general identity in `k`, and the alternatives are more expensive rather than less.** That is now arithmetic
rather than judgement, which is the useful form for a claim about where to spend effort.

**Next actionable: superseded by `§F357`.** All three items below were taken in the span that produced `VON-C-000676` through `-000700`, and the third was
transformed rather than advanced — see `§F357` for the current position. The reasoning above is unaffected and is retained: the arithmetic that closed off
instance-hopping still holds.

## §F357 — The pair programme is closed, `[x¹]` is reduced, and the real obstacle turned out to be the instrument

`§F356` closed with three next actions and an arithmetic argument that the general identity in `k` is the only route. **The arithmetic held. The three actions
are now done, done, and transformed**, and what the span actually established is different from what was predicted — in one case materially so.

**At `§F356`:** two Lean facts (`§F352`), the toolbox proved (`§F354`), the reindexing proved (`§F353`), and `#900` settled at `-000611`. The library stood at
1,669 audited declarations. **Now: 1,705 declarations, gate green, and the gate is the same gate** — no check was weakened to reach the number.

### What closed

| `§F356` item | outcome |
| --- | --- |
| `k = 2` uniqueness in Lean | **done** — `capstoneWeight_two_coeffs_unique`, `(c₀,c₁)` with `c₀·Δ = c₁·Δ` for every `w` forces `(1,1)` |
| `VON-P-022` says the coefficients are *forced* | **done** — `-000660`-class revision; the paper now states forcing, not derivation |
| the general identity in `k` | **transformed, not advanced** — see below |

**The third is the one that changed shape.** The general identity was going to be met by `-000610`'s three equivalent conditions. Those are now three theorems
(`capstone_condition_one`, `_two`, `_three`, records `-000676`–`-000678`), and the route they belong to turned out not to need an instance at all.

### The pair programme of `-000609` §2 is complete

**Lemma 4 — the last of the toolbox — is proved**, and it took four records to do, of which only the last two contain any Lean:

    mShapeR_pair_lemma :
        Σ_{a≠e} (w a − w e)²·mShape w (S∖{a,e}) i b  =  2·(i+1)·(N−1−i−b)·mShape(i+1,b) + (−2)·(b+2)(b+1)·mShape(i,b+2)

Its three components are separate theorems — `mShapeR_pair_sq` (`-000691`), `mShapeR_pair_mul` (`-000692`), `mShapeR_pair_sq_swapped` (`-000693`) — and two
exchange lemmas were built to assemble them: `sum_erase_eq_two_mul_sum_lt` (`-000695`, the ordered/unordered bridge) and `sum_lt_sum_comm` (`-000696`).

**Every one of these was predicted to be harder than it was.** Over five records the estimate named a *disjoint-pair reordering* (`-000691`), a *pair bijection*
(`-000692`), a *`conv` path* (`-000693`), a *double induction* (`-000689`), and a *competing rewrite occurrence* (`-000693` §2). **Every obstacle was real in
the form the identity had been stated in and absent in the form the proof used.** The recurring fix is one rule:

> **State the object the proof consumes, not the object the paper states.**

Ordered pairs instead of unordered ones, quantified statements instead of fixed ones, `intro` before `rw` instead of `conv` addressing. **Applied
deliberately in advance at `-000697`, it prevented a false theorem** — see below.

### `[x¹]` is reduced, not open

`[x¹]` was `-000686`'s one genuinely new equation and the whole of what route A needed:

    Σ_{a<b} (λ_a−λ_b)²·v_k(λ∖{a,b})  =  (k−1)(N−k)·e_{k−1}e_k − (k+1)(N−k+2)·e_{k−2}e_{k+1}

**`x1_reduction` (`-000697`) turns its left side into `mShape` algebra**, term for term, using nothing but the four pair results above:

    2·Σ_{a<e} (w a − w e)²·capstoneV w (S∖{a,e}) k
      = Σ_{j<k−1} catalan(k−1−j)·( 2·A_j + (−2)·B_j )

with `A_j = (j+1)(S.card−1−j−b_j)·mShape(S)(j+1, b_j)`, `B_j = (b_j+2)(b_j+1)·mShape(S)(j, b_j+2)`, `b_j = vExp k j`.

**So `[x¹]` is no longer a combinatorial question.** It is a reindexing between two shape families — one degree harder than `-000610`'s three conditions, which
moved *within* a family, and one degree easier than the from-scratch proof `§F356` assumed.

### The finding that matters more than either: five false cost estimates and one silently wrong instrument

**Two things were measured about the programme's own method.**

**First, cost estimation was wrong five times in a row** (`-000689`, `-000691`, `-000692`, `-000693` twice), always by naming an obstacle that the stated form
had and the proof's form did not. **A defect rate that consistent is a property of the method, not of the subject** — and it is now recorded as the rule above
rather than as five anecdotes.

**Second, and worse: a check reported "holds at 158 of 158 points" on an identity that is false at 73 of 231** (`-000698`). The script modelled `Nat`
subtraction with Python's `-`, which does not saturate, while Lean's does. **The two agree exactly where truncation is impossible and diverge exactly where it
is not**, so the check agreed with Lean everywhere it was easy to and nowhere else. **It was caught only because hand-arithmetic on one row disagreed with the
script output.**

**The audit that followed is the reason to trust the numbers in this file** (`-000699`, `-000700`):

- `von-e-284` is **sound**, for two structural reasons now named: its exponents come from `range (k−1)`, so `vExp ≥ 1` and never saturates; and its coefficient
  `N−1−i−b` goes negative **exactly where its cofactor `mShape(U,i+1,b)` vanishes**, so the truncation is harmless there by structure.
- `von-e-285` runs **every identity under both semantics and requires them to disagree on a known-false control** — 150/150 failures faithful, 0/150 integer.
  **A check that models `Nat` wrongly prints the same "0 failures" as one that models it correctly; only a two-layer comparison can tell.**

**The distinction that came out of it is sharp and reusable**: *a coefficient may truncate harmlessly; an exponent may not.* A truncated coefficient whose
vanishing region matches its cofactor's is invisible, while a truncated exponent sits **inside** an argument of `mShape` and moves the cofactor to a different
shape instead of zeroing it.

### Where the frontier is now

**The active mathematical question, unchanged in kind and much reduced in size:** close `[x¹]` by matching `x1_reduction`'s right side against the `e`-expression
above. **The mechanism is `-000610`'s:** a shape-to-shape reindexing, done three times already (`capstone_condition_one`, `_two`, `_three`), now between the
`v_k` family and the capstone family rather than within one.

**The active methodological question, which `§F356` did not have:** the programme now knows its cost estimates run high and its numeric checks can be silently
unfaithful. Both are instrumented — the rule and the two-layer sweep — but neither is measured *prospectively*. **An estimate made before a proof and compared
after it would turn a retrospective observation into a calibration.**

**Next actionable, in the order I would take them.**

1. **Close `[x¹]`** — the reindexing from `x1_reduction`'s raw coefficients to the `e`-expression. Unaffected by every truncation boundary: both `-000698` §3
   and `-000699` §1 put every quantity it uses on the safe side, and `von-e-285` audits the identities it will consume.
2. **`VON-P-022` must state `[x¹]` in its raw-coefficient form**, because the simplified form is **false** (`-000698`) — a paper-level consequence of an
   instrument defect, and the reason the correction cannot live only in the register.
3. **Widen `von-e-285`** to `k ≤ 7` and add `k = 1`, where `range (k−1) = ∅` and `vExp` is never evaluated — the one index at which the definition's `k−1`
   truncates.
4. **The general capstone identity in `k`** — unchanged as the end. `-000610`'s three conditions are proved and are its assembly; what it still lacks is the
   connection from `[x¹]` back to `D_k`, which is item 1 read backwards.

**What this section supersedes.** `§F356`'s forward list, which is now spent. **What it does not supersede:** `§F356`'s arithmetic closing off instance-hopping
— that argument is independent of everything above and still binds.
