# RESEARCH FRONTIER

*Rewritten at iteration 84 after a full review; history moved to `Documentation/Frontier-Archive.md` (1 584 lines) and
the review itself to `Documentation/Frontier-Review-84.md`. The archive is where "why is this question framed this way"
is answered; this file is where work starts.*

**Snapshot at iteration 150:** `Documentation/Frontier-Review-150.md` — established results by area, open questions with their
obstructions and cost estimates, what is settled and must not be reopened, and an explicit recommendation for the next iteration.
Read that first; the sections below are the working log.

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
| public library | 18 modules, **280 audited declarations**, axiom set `propext, Classical.choice, Quot.sound` |
| conjecture register | 82 records — 56 proved, 18 refuted, plus 8 classified otherwise |
| papers | 9, every cited declaration machine-checked against the axiom audit |
| experiments | 24, all deterministic and artefact-checked |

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

