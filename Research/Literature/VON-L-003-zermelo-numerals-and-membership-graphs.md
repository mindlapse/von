# VON-L-003 — Zermelo numerals and the sets–graphs programme

**Searched:** 2026-12-10, against task (the novelty check that had been registered but never run).
**Verdict: the extremal family of `VON-C-000098` is a classical construction with a name, and the bridge it lives on is a
published research programme. No novelty is claimed.**

## 1. The extremal family has a name: Zermelo numerals

Our `tower` is defined by `tower 0 = ∅`, `tower (n+1) = {tower n}`, i.e. `∅, {∅}, {{∅}}, {{{∅}}}, …`.

That is **exactly the Zermelo numerals**, Zermelo's own encoding of the natural numbers in his formulation of the axiom of
infinity: `0 = ∅`, `n + 1 = {n}`. It is contrasted with the von Neumann numerals (`n + 1 = n ∪ {n}`) in every text that
discusses the two encodings; e.g. the survey *Intuitionistic Sets and Ordinals* states explicitly
"0 = ∅, 1 = {∅}, 2 = {{∅}}, 3 = {{{∅}}}, …, i.e. n + 1 = {n}". The notation `{∅}^n` with `{∅}^0 = ∅`,
`{∅}^{n+1} = {{∅}^n}` also appears in the recent hereditarily-finite-set literature (Cantone–Omodeo–Policriti,
*Continued Hereditarily Finite Set-Approximations*, CEUR-WS Vol-3428).

So `Von.tower` is a **re-naming of a 1908 construction**, and `VON-C-000098`'s content is:

> the hereditarily finite sets whose membership graph is a tree are exactly the Zermelo numerals.

## 2. The bridge is a published programme

`Documentation/Bridges.md` §2 treats "sets → rooted digraph" as one of Von's seven bridges. It is the subject of a
monograph:

* E. G. Omodeo, A. Policriti, A. I. Tomescu, **On Sets and Graphs: Perspectives on Logic and Combinatorics**,
  Springer 2017. Chapters on membership graphs, *The Undirected Structure Underlying Sets*, and (in the same line)
  "Proof Pearl: Claw-Free Graphs Mirrored into Transitive Hereditarily Finite Sets".
* E. Omodeo, C. Piazza, A. Policriti, A. I. Tomescu, *Hyper-extensionality and one-node elimination on membership
  graphs* (CEUR-WS Vol-1195).
* L. Kirby, *Ordinal operations on graph representations of sets* (Math. Log. Quart. 2012) and *Digraph parameters and
  finite set arithmetic* (2015) — the same correspondence, arithmetic side.
* The Ackermann-encoding line already in `Research/Literature/index.md` (Cantone–Policriti 2018; Policriti–D'Antoni)
  is the arithmetic face of the same programme.

## 3. What Von actually contributed

Honest accounting, in ascending order of substance:

1. **Formalization.** `Von.edgeCount_eq_iff_exists_tower` and its supporting chain are, as far as this search can tell,
   not in Mathlib and not formalized anywhere in Lean. That is real work and no more than that.
2. **A quantitative formulation.** The statement "membership graph is a tree" is expressed as an *edge-count identity*
   `E = |tc x| − 1` for the closure, together with the spanning-tree bound `E ≥ |tc x| − 1` proved by counting rather
   than by graph theory (`VON-C-000090`). In the sets-as-graphs framework this is a one-line corollary: a set is a
   Zermelo numeral iff its transitive closure is a chain. **The quantitative form is the contribution; the mathematics
   is folklore.**
3. **Infrastructure.** `ZFSet.setCard` (totalised cardinality) is an engineering device, not a theorem.

Nothing here is a new theorem for a set theorist. `VON-C-000091`/`000097`/`000098` should be read as
"formalized: the Zermelo numerals are the tree-shaped sets", not as a discovery.

## 4. The consequence that matters

The programme spent several iterations reinventing a bridge that has a monograph. The correct response is not
embarrassment but §14's instruction: **use the existing mathematics to go further than it.** Three concrete
opportunities, now registered:

* : obtain the Omodeo–Policriti chapter structure and take one of *their* open questions into Lean — the
  "undirected structure" of a set and the claw-free ↔ transitive-set correspondence are the obvious candidates, and the
  library already has transitivity, closure and trees.
* : Kirby's digraph parameters (path multiplicity, out-degree sums) are invariants Von has not built; `setCard`
  makes them cheap now.
* is closed by this note; the *papers* `VON-P-001`, `VON-P-005` and `VON-P-009` must now cite the 2017 monograph,
  because each of them treats the sets–graphs bridge as if it originated here.

## 5. Method note

The check took three searches and five minutes. It had been registered for **forty iterations** and not run, while ten
conjecture records were written as if the novelty question were open. The lesson is not "search earlier" — it is that a
*registered* literature check that is not executed silently converts every downstream claim into an unverified one. In
this programme, -style tasks must be executed **before** the paper, not after.
