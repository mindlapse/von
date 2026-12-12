# VON-L-004 — novelty audit of the `E`-programme: the arc count is a studied invariant

**Date:** 2026-12-10. **Status:** executed — this is the literature work registered as / / and never
previously performed.

## What was searched

Search terms: membership graph / set graph extremal edges; "extensional acyclic digraph" counting by arcs; Zermelo vs von
Neumann numerals as membership graphs; Omodeo–Policriti–Tomescu. Four engine queries plus two full-text extractions
(Springer chapter abstract, Tomescu's thesis PDF).

## What was found — and it matters

1. **The vocabulary is published.** A. I. Tomescu, *Sets as Graphs*, PhD thesis, Udine 2011 — chapter 2 is
   "Combinatorial Enumeration of Sets", whose §2.1.2 is **"Counting weakly extensional acyclic digraphs by sources, vertices
   of maximum rank, or *arcs*"**. My `E(x)` is exactly the **arc count of the extensional acyclic digraph** of `x`, and
   counting HF sets by that parameter is a 2011 thesis chapter.
2. **There is a five-paper series.** *Set graphs. I. Hereditarily finite sets and extensional acyclic orientations*,
   Discrete Appl. Math. (2011), doi:10.1016/j.dam.2011.11.027; *II. Complexity of set graph recognition*, Theoret. Comput.
   Sci. (2014), doi:10.1016/j.tcs.2014.06.017; *V. On representing graphs as membership digraphs* — the study of membership
   digraphs is a programme, not an observation.
3. **Set graphs are characterised structurally.** E. G. Omodeo, A. Policriti, A. I. Tomescu, *On Sets and Graphs*
   (Springer 2017), ch. 4 "The Undirected Structure Underlying Sets": every graph with a Hamiltonian path is a set graph,
   claw-free graphs form the largest hereditary class all of whose connected members are set graphs, recognition is
   NP-complete. So the *undirected* extremal structure of membership graphs is already a characterised class.
4. **Enumeration by size parameters exists**: G. Audrito, A. I. Tomescu, S. Wagner, *Enumeration of the adjunctive hierarchy
   of hereditarily finite sets*, J. Log. Comput. 25 (2015), arXiv:1309.2512 — counts sets in a hierarchy by parameters
   including arcs.

## What this does to the programme's claims

* `E` is **not a new invariant**; it is the arc count of the standard membership digraph, and it has been counted by
  parameter before. My `P-010` §2 ("`E` is a total popcount") is a change of coordinates on a known quantity.
* The squeeze `width − 1 ≤ E ≤ C(width,2)` is the **trivially true** statement that the comparability graph of a poset has
  between `n−1` and `C(n,2)` edges; `P-010` §3 should say so. It is not in doubt, and it is not new.
* The characterisation "extremes are the two numerals" was already recorded as folklore in `VON-L-003`; this audit upgrades
  that from "folklore in a book I cited" to "folklore in a programme with five papers and a thesis chapter on exactly this
  parameter".
* The deficit decompositions (`#incomparable = 2(C − E)`, the same-rank/cross-non-edge split) are **counts in the
  comparability graph**, expressible in that literature's language in one line each.

## What I could not check

The chapter and the paywalled series' bodies. I have titles, abstracts, the thesis table of contents, and the ch. 4 abstract;
I do **not** have the text of thesis §2.1.2, so I cannot say whether "only the numerals attain the extremes" appears there.
Two possibilities, and I cannot distinguish them from outside a paywall:

* the extremal characterisation is stated there (most likely — it is one line in comparability-graph language), in which
  case even `P-010` §7.1 claims nothing new;
* it is not stated, in which case the Lean formalisation is the only contribution.

**Therefore no novelty is claimed for any `E`-result.** The defensible contribution is formalisation: an audited axiom base
(`propext, Classical.choice, Quot.sound`), machine-checked two-sided characterisations, and reusable `Finset` infrastructure
Mathlib lacked.

## Consequence for `P-010`

§8 must cite Set Graphs I and the adjunctive-hierarchy enumeration; §2 must say `E` is the arc count; §3 must say the
inequalities follow from comparability-graph trivialities. That revision is the next editorial action, and it is a
*weakening* of the paper's framing, which is the correct direction.
