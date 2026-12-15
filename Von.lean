/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.HF
public import Von.Combinatorics.SigmaCard
public import Von.Combinatorics.DoubleCount
public import Von.Combinatorics.ChooseThree
public import Von.Combinatorics.TwoRow
public import Von.Combinatorics.Chain
public import Von.Combinatorics.InitialSegment
public import Von.Combinatorics.PowersetSum
public import Von.Combinatorics.LayerCake
public import Von.SetTheory.TransitiveClosure
public import Von.SetTheory.EdgeCountCode
public import Von.SetTheory.VNumCharacterisation
public import Von.SetTheory.EncInclusion
public import Von.SetTheory.BuildFromRelation
public import Von.SetTheory.CanonicalGraph
public import Von.SetTheory.Membership
public import Von.GraphTheory.Chain
public import Von.SetTheory.Ackermann
public import Von.SetTheory.TreeRebuild
public import Von.SetTheory.ZFFinite
public import Von.SetTheory.ListsBridge
public import Von.SetTheory.RankTower
public import Von.SetTheory.ClosureOperator
public import Von.LinearAlgebra.NilpotencyCode
public import Von.SetTheory.FunctionSpace
public import Von.Relations.Composition
public import Von.Relations.WalkInterval
public import Von.LinearAlgebra.WalkMatrix
public import Von.LinearAlgebra.ChainMatrix
public import Von.LinearAlgebra.MembershipMatrix
public import Von.LinearAlgebra.Functorial
public import Von.LinearAlgebra.MatrixEdgeCount
public import Von.LinearAlgebra.MatrixCast
public import Von.GraphTheory.KidsMatrix
public import Von.GraphTheory.Digraph
public import Von.SetTheory.TowerMember
public import Von.SetTheory.EvenCard
public import Von.LinearAlgebra.ZeroOneLemma
public import Von.SetTheory.NumeralLattice
public import Von.SetTheory.NumeralContrast
public import Von.Relations.Bipartite
public import Von.LinearAlgebra.IntRatKernel
public import Von.GraphTheory.LocallyFiniteHeight
public import Von.GraphTheory.InternedTree
public import Von.GraphTheory.HeightMono
public import Von.GraphTheory.ChainFibre
public import Von.GraphTheory.ChainFibreEdge
public import Von.GraphTheory.NumeralFibre
public import Von.GraphTheory.CodeSetBridge
public import Von.GraphTheory.EdgeCountTransport
public import Von.GraphTheory.SqueezeCode
public import Von.GraphTheory.ProfileBound
public import Von.GraphTheory.ChainLadder
public import Von.GraphTheory.CodeLevel
public import Von.GraphTheory.ProfileBoundConverse
public import Von.GraphTheory.ProfileSlack
public import Von.GraphTheory.ProfileStrict
public import Von.GraphTheory.HeightRank
public import Von.GraphTheory.DefectTransport
public import Von.GraphTheory.SetSideDefect
public import Von.GraphTheory.LevelFamily
public import Von.Combinatorics.LevelGap
public import Von.GraphTheory.LevelChain
public import Von.GraphTheory.LevelFull
public import Von.GraphTheory.LevelEdge
public import Von.GraphTheory.LevelDeficit
public import Von.GraphTheory.DefectFloor
public import Von.Combinatorics.CrossPairsOnCodes

/-!
# Von

`Von` is a library of representation bridges: formally verified translations between set theory,
graph theory, arithmetic, relations, matrices and linear algebra, together with the theorems that
make information transfer between those representations cheap.

## Set theory (`Von/SetTheory`)

* `Von.SetTheory.HF` — hereditarily finite material sets inside Mathlib's `ZFSet`: the class
  `ZFSet.HF`, its closure properties, the von Neumann numerals `ZFSet.nat`, and the rank theory
  (`ZFSet.rank_nat`, `ZFSet.memChain_iff`: rank is the length of the longest membership chain).
* `Von.SetTheory.TransitiveClosure` — `ZFSet.Reach` and the canonical transitive closure `ZFSet.tc`,
  independent of the witness of hereditarily finiteness, with `rank_le_of_mem_tc`.
* `Von.SetTheory.CanonicalGraph` — the membership graph on the canonical vertex set `tc x`, with
  `memChain_height`, `height_le_rank` and `sup_height_le`.
* `Von.SetTheory.Membership` also carries `Von.Accessible`, `Von.hf_collapse`,
  `Von.collapse_mem_tc`, `Von.exists_collapse_eq` and the rooted-isomorphism theorem
  `Von.rootedIso_iff_collapse_eq`.
* `Von.SetTheory.Membership` — the Mostowski collapse of a finite extensional well founded
  directed graph to a material set, its injectivity, and the round trip
  `collapse (memGraph x) = x` for hereditarily finite `x`.

## Graph theory (`Von/GraphTheory`)

* `Von.GraphTheory.Digraph` — predecessor sets, extensionality, and the vertex height (the length
  of the longest edge chain ending at a vertex), shared by the set-theoretic and linear-algebraic
  bridges.
* `Von.GraphTheory.Chain` — chains in a strict order have distinct vertices
  (`injOn_of_chain`), so a chain of length `n` needs `n + 1` vertices
  (`chain_length_le_card`).

## Linear algebra (`Von/LinearAlgebra`)

* `Von.LinearAlgebra.WalkMatrix` — matrix powers count directed walks
  (`pow_adjMatrix_eq_walkCount`), a walk cannot end above its own height
  (`walkCount_eq_zero_of_height_lt`), and consequently the `0/1` adjacency matrix of a well founded
  relation is nilpotent with exponent `max height + 1` (`pow_adjMatrix_eq_zero`).  For a strict
  order on a finite type this needs no well-foundedness hypothesis
  (`pow_adjMatrix_eq_zero_of_isStrictOrder`).
* `Von.LinearAlgebra.MembershipMatrix` — the bridge: the `0/1` membership matrix of a hereditarily
  finite set is nilpotent (`memMatrix_pow_eq_zero`), with the diagonal vanishing
  (`memMatrix_apply_self`).  This composes the set-theoretic and linear-algebraic correspondences
  rather than adding new set or matrix theory.  On the canonical vertex set the exponent drops to
  `k + 1` for any `k` with `rank x ≤ k` (`memMatrixTC_pow_eq_zero`).

## Relations (`Von/Relations`)

* `Von.Relations.Bipartite` — a relation between finite types as a bipartite graph: `edgeFinset`,
  `leftDeg`/`rightDeg`, double counting (`sum_leftDeg_eq_sum_rightDeg`), the degree dictionary for
  functional/injective/surjective relations, and `card_eq_of_bijective` (`#α = #β` for a bijective
  relation) obtained by transporting the double-counting identity.

## Design note

The public library never imports the research workspace (`VonResearch`).  See
`Documentation/Architecture.md` for the layering rules.
-/
