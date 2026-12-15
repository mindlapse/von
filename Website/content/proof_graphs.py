"""Per-proof diagrams, keyed by theorem page name.

A page's walkthrough gets one interactive graph whose vertices highlight as the reader moves
through the numbered steps.  These live here rather than in each theorem dict so that the
diagram can be added or corrected without touching the prose: `steps[i].hl` names the vertices
that step 3 of the walkthrough is about, and the stepper in `assets/diagrams.js` keeps the two in
sync (clicking a step jumps the diagram).

Ordering convention: `rank` is only used for vertical placement, so give a vertex a small rank
when it should sit low.  Edges are `[child, parent]`, drawn from the lower node to the higher one.
"""

PROOF_GRAPHS = {
    # ---------------------------------------------------------------- codes
    "enc_injective": {
        "nodes": [{"id": "x", "label": "x", "rank": 2},
                  {"id": "y", "label": "y", "rank": 2},
                  {"id": "a", "label": "a", "rank": 1},
                  {"id": "b", "label": "b", "rank": 1},
                  {"id": "e", "label": "∅", "rank": 0}],
        "edges": [["a", "x"], ["b", "x"], ["e", "a"], ["e", "b"], ["a", "y"]],
        "steps": [
            {"hl": ["a", "e"], "cap": "A member's code is a bit of the parent's code — so it is strictly smaller."},
            {"hl": ["a", "b"], "cap": "The set bits of A x are exactly the codes of x's members."},
            {"hl": ["x", "y"], "cap": "Assume A x = A y and induct on that number: the hypothesis is available on every member."},
            {"hl": ["a", "b", "e"], "cap": "A bit of A x that is also a bit of A y is a member of both — matched up by the hypothesis."},
            {"hl": ["x", "y", "a", "b", "e"], "cap": "Both inclusions hold, so x = y by extensionality."},
        ],
    },
    "enc_reflects_iff_isOrdinal": {
        "nodes": [{"id": "u", "label": "u", "rank": 2}, {"id": "v", "label": "v", "rank": 2},
                  {"id": "w", "label": "w", "rank": 1}],
        "edges": [["w", "u"], ["w", "v"]],
        "steps": [
            {"hl": ["v"], "cap": "For an ordinal every vertex is an ordinal, hence a numeral."},
            {"hl": ["u", "v"], "cap": "On numerals, A u ≤ A v and u ⊆ v both reduce to comparing the indices."},
            {"hl": ["u", "v", "w"], "cap": "Reflection makes any two vertices comparable by inclusion: a ⊆-chain."},
            {"hl": ["w"], "cap": "A ⊆-chain closure forces v = (rank v).toZFSet — ordinality and numeralhood at once."},
        ],
    },

    # ---------------------------------------------------------------- sets and depth
    "memChain_iff": {
        "nodes": [{"id": "x", "label": "x", "rank": 3}, {"id": "y", "label": "y", "rank": 2},
                  {"id": "z", "label": "z", "rank": 1}, {"id": "e", "label": "∅", "rank": 0}],
        "edges": [["y", "x"], ["z", "y"], ["e", "z"]],
        "steps": [
            {"hl": ["y", "x"], "cap": "A chain of length n+1 starts inside a member y with a chain of length n."},
            {"hl": ["x", "y"], "cap": "And rank y < rank x, so n + 1 ≤ rank x."},
            {"hl": ["x", "y", "z"], "cap": "Conversely a member of maximal rank exists (finiteness), giving the chain back."},
        ],
    },
    "height_eq_rank": {
        "nodes": [{"id": "x", "label": "x", "rank": 3}, {"id": "m", "label": "max member", "rank": 2},
                  {"id": "z", "label": "∅", "rank": 0}],
        "edges": [["m", "x"], ["z", "m"]],
        "steps": [
            {"hl": ["m", "x"], "cap": "Every predecessor has smaller rank, so height ≤ rank by induction."},
            {"hl": ["m"], "cap": "The member of maximal rank has rank exactly rank x − 1: the supremum is attained."},
            {"hl": ["x", "m"], "cap": "So the height is one more — equal to rank x."},
        ],
    },
    "mem_collapse": {
        "nodes": [{"id": "a", "label": "a", "rank": 2}, {"id": "c", "label": "c", "rank": 1},
                  {"id": "z", "label": "z", "rank": 0}],
        "edges": [["c", "a"], ["z", "c"]],
        "steps": [
            {"hl": ["z"], "cap": "z has no predecessors, so it collapses to ∅."},
            {"hl": ["c", "z"], "cap": "c collapses to the set of its predecessors' collapses."},
            {"hl": ["a", "c"], "cap": "Membership in collapse a is exactly: c → a and collapse c = y."},
        ],
    },
    "relComp_invertible_iff_bijective": {
        "nodes": [{"id": "s1", "label": "s₁", "rank": 1}, {"id": "s2", "label": "s₂", "rank": 1},
                  {"id": "t1", "label": "t₁", "rank": 0}, {"id": "t2", "label": "t₂", "rank": 0}],
        "edges": [["s1", "t1"], ["s2", "t2"]],
        "steps": [
            {"hl": ["s1", "t1"], "cap": "f: a function graph, one arrow out of each s."},
            {"hl": ["t1", "s1"], "cap": "An inverse g sends each t back — composition gives the diagonal."},
            {"hl": ["s1", "s2", "t1", "t2"], "cap": "Both composites equal the diagonals, so f is injective and surjective."},
            {"hl": ["s1", "s2", "t1", "t2"], "cap": "Conversely a bijection's inverse graph is the required g."},
        ],
    },

    # ---------------------------------------------------------------- graphs and edges
    "edgeCount_eq_iff_exists_chain": {
        "nodes": [{"id": "x", "label": "x", "rank": 3}, {"id": "a", "label": "a", "rank": 2},
                  {"id": "b", "label": "b", "rank": 1}, {"id": "e", "label": "∅", "rank": 0}],
        "edges": [["a", "x"], ["b", "a"], ["e", "b"]],
        "steps": [
            {"hl": ["x", "a", "b", "e"], "cap": "E = Σ|v| and E = width − 1: at most one vertex may contribute nothing."},
            {"hl": ["e"], "cap": "That vertex is ∅ — the only set with no members."},
            {"hl": ["x", "a", "b"], "cap": "So every other vertex has exactly one member: the picture cannot branch."},
            {"hl": ["x", "a", "b", "e"], "cap": "Following the unique member from the root gives the stack, i.e. chain r."},
        ],
    },
    "edgeCount_mono": {
        "nodes": [{"id": "S", "label": "S", "rank": 0}, {"id": "T", "label": "T", "rank": 1},
                  {"id": "v", "label": "v ∈ tc S", "rank": 2}],
        "edges": [["S", "T"], ["v", "S"]],
        "steps": [
            {"hl": ["S", "T"], "cap": "S ⊆ T, so the first step of any chain from S already lands in T."},
            {"hl": ["v", "S"], "cap": "Hence tc S ∖ {S} ⊆ tc T ∖ {T} — and T is not in tc S, by rank."},
            {"hl": ["S", "T", "v"], "cap": "Summing |v| over the nested closures gives E(S) ≤ E(T)."},
        ],
    },
    "even_card_crossNonEdges": {
        "nodes": [{"id": "lo", "label": "lo", "rank": 0}, {"id": "hi", "label": "hi", "rank": 1}],
        "edges": [],
        "steps": [
            {"hl": ["lo", "hi"], "cap": "A cross-level pair (lo, hi) with no arrow."},
            {"hl": ["hi", "lo"], "cap": "Swapping gives another such pair — the symmetry preserves the set."},
            {"hl": ["lo", "hi"], "cap": "No pair is its own swap (that needs rank lo < rank lo), so the pairs come in twos."},
        ],
    },

    # ---------------------------------------------------------------- matrix
    "pow_adjMatrix_eq_walkCount": {
        "nodes": [{"id": "i", "label": "i", "rank": 2}, {"id": "k", "label": "k", "rank": 1},
                  {"id": "j", "label": "j", "rank": 0}],
        "edges": [["k", "i"], ["j", "k"]],
        "steps": [
            {"hl": ["i"], "cap": "A^0 is the identity: a walk of length 0 stays put."},
            {"hl": ["k", "i"], "cap": "(A^(n+1))_ij = Σ_k (A^n)_ik · A_kj — extend every walk by one edge."},
            {"hl": ["i", "k", "j"], "cap": "Each edge lowers height, so a walk of length n forces height j ≥ n; beyond it the matrix is zero."},
        ],
    },
    "chain_le_rank": {
        "nodes": [{"id": "a0", "label": "a₀", "rank": 0}, {"id": "a1", "label": "a₁", "rank": 1},
                  {"id": "a2", "label": "a₂", "rank": 2}],
        "edges": [["a0", "a1"], ["a1", "a2"]],
        "steps": [
            {"hl": ["a0", "a1"], "cap": "Rows and columns taken along the chain."},
            {"hl": ["a0", "a1", "a2"], "cap": "Below the diagonal every entry says aᵢ ∈ aⱼ with i > j — impossible."},
            {"hl": ["a1", "a2"], "cap": "Above it are the chain's own memberships: 1s, so the determinant is 1."},
        ],
    },
    "rank_memMatrixTC_le": {
        "nodes": [{"id": "x", "label": "x", "rank": 2}, {"id": "v", "label": "v", "rank": 1},
                  {"id": "e", "label": "∅", "rank": 0}],
        "edges": [["v", "x"], ["e", "v"]],
        "steps": [
            {"hl": ["x"], "cap": "Row x asks whether anything contains x."},
            {"hl": ["v", "e"], "cap": "Nothing in the closure does: every vertex has rank ≤ rank x."},
            {"hl": ["x", "v", "e"], "cap": "A zero row costs one dimension, so rank A ≤ width − 1."},
        ],
    },
    "charpoly_eq_of_iso": {
        "nodes": [{"id": "u", "label": "u", "rank": 2}, {"id": "v", "label": "v", "rank": 2},
                  {"id": "eu", "label": "e u", "rank": 1}, {"id": "ev", "label": "e v", "rank": 1}],
        "edges": [["u", "v"], ["eu", "ev"]],
        "steps": [
            {"hl": ["u", "v", "eu", "ev"], "cap": "A bijection e of closures, preserving membership."},
            {"hl": ["eu", "ev"], "cap": "The membership matrix of y is the reindexed matrix of x — entry by entry."},
            {"hl": ["u", "v"], "cap": "Reindexing does not change charpoly: the determinant is permutation-invariant."},
        ],
    },
    "card_level_le_finrank_ker": {
        "nodes": [{"id": "r", "label": "level r", "rank": 2}, {"id": "lo", "label": "levels < r", "rank": 1},
                  {"id": "hi", "label": "levels > r", "rank": 0}],
        "edges": [["lo", "r"], ["r", "hi"]],
        "steps": [
            {"hl": ["r", "lo"], "cap": "A vertex at level r has members only at levels below r."},
            {"hl": ["r"], "cap": "So its row constrains nothing about weights on level r itself."},
            {"hl": ["r", "lo"], "cap": "Every vector supported on level r is in the kernel: nullity ≥ |level r|."},
        ],
    },
    "card_incomparable_eq": {
        "nodes": [{"id": "u", "label": "u", "rank": 1}, {"id": "v", "label": "v", "rank": 1},
                  {"id": "w", "label": "w", "rank": 0}],
        "edges": [["w", "u"]],
        "steps": [
            {"hl": ["u", "v"], "cap": "u and v are equal — the diagonal, of size width."},
            {"hl": ["w", "u"], "cap": "w ∈ u is a membership pair; its transpose is another."},
            {"hl": ["v", "w"], "cap": "v and w are related neither way: an incomparable pair."},
            {"hl": ["u", "v", "w"], "cap": "Four classes fill the square: width² = #incomparable + 2E + width."},
        ],
    },

    # ---------------------------------------------------------------- counting
    "card_hfRankLt": {
        "nodes": [{"id": "x", "label": "x", "rank": 0}, {"id": "n", "label": "A x", "rank": 1},
                  {"id": "F", "label": "Fin (T r)", "rank": 2}],
        "edges": [["x", "n"], ["n", "F"]],
        "steps": [
            {"hl": ["x", "n"], "cap": "A set of rank < r has a code < T r, and every number below T r decodes to one."},
            {"hl": ["n", "F"], "cap": "So codes give a bijection onto Fin (T r) — no counting argument needed."},
            {"hl": ["x", "n", "F"], "cap": "Cardinality of Fin (T r) is T r, giving the count; differences give level sizes."},
        ],
    },
    "card_elems_funs": {
        "nodes": [{"id": "S", "label": "S", "rank": 1}, {"id": "T", "label": "T", "rank": 1},
                  {"id": "f", "label": "funs S T", "rank": 2}],
        "edges": [["S", "f"], ["T", "f"]],
        "steps": [
            {"hl": ["f", "S", "T"], "cap": "Function graphs from S to T are the objects to count."},
            {"hl": ["S", "T"], "cap": "funsEquivFun identifies them with functions elems S → elems T."},
            {"hl": ["f"], "cap": "A function type has card T ^ card S elements: one choice of output per input."},
            {"hl": ["f", "T"], "cap": "Replacing card by popcount gives the same row in the code's currency."},
        ],
    },
    "sum_leftDeg_eq_sum_rightDeg": {
        "nodes": [{"id": "a", "label": "a", "rank": 1}, {"id": "b1", "label": "b₁", "rank": 0},
                  {"id": "b2", "label": "b₂", "rank": 0}],
        "edges": [["a", "b1"], ["a", "b2"]],
        "steps": [
            {"hl": ["a"], "cap": "Summing out-degrees groups the edge set by its left endpoint."},
            {"hl": ["b1", "b2"], "cap": "Summing in-degrees groups the same set by its right endpoint."},
            {"hl": ["a", "b1", "b2"], "cap": "Both equal #edges, so the two sums agree."},
        ],
    },

    # ---------------------------------------------------------------- trees and patterns
    "code_kids": {
        "nodes": [{"id": "t", "label": "t = 5", "rank": 1}, {"id": "c0", "label": "0", "rank": 0},
                  {"id": "c2", "label": "2", "rank": 0}],
        "edges": [["c0", "t"], ["c2", "t"]],
        "steps": [
            {"hl": ["t"], "cap": "5 = 0b101: its children are the set bits, at positions 0 and 2."},
            {"hl": ["c0", "c2"], "cap": "kids 5 = {0, 2}, and each child is itself a code."},
            {"hl": ["t", "c0", "c2"], "cap": "Re-coding {0, 2} gives 2⁰ + 2² = 5 — the round trip."},
        ],
    },
    "exists_minor_realisation": {
        "nodes": [{"id": "r1", "label": "r₁", "rank": 2}, {"id": "r2", "label": "r₂", "rank": 2},
                  {"id": "c1", "label": "c₁", "rank": 1}, {"id": "root", "label": "root", "rank": 3}],
        "edges": [["r1", "c1"], ["r2", "c1"], ["c1", "root"]],
        "steps": [
            {"hl": ["c1"], "cap": "Column j is the bitset of rows where the pattern has a 1."},
            {"hl": ["r1", "r2"], "cap": "Rows are distinct fresh labels, so the row family is injective."},
            {"hl": ["root", "c1"], "cap": "One root whose children are the columns puts everything in a closure."},
            {"hl": ["r1", "r2", "c1"], "cap": "k distinct rows force at least k nodes — the floor of the cost bracket."},
        ],
    },
    "exists_minor_realisation_cost": {
        "nodes": [{"id": "r1", "label": "r₁", "rank": 2}, {"id": "r2", "label": "r₂", "rank": 2},
                  {"id": "c1", "label": "c₁", "rank": 1}, {"id": "c2", "label": "c₂", "rank": 1},
                  {"id": "root", "label": "root", "rank": 3}],
        "edges": [["r1", "c1"], ["r2", "c1"], ["r2", "c2"], ["c1", "root"], ["c2", "root"]],
        "steps": [
            {"hl": ["r1", "r2"], "cap": "k row nodes."},
            {"hl": ["c1", "c2"], "cap": "k column nodes, each a bitset of its row of the pattern."},
            {"hl": ["root", "c1", "c2"], "cap": "Plus one root: 2k + 1 nodes, and the node set is closed under kids."},
            {"hl": ["r1", "r2", "c1", "c2"], "cap": "Fewer than k is impossible: k distinct rows need k nodes."},
        ],
    },
    "vNum_union": {
        "nodes": [{"id": "m", "label": "vNum m", "rank": 1}, {"id": "n", "label": "vNum n", "rank": 2},
                  {"id": "u", "label": "union", "rank": 3}],
        "edges": [["m", "n"], ["n", "u"], ["m", "u"]],
        "steps": [
            {"hl": ["m", "n"], "cap": "m ≤ n means vNum m ⊆ vNum n, because numerals are nested."},
            {"hl": ["u", "n"], "cap": "So the union is the larger numeral: vNum (max m n)."},
            {"hl": ["u", "m"], "cap": "The intersection is the smaller: vNum (min m n)."},
            {"hl": ["m", "n", "u"], "cap": "Difference is not a numeral: it is an interval with no bottom."},
        ],
    },
    "det_eq_zero_of_acyclic": {
        "nodes": [{"id": "p", "label": "1", "rank": 0}, {"id": "q", "label": "2", "rank": 1},
                  {"id": "r", "label": "3", "rank": 2}],
        "edges": [["p", "q"], ["q", "r"]],
        "steps": [
            {"hl": ["p", "q"], "cap": "Nonzero entries only go up in rank: (1,2) is allowed."},
            {"hl": ["q", "r"], "cap": "And (2,3) is allowed. The support is triangular."},
            {"hl": ["r", "p"], "cap": "But (3,1) is not — that would need rank 3 < rank 1."},
            {"hl": ["p", "q", "r"], "cap": "Every permutation cycle must come back down, so every determinant term is zero."},
        ],
    },
}
