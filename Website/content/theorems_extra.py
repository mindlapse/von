"""Theorem pages, second batch: trees and codes, minors, acyclic determinants,
bipartite degree counting, the exponential row, and the isomorphism ↔ bijection bridge."""

THEOREMS = [
    {
        "name": "code_kids",
        "decl": "Von.code_kids",
        "title": "A tree is recoverable from one number",
        "nav": "Tree from a number",
        "theme": "matrices",
        "kicker": "Theorem · a round trip",
        "says": "Re-coding the children of a coded tree gives back the tree: `code (kids t) = t`. Together with "
                "`kids (code s) = s`, codes and finite sets of labels are interchangeable.",
        "concepts": ["tree", "binary", "ackermann-code"],
        "uses": ["kids", "code", "code_injective", "kids_code", "kids_wf"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "5", "label": "5", "rank": 1}, {"id": "0", "label": "0", "rank": 0},
                      {"id": "2", "label": "2", "rank": 0}],
            "edges": [["0", "5"], ["2", "5"]],
            "steps": [
                {"hl": ["5"], "cap": "A node coded 5 = 0b101: its children are the set bits, at positions 0 and 2."},
                {"hl": ["0", "2"], "cap": "kids 5 = {0, 2} — and each child is itself a code, recursively."},
                {"hl": ["0", "2", "5"], "cap": "Re-coding {0, 2} gives 2⁰ + 2² = 5, the number we started from."},
            ],
            "caption": "One number, and the whole children-set is inside it. The two round trips are `code_kids` and "
                       "`kids_code`.",
        },
        "body": [
            "p: This looks like a triviality and is the load-bearing definition of the [[c:tree|interned-tree]] layer. "
            "A node is a label; a set of nodes is a bitset; so a finite tree can be an `ℕ` and nothing is lost:",
            "f: Von.code_kids :  code (kids t) = t          Von.kids_code :  kids (code s) = s",
            "p: Two consequences make the layer usable, and both are about *recursion terminating by arithmetic* rather "
            "than by a finiteness hypothesis:",
            "list: **Children have smaller codes.** A child's code is a bit position of the parent's, and a bit "
            "position is strictly below the number, so `kids` is well-founded — `Von.kids_wf`. Every recursive "
            "definition on trees then compiles without a `termination_by` argument. | "
            "**The subtree set is finite.** Descendant codes are bounded by the enclosing code "
            "(`Von.subtree_le`), so `closure t` is a filtered initial segment: a `Finset`, no predicate needed.",
            "h: Why the library needs a code at all",
            "p: Because it wants to *count* trees and compare their sizes. A question like \"how few nodes host this "
            "pattern?\" is a question about `closure t`'s cardinality, and cardinality needs a set of things with "
            "decidable equality — which a `Finset ℕ` provides and an inductive tree type does not, without work.",
        ],
        "read": [
            "p: `code_kids (t : ℕ) : code (kids t) = t`. The proof is one `simp` with the sum-of-powers identity "
            "`Finset.sum_toFinset_bitIndices_two_pow`, which is the statement that a number is the sum of `2^i` over "
            "its own set bits.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Unfold both definitions",
                    "b": [
                        "p: `kids t` is the finset of bit positions of `t`; `code s` is `Σ_{i ∈ s} 2^i`. So the "
                        "left-hand side is `Σ_{i ∈ bitIndices t} 2^i`.",
                    ],
                },
                {
                    "t": "A number is the sum of its own bits",
                    "b": [
                        "p: That sum is `t`, by the binary expansion identity — the same fact the "
                        "[[c:ackermann-code|Ackermann code]] rests on, at the level of a single number rather than a "
                        "set of sets.",
                        "f: Σ_{i ∈ (t).bitIndices} 2^i = t",
                    ],
                },
                {
                    "t": "Injectivity gives the other direction",
                    "b": [
                        "p: `Von.code_injective` says distinct finsets have distinct codes (again: unique binary "
                        "expansion). Applying it to `code_kids` at `code s` gives `kids (code s) = s` — so the pair "
                        "is a genuine bijection between `Finset ℕ` and `ℕ`.",
                        "note: Note the analogy with the main encoding and the difference. `Von.enc` codes a *set of "
                        "sets*, so its recursion needs the whole tower of nesting; `Von.code` codes a *set of "
                        "numbers*, so its recursion is one bitset. The library keeps them in separate modules for "
                        "exactly that reason, and reuses the pattern rather than the mechanism.",
                    ],
                },
            ],
            "end": [
                "p: **What this buys.** `Von.closure` is the subtree set; `Von.height_code` is the tree height as a "
                "recursion on codes; and every cost result about hosting a 0/1 pattern is stated in these terms. "
                "Without this page's round trip, none of those could be stated without carrying a node type around.",
            ],
        },
        "paper": "VON-P-017",
    },
    {
        "name": "exists_minor_realisation",
        "decl": "Von.exists_minor_realisation",
        "title": "Every 0/1 pattern is a membership pattern",
        "nav": "Every pattern realisable",
        "theme": "matrices",
        "kicker": "Theorem · nothing is ruled out",
        "says": "For any `k` and any `k × k` 0/1 matrix, there are `k` distinct row nodes and `k` distinct column nodes in one "
                "tree with `f i ∈ kids (g j)` exactly when the entry is 1.",
        "concepts": ["minor", "tree", "matrix", "function"],
        "uses": ["kids", "nodeSet", "exists_minor_realisation_cost", "kids_nodeSet_subset", "card_le_card_closure"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "r0", "label": "r₀", "rank": 2}, {"id": "r1", "label": "r₁", "rank": 2},
                      {"id": "c0", "label": "c₀", "rank": 3}, {"id": "c1", "label": "c₁", "rank": 3},
                      {"id": "root", "label": "tree", "rank": 4}],
            "edges": [["r0", "c0"], ["r1", "c0"], ["r1", "c1"], ["c0", "root"], ["c1", "root"]],
            "steps": [
                {"hl": ["r0", "r1"], "cap": "Row nodes: two distinct codes."},
                {"hl": ["c0"], "cap": "Column c₀ has r₀ and r₁ as members — its row of the pattern is 1,1."},
                {"hl": ["c1"], "cap": "Column c₁ has only r₁ — its row is 0,1. The pattern is now spelled out."},
                {"hl": ["root", "c0", "c1"], "cap": "One root contains both columns, so the pattern lives inside a single closure."},
            ],
            "caption": "Rows, columns, root. Any 0/1 table whatsoever can be spelled this way — the question is only "
                       "how many nodes it costs.",
        },
        "why": [
            "p: This is the *positivity* half of the representation-cost story, and it is what stops that story from "
            "being vacuous. Determinant facts about membership matrices would be uninteresting if only special "
            "patterns occurred; the theorem says **every** pattern occurs. So any bound on `|det|` of a membership "
            "minor is a bound on all 0/1 matrices of that size, and any pattern that is expensive to host is a real "
            "constraint on the representation.",
            "f: ∀ k A, ∃ f g, Injective f ∧ Injective g ∧ (f i ∈ kids (g j) ↔ A i j = true)",
            "p: The companion is the cost bracket `k ≤ m(A) ≤ 2k + 1` "
            "([[t:exists_minor_realisation_cost|its own page]]): this theorem says a realisation exists, that one says "
            "how big it has to be.",
        ],
        "read": [
            "p: Both `f` (rows) and `g` (columns) are injective, so the `k` rows are genuinely distinct sets and so "
            "are the `k` columns — otherwise \"the pattern\" would not be well defined. Membership is read in `kids`, "
            "i.e. inside a single tree, which is what makes it a closure rather than a loose family.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Read each column as a bitset",
                    "b": [
                        "p: Column `j` is the set of rows `i` with `A i j = true`. Code that set as a number: "
                        "`g j = Σ_{i : A i j} 2^i`. Then `kids (g j)` is exactly that set of row labels, by this "
                        "page's own round trip.",
                    ],
                },
                {
                    "t": "Read each row as a label",
                    "b": [
                        "p: Rows need to be *nodes*, and distinct. Take `f i` to be a fresh label not used as a "
                        "column — e.g. a large power of two shifted past all the column codes. Distinctness is then "
                        "immediate, and `f i ∈ kids (g j)` holds exactly when bit `f i` is set in `g j`, which is "
                        "exactly `A i j`.",
                        "note: The interesting content is not the construction but the *closure* requirement: the "
                        "labels must all sit inside one tree, so the root has to be a node whose children include "
                        "every column. That is the next step.",
                    ],
                },
                {
                    "t": "Bind them into one closure",
                    "b": [
                        "p: Let the root's children be the column codes. Then every row label occurs below a column "
                        "(`kids (g j)`), and every column occurs below the root, so every node is in the closure of "
                        "the root — `Von.kids_nodeSet_subset` is the verification that the node set is closed under "
                        "`kids`, which is what `closure` requires.",
                    ],
                },
                {
                    "t": "The floor, and why it is not an accident",
                    "b": [
                        "p: `Von.card_le_card_closure` gives `m(A) ≥ k`: `k` distinct rows inside a closure force the "
                        "closure to have at least `k` nodes. So the theorem's `k` rows and `k` columns is already "
                        "within a factor of two of optimal, which is why the bracket closes at `2k + 1` rather than "
                        "at something growing faster.",
                    ],
                },
            ],
            "end": [
                "p: **The consequence for determinants.** `VON-P-017` uses this to bound `|det|` over `k × k` minors "
                "of a closure's membership matrix by the best bound available for arbitrary 0/1 matrices — the "
                "`k × k` Hadamard bound `k^(k/2)`. So no pattern is excluded, and the interesting question becomes "
                "which patterns are *cheap*, not which are possible.",
            ],
        },
        "paper": "VON-P-017",
    },
    {
        "name": "det_eq_zero_of_acyclic",
        "decl": "Von.det_eq_zero_of_acyclic",
        "title": "An acyclic matrix has zero determinant",
        "nav": "Acyclic ⟹ det 0",
        "theme": "matrices",
        "kicker": "Theorem · one permutation argument",
        "says": "If the nonzero entries of a square matrix always increase a rank function, its determinant is zero: every "
                "term of the determinant expansion needs a cycle, and no cycle can strictly increase.",
        "concepts": ["matrix", "determinant", "digraph", "walk"],
        "uses": ["kidsMatrix_acyclic", "det_kidsMatrix_eq_zero", "det_memMatrixTC_eq_zero", "pow_adjMatrix_eq_zero"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "1", "label": "1", "rank": 1}, {"id": "2", "label": "2", "rank": 2},
                      {"id": "3", "label": "3", "rank": 3}],
            "edges": [["1", "2"], ["2", "3"]],
            "steps": [
                {"hl": ["1", "2"], "cap": "A nonzero entry (1,2): the rank increases."},
                {"hl": ["2", "3"], "cap": "Another (2,3). Fine — the matrix may be full of these."},
                {"hl": ["1", "3"], "cap": "What cannot exist is an entry (3,1): that would need rank 3 < rank 1, and the matrix must also be triangular in that direction."},
                {"hl": ["1", "2", "3"], "cap": "The diagonal is zero, and every permutation must include a diagonal-ish step. So every determinant term vanishes."},
            ],
            "caption": "Acyclic support: arrows only go up in rank. Any permutation of the columns must eventually come "
                       "back down, and there is no entry there.",
        },
        "why": [
            "p: The determinant is a signed sum over permutations, and each term is a product of entries — one from "
            "each row and each column. For the term to be nonzero, **every** factor must be nonzero, so along the "
            "permutation the rank must strictly increase at every step. But a permutation is a cycle: following it "
            "far enough returns to the start, and a strictly increasing function cannot return.",
            "f: det M = Σ_{σ} sign σ · ∏_i M i (σ i)  = 0",
            "p: The theorem is stated for a *general* matrix with a general rank function `r : ι → α` into any linear "
            "order, which is why it is reusable: any matrix whose support is acyclic in that sense has determinant "
            "zero. Three instances are given in the library, all of them set-theoretic:",
            "list: the interned-tree child matrix (`Von.det_kidsMatrix_eq_zero`, via `Von.kidsMatrix_acyclic`, whose "
            "rank function is the code itself, because children have smaller codes); | "
            "the membership matrix of a set (`Von.det_memMatrixTC_eq_zero`, rank = set rank); | "
            "and the permanent version, where the same argument works with all signs dropped "
            "(`Von.permanent_eq_zero_of_acyclic`).",
        ],
        "read": [
            "p: `det_eq_zero_of_acyclic (M : Matrix ι ι R) (r : ι → α) (hlt : ∀ i j, M i j ≠ 0 → r i < r j) : M.det = 0`. "
            "The hypothesis mentions no graph at all — \"acyclic\" is encoded as the existence of a strictly "
            "increasing rank function, which is exactly what an acyclic finite digraph has.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Expand the determinant",
                    "b": [
                        "p: `Matrix.det` is the sum over permutations of `sign σ` times the product down the "
                        "permutation. A sum of zeros is zero, so it suffices to show every term is zero.",
                        "f: det M = Σ_{σ : ι ≃ ι} sign σ · ∏_i M i (σ i)",
                    ],
                },
                {
                    "t": "A nonzero term would need a strictly increasing permutation",
                    "b": [
                        "p: If a term is nonzero then `M i (σ i) ≠ 0` for every `i`, so `r i < r (σ i)` for every `i`. "
                        "Composing these inequalities around the cycle of `σ` gives `r i < r i`, which is impossible "
                        "in a linear order.",
                    ],
                },
                {
                    "t": "Why 'acyclic' is the right name for the hypothesis",
                    "b": [
                        "p: A finite digraph is acyclic exactly when it admits a rank function increasing along "
                        "every edge — order the vertices by longest path length, or by any topological order. "
                        "Conversely an increasing rank function forbids a directed cycle. So `hlt` *is* acyclicity, "
                        "and the theorem is the linear-algebraic shadow of that fact.",
                        "p: This is the same shape as nilpotency: `Von.pow_adjMatrix_eq_zero` says an acyclic "
                        "adjacency matrix has a high power zero, and this says its determinant is zero. Both are "
                        "consequences of \"you cannot come back\", one by path length and one by permutation cycles.",
                    ],
                },
                {
                    "t": "What it is used for",
                    "b": [
                        "p: It removes determinants from several arguments at once: the membership matrix's "
                        "determinant is zero, so it is singular, so its kernel is nontrivial — which is the concrete "
                        "kernel vector that `VON-P-013` exhibits as `2e_∅ + e_{∅}`. The acyclic-determinant line also "
                        "produced the bound `|det| ≤ k − 1` for `k × k` minors of a closure, recorded in "
                        "`Research/Conjectures`.",
                    ],
                },
            ],
            "end": [
                "p: **A note on what is not claimed.** Total unimodularity of the membership matrix is *false*: the "
                "library records a `4 × 4` pattern with `|det| ≥ 2` (`VON-C-000345`–`000342`). Acyclicity gives "
                "zero, not boundedness, and the difference between those two statements is where that entire line of "
                "work lives.",
            ],
        },
        "paper": "VON-P-017, VON-P-013",
    },
    {
        "name": "sum_leftDeg_eq_sum_rightDeg",
        "decl": "Von.sum_leftDeg_eq_sum_rightDeg",
        "title": "Degrees balance: one edge, counted twice",
        "nav": "Degrees balance",
        "theme": "comb",
        "kicker": "Theorem · double counting, in its purest form",
        "says": "In the bipartite graph of a relation, the sum of the left degrees equals the sum of the right degrees — both "
                "count the same set of pairs.",
        "concepts": ["bipartite-graph", "double-counting", "cardinality", "function"],
        "uses": ["leftDeg", "rightDeg", "edgeFinset", "sum_card_filter_eq_card_filter_product",
                 "functional_iff_leftDeg", "injective_iff_rightDeg_le_one", "surjective_iff_rightDeg_pos",
                 "card_eq_of_bijective"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "a1", "label": "a₁", "rank": 1}, {"id": "a2", "label": "a₂", "rank": 1},
                      {"id": "b1", "label": "b₁", "rank": 0}, {"id": "b2", "label": "b₂", "rank": 0},
                      {"id": "b3", "label": "b₃", "rank": 0}],
            "edges": [["a1", "b1"], ["a1", "b2"], ["a2", "b2"]],
            "steps": [
                {"hl": ["a1", "a2"], "cap": "Count by rows: a₁ has 2, a₂ has 1 — total 3."},
                {"hl": ["b1", "b2", "b3"], "cap": "Count by columns: b₁ has 1, b₂ has 2, b₃ has 0 — total 3."},
                {"hl": ["a1", "a2", "b1", "b2", "b3"], "cap": "Not a coincidence: both sums are the number of arrows. Three arrows, counted two ways."},
            ],
            "caption": "The identity is an equality because it is one set of pairs, summed by row and then by column. "
                       "Everything about functions, injections and surjections here is a degree condition.",
        },
        "why": [
            "p: Every counting proof in this library is a version of this identity. The reason it deserves its own "
            "page is that it is the *only* argument: no cleverness, no estimates, just the observation that summing "
            "over rows and summing over columns count the same pairs.",
            "f: Σ_a leftDeg a = Σ_b rightDeg b",
            "p: The library's value-add is that the special relation types become **degree conditions**, which turn "
            "statements about functions into inequalities about counts:",
            "f: functional  ⟺ ∀ a, leftDeg a = 1        (Von.functional_iff_leftDeg)",
            "f: injective   ⟺ ∀ b, rightDeg b ≤ 1       (Von.injective_iff_rightDeg_le_one)",
            "f: surjective  ⟺ ∀ b, 0 < rightDeg b       (Von.surjective_iff_rightDeg_pos)",
            "p: And then cardinality equality follows without ever constructing an inverse: if the relation is "
            "functional, injective and surjective, the left sum is `#α` and the right sum is `#β`, so they are equal "
            "(`Von.card_eq_of_bijective`).",
        ],
        "read": [
            "p: Stated for an arbitrary `R : α → β → Prop` on finite types with decidable instances — no structure "
            "assumed. `leftDeg R a` and `rightDeg R b` are `Finset` cardinalities of the neighbour sets.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Both sides are the cardinality of one edge set",
                    "b": [
                        "p: Let `E` be the finset of pairs `(a, b)` with `R a b` — `Von.edgeFinset`. Summing "
                        "`leftDeg` over `a` groups `E` by first coordinate; summing `rightDeg` over `b` groups it by "
                        "second. Both are `<#E` counted a different way round, so both equal `#E`.",
                        "f: Σ_a #{b : R a b} = #E = Σ_b #{a : R a b}",
                    ],
                },
                {
                    "t": "The fibre-cardinality lemma does the grouping",
                    "b": [
                        "p: The step that is not completely formal is \"summing fibre sizes gives the size of the "
                        "union\", and it is `Von.sum_card_filter_eq_card_filter_product` — the double-counting "
                        "identity that was written for this library because Mathlib had the pieces but not the "
                        "assembled statement. With it, both sums collapse to `#E` and the theorem is a rewrite.",
                    ],
                },
                {
                    "t": "Read the relation dictionary off the identity",
                    "b": [
                        "p: Now the degree conditions become arithmetic. A functional relation has every left degree "
                        "1, so the left sum is `#α`. An injective relation has every right degree at most 1; a "
                        "surjective one has every right degree positive. Bijective = all three = both sums equal the "
                        "two cardinalities:",
                        "f: Fintype.card α = Fintype.card β",
                        "p: That is `Von.card_eq_of_bijective`, and its proof is *not* a second bijection argument — "
                        "it is this identity, computed twice. Having two independent routes to a familiar fact is "
                        "what makes it reusable where the inverse is awkward to write down.",
                    ],
                },
            ],
            "end": [
                "p: **Where it is used.** The degree dictionary is the finite-relation toolbox: `Von.card_eq_of_bijective` "
                "gives cardinality transport without an inverse, and the same degree identities underpin the "
                "category layer's `|Aut S| = |S|!` (`Von.card_aut`), where counting invertible graphs is exactly "
                "counting bijections.",
            ],
        },
        "paper": "VON-P-004",
    },
    {
        "name": "card_elems_funs",
        "decl": "Von.card_elems_funs",
        "title": "The exponential row: |T^S| = |T|^|S|",
        "nav": "|T^S| = |T|^|S|",
        "theme": "comb",
        "kicker": "Theorem · functions as sets, counted",
        "says": "The set of function graphs from `S` to `T` has exactly `|T|^|S|` elements — and in the code's currency, "
                "`popcount (A (funs S T)) = popcount (A T) ^ popcount (A S)`.",
        "concepts": ["cardinality", "function", "ackermann-code", "matrix"],
        "uses": ["funsEquivFun", "bitIndices_length_funs", "card_aut", "card_aut_le_funs", "currying_card"],
        "why": [
            "p: The library builds functions *as sets of ordered pairs* (`ZFSet.funs S T`), so a function is an object "
            "inside the theory rather than a meta-level rule. This theorem says that construction has the size you "
            "would expect: one choice of output per input.",
            "f: |funs S T| = |T| ^ |S|        popcount (A (funs S T)) = popcount (A T) ^ popcount (A S)",
            "p: The proof is not a counting argument: it is a **bijection**. `Von.funsEquivFun` identifies the "
            "elements of `funs S T` with actual functions `elems S → elems T`, and then the cardinality of a function "
            "type is Mathlib's `Fintype.card_fun`.",
            "h: The two rows, and why both are stated",
            "p: The first row is about cardinality; the second is the same fact in the code's own currency, using "
            "`|x| = popcount (A x)`. They must agree, and they do by `Von.card_eq_bitIndices_length`. Stating both is "
            "the library's habit: a set-theoretic fact and its arithmetic image, proved separately so that neither is "
            "assumed.",
            "h: Currying, and a genuine asymmetry",
            "p: `funs (S × T) U` and `funs S (funs T U)` are **different sets** — their elements are graphs over "
            "different products — but they have the same number of elements (`Von.currying_card`). So currying is a "
            "cardinality witness that is not an identity of sets: a clean example of two representations agreeing on "
            "one invariant and disagreeing on the object.",
        ],
        "read": [
            "p: `card_elems_funs (hS : HF S) (hT : HF T) : card (elems (funs S T)) = card (elems T) ^ card (elems S)`. "
            "The exponent is the *domain* size and the base the *codomain* size, matching `|T^S|` notation.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Build the bijection explicitly",
                    "b": [
                        "p: `Von.funsEquivFun` sends a function graph to the function it encodes (that is exactly what "
                        "a graph of ordered pairs is), and is proved bijective. So the problem reduces to counting a "
                        "function type.",
                        "f: ↥(elems (funs S T)) ≃ (↥(elems S) → ↥(elems T))",
                    ],
                },
                {
                    "t": "Count the function type",
                    "b": [
                        "p: A function type `α → β` on finite types has `card β ^ card α` elements — choose an output "
                        "for each input, independently. That is Mathlib's `Fintype.card_fun`, and it is the only "
                        "counting step in the proof.",
                        "f: |elems S → elems T| = |elems T| ^ |elems S|",
                    ],
                },
                {
                    "t": "Transport to the code",
                    "b": [
                        "p: Replace each cardinality by its popcount (`Von.card_eq_bitIndices_length`) and the "
                        "arithmetic statement is the same equation in a different currency — "
                        "`Von.bitIndices_length_funs`. No new mathematics, but the form a computation would check.",
                    ],
                },
                {
                    "t": "Two corollaries worth naming",
                    "b": [
                        "p: Restricting to the invertible graphs gives permutations, so `|Aut S| = |S|!` "
                        "(`Von.card_aut`) — the automorphism count, proved by counting bijections rather than by an "
                        "orbit argument. And `|Aut S| ≤ |funs S S|` (`Von.card_aut_le_funs`) is an *inclusion*, not a "
                        "divisibility: `n! ∣ n^n` is false at `n = 3`, and the frontier records that as a corrected "
                        "claim.",
                        "note: `Von.card_aut_le_funs` is in the library precisely because the tempting stronger "
                        "statement is false. Recording the true relation next to the refuted one is the pattern this "
                        "repository uses for every near-miss.",
                    ],
                },
            ],
            "end": [
                "p: **Where the row sits.** In the dictionary begun by the Ackermann code, `+` is disjoint union, "
                "`&&&` is intersection, `^^^` is symmetric difference, and `^` is the function space. The exponential "
                "row is the last of the four arithmetic operations to get a set-theoretic meaning.",
            ],
        },
        "paper": "VON-P-002, VON-P-004",
    },
    {
        "name": "relComp_invertible_iff_bijective",
        "decl": "Von.relComp_invertible_iff_bijective",
        "title": "Invertible under composition ⟺ bijective",
        "nav": "Isomorphism ⟺ bijection",
        "theme": "sets",
        "kicker": "Theorem · the category law, completed",
        "says": "A function graph has an inverse under relational composition exactly when the function it encodes is "
                "bijective. So the groupoid of sets is the groupoid of bijections.",
        "concepts": ["function", "union-intersection", "membership", "cardinality"],
        "uses": ["relComp", "idGraph", "graphEval", "graphEval_comp", "relComp_assoc", "bijective_of_relComp_eq_idGraph",
                 "exists_relComp_eq_idGraph_of_bijective", "relComp_inv_unique", "card_eq_of_relComp_eq_idGraph"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "s1", "label": "s₁", "rank": 1}, {"id": "s2", "label": "s₂", "rank": 1},
                      {"id": "t1", "label": "t₁", "rank": 0}, {"id": "t2", "label": "t₂", "rank": 0}],
            "edges": [["s1", "t1"], ["s2", "t2"]],
            "steps": [
                {"hl": ["s1", "t1"], "cap": "The graph of a bijection: one arrow out of each element of S, one into each element of T."},
                {"hl": ["t1", "s1"], "cap": "An inverse graph has the arrows the other way round."},
                {"hl": ["s1", "s2", "t1", "t2"], "cap": "Composing the two ways gives the diagonal on each side — that is what 'invertible' means here, written as relComp f g = idGraph."},
            ],
            "caption": "Invertibility is stated with no functions in the syntax: a graph, another graph, and two "
                       "composites equal to the diagonals. The theorem says that is exactly bijectivity.",
        },
        "why": [
            "p: The library treats sets as a category: function graphs are the arrows, `relComp` is composition, "
            "`idGraph S` is the identity. The question \"what are the isomorphisms?\" has a clean answer, and this "
            "theorem is the complete statement of it:",
            "f: (∃ g, relComp f g = idGraph ∧ relComp g f = idGraph)  ↔  Bijective (graphEval f)",
            "p: **Invertible ⟺ bijective**, with no leftover hypothesis. Both directions are proved: "
            "`Von.bijective_of_relComp_eq_idGraph` extracts the bijection from an inverse, and "
            "`Von.exists_relComp_eq_idGraph_of_bijective` builds the inverse graph from a bijection.",
            "p: The inverse is also unique (`Von.relComp_inv_unique`) and composition is associative "
            "(`Von.relComp_assoc`, which needs only two of the four inclusion hypotheses — the library records that "
            "the naive statement over-strengthens). So the class of sets with bijections is a genuine groupoid.",
        ],
        "read": [
            "p: `relComp_invertible_iff_bijective (hS) (hT) (hf : IsFunc S T f) : (∃ g, IsFunc T S g ∧ relComp f g = "
            "idGraph S ∧ relComp g f = idGraph T) ↔ Bijective (graphEval f)`. The `IsFunc` hypothesis is what makes "
            "`f` a function graph at all, and `graphEval` is the function it encodes.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "An inverse forces injectivity and surjectivity",
                    "b": [
                        "p: Suppose `relComp f g = idGraph S`. Then following `f` and then `g` returns to the start, "
                        "so `g` undoes `f`: two inputs with the same output would be identified, giving injectivity. "
                        "The other composite gives surjectivity. That is `bijective_of_relComp_eq_idGraph`, and it is "
                        "a set-level argument — no cardinality, no choice.",
                    ],
                },
                {
                    "t": "A bijection gives an inverse graph",
                    "b": [
                        "p: Given `Bijective f`, build `g` as the graph of `f⁻¹` — the set of reversed pairs. Both "
                        "composites then compute to the diagonal, because `f⁻¹ (f a) = a` and `f (f⁻¹ b) = b`. This "
                        "direction needs the inverse *function*, which is where classical choice enters.",
                    ],
                },
                {
                    "t": "Composition is associative, so the groupoid laws hold",
                    "b": [
                        "p: `Von.relComp_assoc` — with the useful discovery that only the first two product "
                        "inclusions are needed, because the third element of a triple is forced into the right type "
                        "by the first two. `Von.relComp_idGraph_left` and `_right` give the units, and "
                        "`Von.isIso_relComp` gives closure under composition.",
                        "note: `Von.isIso_relComp` is proved through the *bijection* characterisation rather than by "
                        "rebracketing the composition: `graphEval (relComp f g) = graphEval g ∘ graphEval f` and "
                        "bijections compose. The algebraic route was available and slower — the library records the "
                        "choice.",
                    ],
                },
                {
                    "t": "The quantitative shadow",
                    "b": [
                        "p: `Von.card_eq_of_relComp_eq_idGraph`: isomorphic sets have equal cardinality. And the "
                        "converse fails, which is the honest limit of the whole section: two sets of the same size "
                        "need not be isomorphic *as structures*, and for sets there is nothing else for a structure "
                        "to be — extensionality makes the isomorphism arrow nearly empty. `VON-P-008` says so "
                        "explicitly rather than dressing it up.",
                    ],
                },
            ],
            "end": [
                "p: **Why state a theorem about a vacuous arrow?** Because the *construction* is not vacuous: it "
                "gives the groupoid structure, the inverse's uniqueness, cancellation (`Von.relComp_cancel_left`), "
                "and the functoriality results about membership matrices. Those are used; the philosophical point "
                "about extensionality is recorded alongside them.",
            ],
        },
        "paper": "VON-P-004, VON-P-008",
    },
]
