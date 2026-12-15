"""Theorem pages: realisation — Hamiltonian paths, minors, and representation cost."""

THEOREMS = [
    {
        "name": "build_mem_iff_of_path",
        "decl": "Von.build_mem_iff_of_path",
        "title": "Along a path, adjacency becomes membership",
        "nav": "Hamiltonian ⟹ set graph",
        "theme": "graphs",
        "kicker": "Theorem · a published construction, formalised",
        "says": "Given any relation on `ℕ` that steps along a path, the family `build adj i = { build adj k : k < i, adj k i }` "
                "has membership exactly equal to the adjacency relation.",
        "concepts": ["path", "membership-graph", "numeral-von-neumann", "numeral-zermelo"],
        "uses": ["build", "build_mem_iff", "build_hf", "build_injective", "build_memAdj", "build_lt", "build_pred"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "0", "label": "build 0", "rank": 0}, {"id": "1", "label": "build 1", "rank": 1},
                      {"id": "2", "label": "build 2", "rank": 2}, {"id": "3", "label": "build 3", "rank": 3}],
            "edges": [["0", "1"], ["1", "2"], ["2", "3"]],
            "steps": [
                {"hl": ["0"], "cap": "build 0 = ∅ — nothing precedes index 0, so it has no members."},
                {"hl": ["1", "0"], "cap": "build 1 = {build 0} — 0 is adjacent to 1 and earlier."},
                {"hl": ["2", "1"], "cap": "build 2 = {build 1} — and so on: each set collects the earlier adjacent indices."},
                {"hl": ["3", "2"], "cap": "The path is exactly the membership chain, which is why the picture is a line."},
            ],
            "caption": "The construction: a set per index, containing the earlier adjacent indices' sets. Along a path, "
                       "membership reproduces adjacency.",
        },
        "why": [
            "p: This is the library's first *import* rather than a rediscovery: a theorem from the sets-and-graphs "
            "literature (Omodeo–Policriti–Tomescu, *On Sets and Graphs*, chapter 4: *every graph with a Hamiltonian "
            "path is a set graph*), formalised in Lean.",
            "p: The construction is one line, and it is worth reading as a definition rather than a formula:",
            "f: build adj i = { build adj k : k < i and adj k i }",
            "p: “The set at index `i` is the set of sets at earlier indices adjacent to `i`.” The theorem says that "
            "along a path, adjacency in the original relation is exactly membership in the constructed family:",
            "f: Von.build_mem_iff_of_path :  (∀ i, adj i (i+1)) → (build k ∈ build i ↔ k < i ∧ adj k i)",
            "p: The path hypothesis is used for **injectivity** (`Von.build_injective`), not for the membership "
            "characterisation: consecutive adjacency puts `build i` inside `build (i+1)`, which separates the values. "
            "Without it the construction still realises the relation, but different indices may collapse to the same "
            "set.",
        ],
        "read": [
            "p: `adj : ℕ → ℕ → Bool` and `hpath : ∀ i, adj i (i+1) = true`. The conclusion is an iff between membership "
            "in the constructed family and the relation, with `k < i` on the right — note that the order condition is "
            "not an extra hypothesis but part of the definition of `build`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Membership unfolds to the definition",
                    "b": [
                        "p: `build adj i` is a material set built from a finset of earlier sets, so `build k ∈ build i` "
                        "unfolds to: there is `j` with `j < i` and `adj j i` and `build j = build k`. The "
                        "characterisation `Von.build_mem_iff` handles this without injectivity, allowing for the "
                        "possibility that two indices give the same set.",
                    ],
                },
                {
                    "t": "Injectivity is what removes the collapse",
                    "b": [
                        "p: Along a path the values are distinct: `build i ∈ build (i+1)`, so `build i` is a member of "
                        "the next one and cannot equal a strictly earlier value — that would put `build (i−1)` inside "
                        "itself at a smaller index, contradicting the strong induction hypothesis at `i−1`.",
                        "p: With injectivity, `build j = build k` forces `j = k`, and the characterisation becomes the "
                        "clean iff.",
                    ],
                },
                {
                    "t": "The undirected graph is the symmetric closure",
                    "b": [
                        "p: For the published statement one needs the *undirected* membership graph, which the library "
                        "names `Von.memAdj` (`u ~ v ↔ u ∈ v ∨ v ∈ u`). The theorem is then",
                        "f: Von.build_memAdj :  memAdj (build i) (build k) ↔ (k<i ∧ adj k i) ∨ (i<k ∧ adj i k)",
                        "p: i.e. the undirected picture of the constructed family is exactly the symmetric closure of "
                        "the original relation. That is the content of the quoted theorem.",
                    ],
                },
                {
                    "t": "Two instantiations: both numerals at once",
                    "b": [
                        "p: Feed the construction the two canonical relations on `ℕ` and it returns the two classical "
                        "encodings:",
                        "f: Von.build_lt     :  build (fun k i => decide (k < i)) i = vNum i",
                        "f: Von.build_pred   :  build (fun k i => decide (k + 1 = i)) i = chain i",
                        "p: So the **complete relation gives the nested numerals** (a clique: every earlier index is a "
                        "member) and the **successor relation gives the Zermelo numerals** (a path). The two extremes "
                        "of the edge count are two images of one construction — which is the sharpest coherence "
                        "statement the library has, and a statement about the library rather than about mathematics.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "n", "label": "complete relation", "rank": 1},
                                  {"id": "p", "label": "successor relation", "rank": 0},
                                  {"id": "v", "label": "vNum", "rank": 2},
                                  {"id": "c", "label": "chain", "rank": 2}],
                        "edges": [["n", "v"], ["p", "c"]],
                        "steps": [
                            {"hl": ["n", "v"], "cap": "Every earlier index is a member ⟹ the nested numeral, a clique."},
                            {"hl": ["p", "c"], "cap": "Only the predecessor is a member ⟹ the Zermelo numeral, a path."},
                            {"hl": ["n", "p", "v", "c"], "cap": "One construction, two extremes. The edge-count squeeze's endpoints are its two images."},
                        ],
                        "caption": "The completeness of the relation decides the density of the picture.",
                    },
                },
            ],
            "end": [
                "p: **What is not claimed.** The `SimpleGraph` + Hamiltonicity instantiation is not done: transporting "
                "an arbitrary graph's adjacency to a path order is bookkeeping, not mathematics, and the frontier "
                "records it as deliberately unclaimed (`VON-C-000124`). What *is* proved is the construction and its "
                "two numeral instantiations.",
                "note: This page is the library's clearest example of the intended shape of a formalisation-first "
                "contribution: take a published statement, find that its objects are already in the library, and "
                "close it in Lean without adding new mathematics.",
            ],
        },
        "paper": "VON-P-017",
    },
    {
        "name": "exists_minor_realisation_cost",
        "decl": "Von.exists_minor_realisation_cost",
        "title": "Every pattern is hosted cheaply: k ≤ cost ≤ 2k+1",
        "nav": "Cost of a pattern",
        "theme": "matrices",
        "kicker": "Theorem · a bracket for a complexity measure",
        "says": "Every `k × k` 0/1 pattern is realised as a membership pattern inside a closure of at most `2k+1` nodes, and "
                "no realisation can use fewer than `k`.",
        "concepts": ["minor", "matrix", "tree", "cardinality"],
        "uses": ["exists_minor_realisation", "card_le_card_closure", "closure", "nodeSet", "kids_nodeSet_subset",
                 "closure_eq_range_of_card"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "r1", "label": "r₁", "rank": 2}, {"id": "r2", "label": "r₂", "rank": 2},
                      {"id": "c1", "label": "c₁", "rank": 3}, {"id": "c2", "label": "c₂", "rank": 3},
                      {"id": "root", "label": "root", "rank": 4}],
            "edges": [["r1", "c1"], ["r2", "c1"], ["r1", "c2"], ["c1", "root"], ["c2", "root"]],
            "steps": [
                {"hl": ["r1", "r2"], "cap": "Two rows: the sets whose memberships spell the pattern."},
                {"hl": ["c1", "c2"], "cap": "Two columns: the containers. Row i is a member of column j exactly where the pattern has a 1."},
                {"hl": ["root", "c1", "c2"], "cap": "Both columns are members of one root, so the whole pattern lives inside a single closure — that is what 'realised' means."},
                {"hl": ["r1", "r2", "c1", "c2", "root"], "cap": "Five nodes for k = 2, well inside the bound 2k+1 = 5."},
            ],
            "caption": "Rows, columns, and one root to bind them. The cost is the number of nodes needed; the theorem "
                       "brackets it between k and 2k+1.",
        },
        "why": [
            "p: The question comes from the representation side of the programme: given a 0/1 pattern, how *few sets* "
            "does it take to exhibit that pattern as a membership table? The answer is bracketed, and both ends are "
            "proved:",
            "f: k  ≤  m(A)  ≤  2k + 1",
            "p: The lower end is trivial but not vacuous — `k` rows must be distinct sets, so the closure needs at "
            "least `k` nodes (`Von.card_le_card_closure`). The upper end is the construction: `k` row sets, `k` "
            "column sets, and one root to make the whole thing a single closure.",
            "p: The measure `m(A)` is called the representation cost, and it is the pattern's own complexity — not a "
            "property of the number of rows. So the theorem says the growth rate is right and pins the constant to "
            "a factor of two.",
        ],
        "read": [
            "p: `exists_minor_realisation_cost (k) (A : Fin k → Fin k → Bool) : ∃ t (f g : Fin k → ℕ), "
            "Injective f ∧ (∀ i j, f i ∈ kids (g j) ↔ A i j = true) ∧ (closure t).card ≤ 2*k + 1`. The objects are "
            "**interned trees**: a node is a natural number, `kids` is its set of children, `closure` is its subtree "
            "set. A set's membership pattern is then exactly a pattern of `∈` between nodes.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "The interned-tree layer",
                    "b": [
                        "p: To talk about \"a closure of `n` nodes\" the library needs a layer where nodes are labels. "
                        "The module `Von/GraphTheory/InternedTree.lean` provides it: `code` maps a finset of labels to "
                        "a bitset number, `kids` recovers the children, `closure` is the subtree set. Two facts make "
                        "it usable: `code` is injective and surjective on its bit positions (`code_injective`, "
                        "`code_surjective`), and `kids` membership is well-founded because children have smaller "
                        "codes (`kids_wf`).",
                        "note: This is the same bitset idea as the Ackermann code, used for a different purpose — "
                        "labelling a tree by numbers so that `Finset` machinery applies. The library reuses the "
                        "pattern rather than a mechanism, which is why the two encodings live in different modules.",
                    ],
                },
                {
                    "t": "Realisability: the rows are the pattern's rows",
                    "b": [
                        "p: `Von.exists_minor_realisation` builds, for any pattern, `k` distinct row sets and `k` "
                        "column sets with `f i ∈ g j ↔ A i j`. The construction is direct: column `j` is the set of "
                        "rows `i` with `A i j = true`, coded as a bitset; row `i` is the label of a node whose "
                        "children are... nothing, and distinctness of rows is what forces injectivity of `f`.",
                    ],
                },
                {
                    "t": "Bounding the cost by 2k + 1",
                    "b": [
                        "p: The naive construction uses `k` rows + `k` columns + one root to bind them = `2k+1`. The "
                        "proof that these nodes are closed under `kids` (`Von.kids_nodeSet_subset`) is the only "
                        "technical step: the node set must be a closure, which means every child of a member is a "
                        "member. Adding the root and declaring its children to be the columns achieves that.",
                        "f: (closure t).card ≤ 2*k + 1",
                    ],
                },
                {
                    "t": "Where the floor comes from",
                    "b": [
                        "p: `Von.card_le_card_closure`: `k` distinct nodes inside a closure force the closure to have "
                        "at least `k` nodes. Since the pattern's rows must be distinct (otherwise a row is not "
                        "identifiable), `m(A) ≥ k`. The two together are the bracket.",
                        "p: The floor is attained by the **chain** pattern: a `k`-node closure with `k` distinct rows "
                        "has no spare room, and `Von.closure_eq_range_of_card` shows it is forced to be exactly the "
                        "range of the row family — hence the chain. That is why the programme describes the bottom of "
                        "the bracket as \"the chain, uniquely\".",
                    ],
                },
            ],
            "end": [
                "p: **Open, and stated as open.** The exact cost at `k ≥ 4` is unknown: the bracket is proved, and "
                "`VON-C-000346` records the question. Two related asymmetries are also open — whether `m(A) − m(Aᵀ)` "
                "is bounded (the transpose of a pattern can cost a different amount), and which patterns attain the "
                "floor (`VON-C-000360`). None of these is claimed as settled anywhere in the library.",
            ],
        },
        "paper": "VON-P-017",
    },
]
