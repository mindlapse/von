"""Concept pages: graphs, membership graphs, paths, cliques, width, level profile, walks."""

CONCEPTS = [
    {
        "slug": "graph",
        "title": "Graph",
        "nav": "Graph",
        "theme": "graphs",
        "kicker": "Concept · vertices and edges",
        "short": "A set of dots and a set of links between them. Nothing else is part of the data.",
        "lede": "A graph is dots and links. In this library the dots are sets, the links are `∈`, and the resulting "
                "picture can be measured — how deep it is, how wide, how many arrows, how many are missing.",
        "needs": ["set"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "x", "label": "x", "rank": 2},
                {"id": "a", "label": "a", "rank": 1},
                {"id": "b", "label": "b", "rank": 1},
                {"id": "z", "label": "∅", "rank": 0},
            ],
            "edges": [["a", "x"], ["b", "x"], ["z", "a"]],
            "steps": [
                {"hl": ["x"], "cap": "A vertex — here the set x."},
                {"hl": ["x", "a", "b"], "cap": "Two edges: a → x and b → x, meaning a ∈ x and b ∈ x. The arrow points from member to container."},
                {"hl": ["z", "a"], "cap": "A third edge: ∅ ∈ a. The picture is a graph, and the arrow direction is the membership direction."},
                {"hl": ["z"], "cap": "∅ has no outgoing edge because it has no members. Vertices like this are the bottom of the picture."},
            ],
            "caption": "Reading a set as a graph: each set is a dot, each membership is an arrow from the member to the "
                       "container. Depth is the longest path, width is the number of dots.",
        },
        "body": [
            "p: Two flavours appear on this site:",
            "list: **Directed** — each edge has a direction, written `u → v`. Membership is directed: `∅ ∈ {∅}` points "
            "one way only. | "
            "**Undirected** — each edge is a link with no direction, written `u ~ v`. The library's "
            "`Von.memAdj` is the undirected version of membership: `u ~ v` iff `u ∈ v` or `v ∈ u`.",
            "p: The distinction matters for exactly one theorem on this site: the realisation theorem for graphs with "
            "a Hamiltonian path is about the *undirected* picture (`Von.build_memAdj`), while every measurement "
            "(rank, edge count, nilpotency) is about the directed one.",
            "h: The three measurements this library makes",
            "f: rank / height      the longest descending path (depth)",
            "f: width              the number of vertices",
            "f: edge count E       the number of arrows",
            "p: Together with the [[c:level-profile|level profile]] (how many vertices sit at each depth) these are "
            "the coordinates. Sections of `RESEARCH_FRONTIER.md` describe the \"refinement ladder\": `(rank, width) ≺ "
            "profile ≺ edge count ≺ the set`, each rung strictly more informative than the last.",
            "h: Why draw a set at all",
            "p: Because graph theory has its own vocabulary and its own theorems, and the translation sometimes makes "
            "a statement obvious that was opaque in brackets. \"The closure is totally ordered by `∈`\" is a "
            "statement about a picture; \"`E` is maximal\" is a statement about a count; the library proves they are "
            "the same condition. That transfer is the whole programme.",
            "note: The graph of a set is *acyclic* and *well-founded*: no cycles, no infinite descending path. That "
            "is what makes its adjacency matrix nilpotent, and it is where the linear algebra enters "
            "([[c:nilpotent|nilpotent]]).",
        ],
        "aside": [
            "h: In Lean",
            "code: -- the canonical graph of x lives in Von/SetTheory/CanonicalGraph.lean",
            "code: #check Von.tcGraph          -- the membership relation on tc x",
            "code: #check Von.memAdj           -- undirected membership adjacency",
            "code: #check Von.height           -- longest descending chain ending at a vertex",
        ],
    },
    {
        "slug": "digraph",
        "title": "Directed graph, extensionality, height",
        "nav": "Digraph and height",
        "theme": "graphs",
        "kicker": "Concept · the abstract version",
        "short": "A directed graph with a finite vertex type; extensional when different vertices have different predecessors.",
        "lede": "Before specialising to sets, the library proves its graph facts for an arbitrary finite directed "
                "graph. Height is defined there, and extensionality is the graph-theoretic form of the axiom that "
                "makes the collapse injective.",
        "needs": ["graph", "well-founded"],
        "body": [
            "p: Fix a finite type of vertices and an edge relation `r`. Two definitions do all the work:",
            "list: **Predecessors** — `preds v` is the finset of vertices with an edge into `v`. | "
            "**Height** — `height v` is the length of the longest chain of edges ending at `v`; a vertex with no "
            "predecessors has height 0.",
            "p: Height is defined by well-founded recursion on the edge relation, which is why the abstract theory "
            "assumes well-foundedness and only then specialises to sets.",
            "h: Extensionality, in graph language",
            "p: A relation is **extensional** when distinct vertices have distinct predecessor sets: if `u` and `v` "
            "have exactly the same incoming edges, then `u = v`. This is precisely the hypothesis that makes the "
            "[[c:mostowski|Mostowski collapse]] injective, and it is precisely what a set's membership graph "
            "satisfies — for free, because two sets with the same members are equal.",
            "f: extensional r   ⟺   ∀ u v, preds u = preds v → u = v",
            "h: Theorems proved at this level",
            "list: `Von.height_lt` — every predecessor has strictly smaller height, so recursion terminates. | "
            "`Von.height_lt_card` — height is always less than the number of vertices. | "
            "`Von.wellFounded_of_isStrictOrder` — a strict order on a finite type is well-founded. | "
            "`Von.pow_adjMatrix_eq_zero` — the adjacency matrix of a well-founded relation is nilpotent, with "
            "exponent `max height + 1`.",
            "note: Proving things at this level of abstraction is why the results transfer. Height-equals-rank, for "
            "example, is proved by first showing the graph height and the set rank satisfy the same recursion — not "
            "by a special argument about sets.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.preds",
            "code: #check Von.Extensional",
            "code: #check Von.height_lt_card",
        ],
    },
    {
        "slug": "membership-graph",
        "title": "The membership graph",
        "nav": "Membership graph",
        "theme": "graphs",
        "kicker": "Concept · a set as a picture",
        "short": "Vertices = the transitive closure of x; an arrow u → v when u ∈ v. The root is x itself.",
        "lede": "Every set has a canonical picture, and every picture (extensional, well-founded, with a reachable "
                "root) is a set. The library proves both directions, and the round trip is the finite Mostowski "
                "theorem.",
        "needs": ["graph", "transitive-closure", "mostowski"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "x", "label": "x", "rank": 3},
                {"id": "a", "label": "a", "rank": 2},
                {"id": "b", "label": "b", "rank": 2},
                {"id": "c", "label": "c", "rank": 1},
                {"id": "z", "label": "∅", "rank": 0},
            ],
            "edges": [["a", "x"], ["b", "x"], ["c", "a"], ["z", "b"], ["z", "c"]],
            "steps": [
                {"hl": ["x"], "cap": "The root: the set x itself. It is always a vertex of its own graph."},
                {"hl": ["a", "b"], "cap": "x has two members, a and b — the two arrows into x."},
                {"hl": ["c", "z"], "cap": "a's member c, and b's member ∅, are also vertices: the graph is drawn on the whole transitive closure, not just the top level."},
                {"hl": ["x", "a", "b", "c", "z"], "cap": "The longest descending path has 3 edges, so the graph's height is 3 and rank x = 3. Five vertices, so width = 5 and E = 5 arrows."},
            ],
            "caption": "One set, five vertices, five arrows. Depth 3, width 5 — and the arrows are exactly the memberships.",
        },
        "body": [
            "f: vertices  =  tc x          edges  =  { (u, v) : u ∈ v,  u, v ∈ tc x }",
            "p: Built this way the graph is always finite (the closure of an HF set is finite), extensional (sets with "
            "the same members are equal), well-founded (membership is), and rooted (everything is reachable from `x`).",
            "h: The three theorems that make the picture usable",
            "list: **Height is rank.** `Von.height_eq_rank`: the height of a vertex in the graph equals the rank of "
            "the set it names. At the root: `Von.height_tcRoot`. This is an equality, not a bound, and it is what "
            "lets depth be measured on either side. | "
            "**The collapse is the identity.** `Von.collapse_memGraph`: collapsing the picture gives back the set. | "
            "**Isomorphic pictures are the same set.** `Von.rootedIso_iff_collapse_eq` — so the picture carries "
            "*exactly* the set's information, no more and no less.",
            "note: This exact equivalence is why the library's \"isomorphism\" arrow for sets is vacuous: extensionality "
            "means there is nothing for a non-trivial isomorphism to do. `Documentation/Bridges.md` records it as one "
            "of the seven bridges' honest limits, and `VON-P-008` devotes a section to it.",
            "p: The canonical vertex set is `Von.tcVerts x h` and the edge relation `Von.tcGraph x h`; sums over "
            "vertices reduce to sums over the finset (`Von.sum_tcVerts`), which is the technical lemma that lets "
            "every matrix statement be a statement about the set.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.tcVerts",
            "code: #check Von.tcGraph",
            "code: #check Von.height_eq_rank",
            "code: #check Von.sup_height_eq_tcRoot",
        ],
    },
    {
        "slug": "path",
        "title": "Path and Hamiltonian path",
        "nav": "Path",
        "theme": "graphs",
        "kicker": "Concept · a line through the dots",
        "short": "A walk that never repeats a vertex; Hamiltonian when it visits every vertex exactly once.",
        "lede": "A path is the thinnest way to connect a graph's vertices. When one exists that visits everything, "
                "the graph is — almost — a set, and the library proves the construction that turns the path into the "
                "membership relation.",
        "needs": ["graph", "chain"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "0", "label": "0", "rank": 0}, {"id": "1", "label": "1", "rank": 1},
                {"id": "2", "label": "2", "rank": 2}, {"id": "3", "label": "3", "rank": 3},
            ],
            "edges": [["1", "0"], ["2", "1"], ["3", "2"]],
            "steps": [
                {"hl": ["0", "1"], "cap": "Start at 0, step to 1. A path edge: adj 0 1."},
                {"hl": ["2", "1"], "cap": "Step to 2: adj 1 2. The path visits each vertex once."},
                {"hl": ["3", "2"], "cap": "Step to 3: adj 2 3. Three edges, four vertices — this path is Hamiltonian."},
            ],
            "caption": "A Hamiltonian path through an ordered graph. The library's construction turns any such path "
                       "into a family of sets whose membership relation contains the path.",
        },
        "body": [
            "p: A **path** is a sequence of edges `v₀ → v₁ → ⋯ → vₙ` with no vertex repeated. A **Hamiltonian path** "
            "visits every vertex of the graph exactly once.",
            "h: The theorem this vocabulary exists for",
            "p: *Every graph with a Hamiltonian path is a set graph* — a published theorem "
            "(Omodeo–Policriti–Tomescu, *On Sets and Graphs*, chapter 4), and the library formalises the construction "
            "that proves it:",
            "f: Von.build adj i = { build adj k : k < i and adj k i }",
            "p: Set `build adj i` is *the set of earlier vertices adjacent to `i`*. The main theorem is that along a "
            "path, adjacency becomes membership:",
            "f: Von.build_mem_iff_of_path :  (∀ i, adj i (i+1)) → (build k ∈ build i ↔ k < i ∧ adj k i)",
            "p: and the undirected picture of the constructed family is exactly the symmetric closure of `adj` "
            "(`Von.build_memAdj`). Two corollaries show the construction is the right one: the complete relation "
            "gives the [[c:numeral-von-neumann|von Neumann numerals]] and the successor relation gives the "
            "[[c:numeral-zermelo|Zermelo numerals]] (`Von.build_lt`, `Von.build_pred`). So the two encodings of `ℕ` "
            "are two images of one construction — which is the sharpest coherence statement in the library.",
            "note: The Hamiltonian-path theorem is *someone else's* mathematics. What the library adds is the Lean "
            "proof and the two instantiations above. The frontier file is explicit that this is a formalisation-first "
            "contribution rather than a discovery.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.build",
            "code: #check Von.build_mem_iff_of_path",
            "code: #check Von.build_lt      -- complete relation → vNum",
            "code: #check Von.build_pred    -- successor relation → chain",
        ],
    },
    {
        "slug": "clique",
        "title": "Clique and comparability",
        "nav": "Clique",
        "theme": "graphs",
        "kicker": "Concept · every pair joined",
        "short": "A clique is a set of vertices with every pair joined; for a set's picture it means every two vertices are comparable by `∈`.",
        "lede": "For undirected graphs a clique is the densest possible edge set: no pair is left unjoined. For a "
                "membership picture, \"every pair joined\" means every two vertices are comparable, and that single "
                "condition forces the set to be a numeral.",
        "needs": ["graph", "chain"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "0", "label": "0", "rank": 0}, {"id": "1", "label": "1", "rank": 1},
                {"id": "2", "label": "2", "rank": 2},
            ],
            "edges": [["1", "0"], ["2", "0"], ["2", "1"]],
            "steps": [
                {"hl": ["2", "0"], "cap": "2 ∋ 0. One pair joined."},
                {"hl": ["2", "1"], "cap": "2 ∋ 1. Another."},
                {"hl": ["1", "0"], "cap": "1 ∋ 0. Every pair joined: undirected, this is a triangle — a clique on 3 vertices."},
            ],
            "caption": "The von Neumann numeral 3 and its closure. Every two vertices are comparable, so undirectedly "
                       "the picture is a clique: 3 edges out of 3 possible.",
        },
        "body": [
            "p: A **clique** on `n` vertices has all `C(n,2) = n(n−1)/2` possible edges. It is the maximum an "
            "undirected graph on `n` vertices can have.",
            "p: The membership picture is *directed*, so a clique is not literally what you get — you get one arrow "
            "per pair, not two. What you get is a **transitive tournament**: for every two distinct vertices exactly "
            "one direction, and arrows compose. Counting arrows, that is exactly `C(n,2)` edges, which is why the "
            "clique is the right picture for the upper bound.",
            "h: The theorem chain",
            "list: `Von.edgeCount_le_choose`: `E ≤ C(width,2)` — no set beats the clique. | "
            "`Von.comparable_of_extremal`: if `E` *equals* `C(width,2)`, the packing of edges, transposed edges and "
            "diagonal is tight, so every off-diagonal pair must carry an edge — the closure is totally comparable. | "
            "`Von.exists_vNum_of_comparable`: a hereditarily finite set with a totally comparable closure is a "
            "[[c:numeral-von-neumann|von Neumann numeral]]. | "
            "And conversely numerals do attain it (`Von.two_mul_edgeCount_vNum`), so "
            "[[t:edgeCount_eq_choose_iff|the characterisation is two-sided]].",
            "h: The deficit is a count of missing pairs",
            "p: Because the ceiling is a clique, the gap has a meaning:",
            "f: C(width,2) − E = ½ · #(incomparable ordered pairs)",
            "p: `Von.card_incomparable_eq`. The defect splits in two — pairs at the *same* rank (always incomparable, "
            "since `∈` strictly lowers rank) and pairs whose lower vertex is not a member of the higher one "
            "(`Von.card_incomparable_split`). Both counts are even, because transpose is a fixed-point-free "
            "involution (`Von.even_card_crossNonEdges`, via `Finset.even_card_of_involution`).",
            "note: \"Clique\" is used loosely on this site for the von Neumann picture. The precise statement is "
            "always about `E = C(width,2)` and total comparability, which is what the theorems say.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.edgeCount_le_choose",
            "code: #check Von.comparable_of_extremal",
            "code: #check Von.card_incomparable_eq",
        ],
    },
    {
        "slug": "width",
        "title": "Width",
        "nav": "Width",
        "theme": "graphs",
        "kicker": "Concept · how many vertices",
        "short": "The number of vertices in the membership graph: |tc x|, the size of the transitive closure.",
        "lede": "Width counts the boxes in the picture — the set, its members, their members, and so on, each counted "
                "once. It is the denominator of every bound in the library, and unlike cardinality it counts *all* "
                "the nesting, not just the top level.",
        "needs": ["cardinality", "transitive-closure"],
        "viz": "hfset",
        "viz_args": {
            "set": [[[], [[]]], [[]]],
            "caption": "x = {∅, {∅}}. It has 2 members, but its closure has 3 vertices (x, {∅}, ∅), so width = 3 while "
                       "|x| = 2. Add a member and watch both numbers move independently.",
        },
        "body": [
            "f: width x = |tc x| = number of distinct sets reachable from x by descending membership",
            "p: Width is the size of the picture, and it is *bigger* than the cardinality whenever the set nests: "
            "`|x|` counts only the immediate members, width counts everything below.",
            "h: The bounds width appears in",
            "list: `width − 1 ≤ E` — a connected picture needs at least that many arrows, and the library proves it "
            "by pure set counting rather than graph theory. | `E ≤ C(width,2)` — the clique bound. | "
            "`|tc x| ≤ 1 + T(rank x)` — width is bounded by depth, sharply. | "
            "`charpoly = X ^ width` — the characteristic polynomial's exponent is the width "
            "([[c:charpoly|charpoly]]). | `rank(A) ≤ width − 1` — the linear-algebraic rank is bounded by width "
            "([[c:matrix-rank|matrix rank]]).",
            "h: Width is not determined by rank, and vice versa",
            "p: Two sets of the same rank can have very different widths: at rank 3 the widest sets have 5 vertices and "
            "the narrowest have 4. The pair `(rank, width)` is therefore the library's basic coordinate system, and "
            "the frontier's \"refinement ladder\" records which further invariants actually separate sets with the "
            "same `(rank, width)`.",
            "note: The term is not standard graph theory (where \"width\" means treewidth or clique-width). Here it is "
            "the vertex count of the closure, and the library's papers define it explicitly each time.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.card_tc_le_succ_tower   -- |tc x| ≤ 1 + T(rank x)",
            "code: #check Von.card_tc_le_tower        -- the cruder T(rank+1) bound",
            "code: #check Von.sum_tcVerts             -- sums over vertices are sums over tc",
        ],
    },
    {
        "slug": "level-profile",
        "title": "Level profile",
        "nav": "Level profile",
        "theme": "graphs",
        "kicker": "Concept · width, split by depth",
        "short": "The list (a₀, a₁, …, a_r) counting how many vertices sit at each rank.",
        "lede": "Width says how many boxes; the level profile says how they are distributed by depth. It is strictly "
                "more information than `(rank, width)`, and still strictly less than the set.",
        "needs": ["rank", "width"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "x", "label": "x", "rank": 3},
                {"id": "a", "label": "a", "rank": 2},
                {"id": "b", "label": "b", "rank": 2},
                {"id": "c", "label": "c", "rank": 1},
                {"id": "z", "label": "∅", "rank": 0},
                {"id": "d", "label": "d", "rank": 1},
            ],
            "edges": [["a", "x"], ["b", "x"], ["c", "a"], ["d", "b"], ["z", "a"], ["z", "d"]],
            "steps": [
                {"hl": ["z"], "cap": "Level 0: one vertex — the empty set is always there, and always alone."},
                {"hl": ["c", "d"], "cap": "Level 1: two vertices. Profile so far (1, 2)."},
                {"hl": ["a", "b"], "cap": "Level 2: two vertices. Profile (1, 2, 2)."},
                {"hl": ["x"], "cap": "Level 3: the root, alone. Full profile (1, 2, 2, 1), summing to width 6."},
            ],
            "caption": "Read the picture level by level, bottom up: the level profile of this set is (1, 2, 2, 1).",
        },
        "body": [
            "f: profile x = ( #{v ∈ tc x : rank v = 0},  …,  #{v ∈ tc x : rank v = rank x} )",
            "p: The entries sum to the width, the last entry is 1 (the root is the only vertex of maximal rank, "
            "`Von.eq_root_of_rank_eq`), and the first is always 1 (`∅` is in every closure). For the "
            "[[c:numeral-von-neumann|von Neumann numerals]] the profile is `(1,1,…,1)` — one vertex per level.",
            "h: What the profile decides",
            "list: **It refines `(rank, width)`** — many profiles share one width, and sets with the same profile can "
            "differ. | "
            "**It bounds the edge count**: `2E ≤ width(width−1) − #sameRank` (`Von.two_mul_edgeCount_add_sameRank_le`), "
            "because two vertices at the same level can never be comparable. Equality holds exactly on the numerals "
            "(`Von.two_mul_edgeCount_eq_iff_numeral`). | "
            "**It does not determine the edge count**: within a profile the count varies, and the library proves the "
            "parity half (`Von.even_card_crossNonEdges`) while the interval question — does every even value occur? — "
            "is the programme's one substantive open problem. | "
            "**It is not enough for the numeral characterisation**: 71 sets below rank 5 have all-singleton levels and "
            "are still not cliques (`VON-E-034`).",
            "p: So the ladder is `(rank, width) ≺ profile ≺ edge count ≺ the set`, with each rung shown strict by an "
            "explicit example in the papers. That is the sharpest available answer to \"how much of a set do simple "
            "measurements see?\".",
            "note: The profile is an instance of the general \"level counts\" idea used across the programme: "
            "`Research/Conjectures` records that a level-count argument is the outstanding route to the distortion "
            "bound, because level counts are exactly what a bijection of closures can be forced to preserve.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.card_tc_le_succ_tower",
            "code: #check Von.two_mul_edgeCount_le_sub_sameRank",
            "code: #check Von.card_incomparable_split",
        ],
    },
    {
        "slug": "walk",
        "title": "Walk",
        "nav": "Walk",
        "theme": "graphs",
        "kicker": "Concept · a route through the picture",
        "short": "A walk of length n is a sequence of n edges you can follow; a path is a walk with no repeats.",
        "lede": "Matrix powers count walks. That single fact is the bridge between the picture and the linear algebra: "
                "a walk in the membership graph must descend, so long walks cannot exist, so high powers vanish.",
        "needs": ["graph", "matrix"],
        "viz": "matrix",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "The 0/1 membership matrix of a set and its powers. Drag the slider: at each power the entries "
                       "count walks of that length. Past the depth of the set, every entry is zero — the matrix is "
                       "nilpotent.",
        },
        "body": [
            "f: (A^n)_{ij} = number of walks of length n from vertex i to vertex j",
            "p: `Von.pow_adjMatrix_eq_walkCount`. A walk follows edges; it may revisit vertices, unlike a "
            "[[c:path|path]]. In a membership graph every edge strictly lowers rank, so a walk of length `n` starting "
            "at a vertex of rank `r` can only exist if `n ≤ r`.",
            "h: The two consequences",
            "list: **A walk cannot outrun its height.** `Von.walkCount_eq_zero_of_height_lt`: no walk of length `n` "
            "ends at a vertex of height below `n`. | "
            "**The matrix is nilpotent, with exponent = depth + 1.** `Von.memMatrixTC_nilpotency_index`: the "
            "membership matrix of a set of rank `k` satisfies `A^(k+1) = 0`, and no lower power is zero.",
            "p: The second is the library's central linear-algebra theorem, and the reason a *set-theoretic* notion "
            "(nesting depth) becomes a *matrix* invariant (nilpotency index) with no translation losses. See "
            "[[c:nilpotent|nilpotency]] and [[t:memMatrixTC_nilpotency_index|the walkthrough]].",
            "h: The trap: two things called rank",
            "p: A nilpotent matrix has both a **nilpotency index** (the first exponent that kills it) and a **rank** "
            "(the dimension of its row space). The library's theorem is about the first. It is tempting to infer "
            "something about the second; `VON-P-013` shows the inference is false and "
            "[[c:matrix-rank|the matrix-rank page]] explains why. That hazard is recorded inside the paper that "
            "creates it, which is the honest place for it.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.pow_adjMatrix_eq_walkCount",
            "code: #check Von.walkCount_eq_zero_of_height_lt",
            "code: #check Von.memMatrixTC_pow_ne_zero",
        ],
    },
]
