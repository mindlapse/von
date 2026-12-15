"""Concept pages added for the second batch: trees, and relations as bipartite graphs."""

CONCEPTS = [
    {
        "slug": "tree",
        "title": "Tree",
        "nav": "Tree",
        "theme": "graphs",
        "kicker": "Concept · a graph with no choices",
        "short": "A connected graph with no cycle: from a root, every node is reachable by exactly one path.",
        "lede": "A tree is the simplest shape a connected graph can have: no loops, no alternative routes. In this "
                "library trees also get a *number*, because a finite tree can be coded as a bitset — which is what "
                "lets the library talk about hosting a pattern inside a tree without ever writing down the tree.",
        "needs": ["graph", "path"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "r", "label": "root", "rank": 2},
                      {"id": "a", "label": "a", "rank": 1}, {"id": "b", "label": "b", "rank": 1},
                      {"id": "c", "label": "c", "rank": 0}],
            "edges": [["a", "r"], ["b", "r"], ["c", "a"]],
            "steps": [
                {"hl": ["r"], "cap": "The root."},
                {"hl": ["a", "b"], "cap": "Its two children. There is exactly one path from the root to each."},
                {"hl": ["c"], "cap": "A grandchild. Still exactly one path — that is what 'no cycle' means."},
                {"hl": ["r", "a", "b", "c"], "cap": "Four nodes, three edges: a connected acyclic graph on n nodes has n − 1 edges."},
            ],
            "caption": "A tree: one path from the root to every node. The edge count is forced — it is always the "
                       "number of nodes minus one.",
        },
        "body": [
            "p: Three equivalent descriptions, all used here:",
            "list: **Connected and acyclic** — every node reachable, no closed loop. | "
            "**Unique paths** — between any two nodes exactly one route. | "
            "**One parent each** — with a root fixed, every non-root node has exactly one predecessor, its parent.",
            "p: The third is how sets give you trees for free: a [[c:membership-graph|membership graph]] where every "
            "vertex has at most one member *is* a tree, and that is exactly the extremal shape of the "
            "[[t:edgeCount_eq_iff_exists_chain|Zermelo numerals]].",
            "h: A tree as one natural number",
            "p: The library needs to reason about \"a tree with `k` labelled nodes\" as an object, and it does so by "
            "coding each tree as a bitset. A node is a label, a set of nodes is a bitset, and a tree is a node whose "
            "*children* are themselves coded the same way:",
            "f: code s = Σ_{i ∈ s} 2^i          kids t = the set of bit positions of t",
            "p: So a child's code is smaller than its parent's, recursion on a tree terminates by arithmetic, and the "
            "whole subtree set is finite without any finiteness hypothesis. The round trips are theorems: "
            "`Von.code_kids` (re-coding the children of `t` gives `t`) and `Von.kids_code` (children of a code are "
            "the original set).",
            "h: Why the library wants this layer",
            "p: Because it turns a graph question into arithmetic. \"How many nodes does the smallest set realising a "
            "given 0/1 pattern need?\" becomes \"how small can a tree be that contains this pattern of membership "
            "between its nodes?\" — and that is countable, comparable, and has a proved bracket "
            "([[t:exists_minor_realisation_cost|k ≤ m(A) ≤ 2k+1]]).",
            "note: The name `interned tree` is the library's own: nodes are *interned* — the same subnode is shared by "
            "its code rather than duplicated. That is why the module's central theorems are about codes rather than "
            "about node identities.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.code          -- Finset ℕ → ℕ, the bitset code",
            "code: #check Von.kids          -- ℕ → Finset ℕ, the children",
            "code: #check Von.kids_wf       -- recursion on kids terminates",
            "code: #check Von.closure       -- the subtree set of a code",
        ],
    },
    {
        "slug": "bipartite-graph",
        "title": "Bipartite graph",
        "nav": "Bipartite graph",
        "theme": "comb",
        "kicker": "Concept · two columns and the arrows between",
        "short": "A graph whose vertices split into two sides, with every edge going from one side to the other.",
        "lede": "A relation between two types *is* a bipartite graph: draw the left type in one column, the right type "
                "in another, and draw an arrow for each related pair. Degrees then count edges twice, once from each "
                "side — which is the double-counting identity every counting proof here uses.",
        "needs": ["graph", "cardinality", "double-counting"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "a1", "label": "a₁", "rank": 1}, {"id": "a2", "label": "a₂", "rank": 1},
                      {"id": "a3", "label": "a₃", "rank": 1},
                      {"id": "b1", "label": "b₁", "rank": 0}, {"id": "b2", "label": "b₂", "rank": 0},
                      {"id": "b3", "label": "b₃", "rank": 0}],
            "edges": [["a1", "b1"], ["a2", "b2"], ["a3", "b2"], ["a1", "b3"]],
            "steps": [
                {"hl": ["a1"], "cap": "Left vertex a₁ has degree 2 — two arrows leave it."},
                {"hl": ["b1"], "cap": "Right vertex b₁ has degree 1 — one arrow arrives."},
                {"hl": ["a1", "a2", "a3", "b1", "b2", "b3"], "cap": "Degrees on the left sum to 2+1+1 = 4; on the right 1+2+1 = 4. Both count the same four arrows."},
            ],
            "caption": "A relation drawn as two columns. The sum of left degrees and the sum of right degrees are the "
                       "same number, because they are two ways of counting one set of arrows.",
        },
        "body": [
            "p: A relation `R : α → β → Prop` is a bipartite graph: left vertices `α`, right vertices `β`, and an edge "
            "`a — b` whenever `R a b` holds. Nothing is assumed about totality — a left vertex may have any degree, "
            "including zero.",
            "f: leftDeg a  = #{b : R a b}          rightDeg b = #{a : R a b}",
            "h: The identity that does all the work",
            "f: Σ_{a} leftDeg a  =  Σ_{b} rightDeg b  =  #(edges)",
            "p: That is `Von.sum_leftDeg_eq_sum_rightDeg`, and it is [[c:double-counting|double counting]] in its "
            "purest form: one set of pairs, summed by row then by column. From it the library reads off the whole "
            "dictionary of special relations as *degree conditions*:",
            "list: **Function** (each input has exactly one output) ⟺ every left degree is 1 — "
            "`Von.functional_iff_leftDeg`. | "
            "**Injective** ⟺ every right degree is at most 1 — `Von.injective_iff_rightDeg_le_one`. | "
            "**Surjective** ⟺ every right degree is at least 1 — `Von.surjective_iff_rightDeg_pos`. | "
            "**Bijective** ⟺ both, and then the two totals force `#α = #β`.",
            "h: Why bother, when bijections already give cardinality",
            "p: Because the double-counting route produces the *same* conclusion without constructing an inverse — "
            "`Von.card_eq_of_bijective` is proved by computing both sides of the identity as `#α` and `#β`. That is a "
            "different proof of a familiar fact, and having two routes is what makes it reusable in settings where "
            "the inverse is hard to write down.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.leftDeg          -- out-degree, counted as a Finset card",
            "code: #check Von.sum_leftDeg_eq_sum_rightDeg",
            "code: #check Von.functional_iff_leftDeg",
        ],
    },
]
