"""Theorem pages: the edge count and its two extrema."""

THEOREMS = [
    {
        "name": "edgeCount_squeeze",
        "decl": "Von.edgeCount_squeeze",
        "title": "Every set's picture is squeezed between two formulas",
        "nav": "The squeeze",
        "theme": "graphs",
        "kicker": "Theorem · two bounds, both sharp",
        "says": "For every hereditarily finite set, `width − 1 ≤ E ≤ C(width,2)`: the number of membership arrows is at least "
                "one less than the number of vertices, and at most the number of vertex pairs.",
        "concepts": ["width", "graph", "cardinality", "clique", "numeral-zermelo", "numeral-von-neumann"],
        "uses": ["card_tc_le_edgeCount_succ", "edgeCount_le_choose", "edgeCount_eq_sum_setCard",
                 "two_mul_edgeCount_le", "card_tc_le_edgeCount_of_two_le_card"],
        "viz": "edgecount",
        "viz_args": {
            "n": 3, "mode": "both",
            "caption": "The two extreme shapes at width 4: a stack with 3 arrows, a nest with 6. Every set's picture "
                       "has an arrow count in between, and only these two shapes hit the ends.",
        },
        "why": [
            "p: The edge count `E` is the simplest interesting measurement of a set's picture: how many memberships "
            "does the whole closure contain? The library's answer is a **two-sided bracket with sharp constants**, "
            "and both ends are theorems rather than estimates.",
            "f: width − 1  ≤  E  ≤  C(width, 2)",
            "p: The lower end is the spanning-tree bound (a connected graph on `n` vertices needs `n−1` edges); the "
            "upper end is the clique bound (an undirected graph on `n` vertices has at most `C(n,2)` edges). The "
            "content is that the picture is always connected and always simple, so both graph-theoretic facts apply "
            "— and that both are attained, by the two classical encodings of `ℕ`.",
            "p: What makes this more than an inequality is what the extremes are:",
            "list: `E = width − 1` **iff** the set is a [[c:numeral-zermelo|Zermelo numeral]] "
            "([[t:edgeCount_eq_iff_exists_chain|proved both ways]]). | "
            "`E = C(width,2)` **iff** the set is a [[c:numeral-von-neumann|von Neumann numeral]] "
            "([[t:edgeCount_eq_choose_iff|proved both ways]]). | "
            "And the gap in the middle has a meaning: `C(width,2) − E` is half the number of incomparable pairs "
            "([[t:card_incomparable_eq|that is a theorem too]]).",
        ],
        "read": [
            "p: `edgeCount_squeeze` is a conjunction: the lower bound `Von.card_tc_le_edgeCount_succ` (stated as "
            "`width ≤ E + 1` to avoid truncated subtraction) and the upper bound `Von.edgeCount_le_choose` "
            "(stated as `E ≤ width.choose 2`). `E` itself is `Von.edgeCount x h`, the total number of `(member, "
            "container)` pairs in the closure.",
        ],
        "proof": {
            "idea": [
                "p: Both halves are **counting, not graph theory** — which is the programme's recurring method. The "
                "lower bound counts members; the upper bound counts ordered pairs of vertices, split three ways.",
            ],
            "steps": [
                {
                    "t": "Write E as a sum over the closure",
                    "b": [
                        "p: The first move is a change of representation. Instead of counting arrows, count each "
                        "vertex's members and add up:",
                        "f: E(x) = Σ_{v ∈ tc x} |v|        (Von.edgeCount_eq_sum_setCard)",
                        "p: This needs `setCard`, the totalised cardinality, because a sum indexed by "
                        "`{v // v ∈ tc x}` cannot be compared across two different sets otherwise. That "
                        "totalisation is the reason this theorem is three lines rather than four failed attempts.",
                    ],
                },
                {
                    "t": "Lower bound: every vertex but one contributes",
                    "b": [
                        "p: Each vertex `v` in the closure contributes `|v| ≥ 0`, and `|v| = 0` forces `v = ∅` — and "
                        "there is at most one empty set anywhere. So at most one vertex contributes nothing, and the "
                        "other `width − 1` contribute at least 1 each:",
                        "f: E = Σ_{v ∈ tc x} |v|  ≥  width − 1",
                        "p: The `Finset` version of that sentence is `Von.card_tc_le_edgeCount_succ`, and the "
                        "one-`∅`-only fact is why the constant is exactly 1. Equality needs every other vertex to "
                        "have *exactly* one member, which is the Zermelo shape.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "x", "label": "x", "rank": 3},
                                  {"id": "b", "label": "b", "rank": 2},
                                  {"id": "a", "label": "a", "rank": 1},
                                  {"id": "z", "label": "∅", "rank": 0}],
                        "edges": [["a", "x"], ["b", "x"], ["z", "a"], ["a", "b"]],
                        "steps": [
                            {"hl": ["z"], "cap": "∅ contributes 0 members — the only vertex that can contribute nothing, because there is only one empty set."},
                            {"hl": ["a"], "cap": "a = {∅} contributes 1."},
                            {"hl": ["b"], "cap": "b = {{∅}} contributes 1."},
                            {"hl": ["x"], "cap": "x contributes 2. Total E = 0+1+1+2 = 4, and width − 1 = 3, so the floor holds with room to spare."},
                            {"hl": ["x", "b", "a", "z"], "cap": "Equality E = width − 1 would need x itself to have one member. Here it has two, which is exactly why this set is not a Zermelo numeral."},
                        ],
                        "caption": "Where the lower bound comes from: one vertex may be empty, so at most one vertex "
                                   "contributes nothing.",
                    },
                },
                {
                    "t": "Upper bound: three disjoint sets of ordered pairs",
                    "b": [
                        "p: The picture's arrows are ordered pairs `(u, v)` with `u ∈ v`, all living in `tc x × tc x`, "
                        "which has `width²` elements. Split that square into four parts:",
                        "list: `edgePairs` — the membership pairs, of size `E`. | `edgePairsᵀ` — their transposes, "
                        "also of size `E`, because transposition is a bijection. | `diagPairs` — the diagonal, of "
                        "size `width`. | everything else — the incomparable pairs.",
                        "p: The first two are disjoint from each other **because rank strictly decreases along "
                        "membership**: `u ∈ v` and `v ∈ u` would give `rank u < rank v < rank u`. The diagonal is "
                        "disjoint from both because no set is a member of itself. So the three fit inside the "
                        "square:",
                        "f: 2E + width ≤ width²        i.e.  2E ≤ width(width − 1)        i.e.  E ≤ C(width,2)",
                        "p: That is `Von.two_mul_edgeCount_le`, and the binomial form is `Von.edgeCount_le_choose`.",
                    ],
                },
                {
                    "t": "Both ends are attained — by the two encodings of ℕ",
                    "b": [
                        "p: The Zermelo numeral `chain r` has width `r+1` and `E = r`, so it sits on the floor "
                        "(`Von.edgeCount_chain_eq_rank`). The von Neumann numeral `vNum n` has width `n+1` and "
                        "`2E = n(n+1)`, so it sits on the ceiling (`Von.two_mul_edgeCount_vNum`). Nothing else does, "
                        "in either case.",
                        "p: So the inequality is not a loose estimate: it is the exact range, and its endpoints name "
                        "the two classical ways of writing the counting numbers. That coincidence is what the two "
                        "characterisation theorems make precise.",
                    ],
                },
            ],
            "end": [
                "p: **The programme's honest note.** The squeeze itself is the trivial edge range of a comparability "
                "graph, and the extremal families are folklore in the sets-and-graphs literature "
                "(Omodeo–Policriti–Tomescu 2017, and Tomescu's arc counts). `VON-P-010` §8 says so plainly. What the "
                "library contributes is the machine-checked form, the counting proof of the floor, and the "
                "**decomposition of the gap** — that `C(width,2) − E` is half the incomparable pairs, which is the "
                "part with content.",
            ],
        },
        "paper": "VON-P-010",
    },
    {
        "name": "edgeCount_eq_iff_exists_chain",
        "decl": "Von.edgeCount_eq_iff_exists_chain",
        "title": "The floor is exactly the Zermelo numerals",
        "nav": "Floor ⟺ Zermelo",
        "theme": "graphs",
        "kicker": "Theorem · an iff, with a witness family",
        "says": "A hereditarily finite set has `E = width − 1` precisely when it is `chain r` for some `r`: the stacked "
                "singletons `∅, {∅}, {{∅}}, …`.",
        "concepts": ["numeral-zermelo", "width", "graph", "chain", "double-counting"],
        "uses": ["eq_empty_or_singleton_of_edgeCount_eq", "forall_singleton_of_edgeCount_eq",
                 "exists_chain_of_edgeCount_eq", "edgeCount_eq_of_forall_singleton", "edgeCount_chain"],
        "viz": "edgecount",
        "viz_args": {
            "n": 4, "mode": "chain",
            "caption": "The extremal shape: a stack. Every vertex but the bottom has exactly one member, so the arrow "
                       "count is exactly width − 1 — the floor of the squeeze.",
        },
        "why": [
            "p: A bound is only interesting if you know when it is tight. Here the answer is a *unique family indexed "
            "by depth*: at each rank there is exactly one set whose picture is a bare path, and it is the Zermelo "
            "numeral of that rank. So \"the sparsest possible membership structure\" is not a vague shape — it is the "
            "other classical encoding of `ℕ`.",
            "p: This is the theorem that turns an inequality into a classification, and it is the reason "
            "`VON-P-010` can say the two numeral systems are the two extreme set graphs.",
        ],
        "read": [
            "p: The statement is an iff between an equation and an existential: `edgeCount x h = card (tc x h) − 1 ↔ "
            "∃ r, x = chain r`. Note `∃ r`, not `∃ r, rank x = r`: the index is recovered from the set, and the "
            "corollary `Von.eq_of_extremal_same_rank` says exactly one extremal set sits at each rank.",
        ],
        "proof": {
            "idea": [
                "p: Both directions are reductions to a *local* condition on vertices: \"every vertex of the closure "
                "is `∅` or a singleton\". Forward: equality in the sum forces it. Backward: the sum then evaluates "
                "exactly. Then one induction turns that local condition into `x = chain r`.",
            ],
            "steps": [
                {
                    "t": "Equality in the sum means nobody wastes a member",
                    "b": [
                        "p: `E = Σ_{v ∈ tc x} |v|` and the lower bound was `width − 1`, i.e. `E` at least the number "
                        "of vertices that are not the empty set. Equality therefore forces *every* vertex other than "
                        "`∅` to contribute exactly 1:",
                        "f: E = width − 1  ⟹  ∀ v ∈ tc x,  v = ∅ ∨ ∃ w, v = {w}",
                        "p: that is `Von.forall_singleton_of_edgeCount_eq`, with "
                        "`Von.eq_empty_or_singleton_of_edgeCount_eq` as the root-only version. A stronger local form "
                        "is available too: two members at *any* vertex make the bound strict "
                        "(`Von.card_tc_le_edgeCount_of_two_le_card_mem`).",
                    ],
                },
                {
                    "t": "An induction up the stack gives the numeral",
                    "b": [
                        "p: If every vertex has at most one member, the picture is a disjoint union of paths. It "
                        "cannot branch, so starting at the root and following the unique member gives a sequence "
                        "`x = {a₁} = {{a₂}} = ⋯ = {{…∅…}}` — the Zermelo stack. Formally: `x` is `∅` or `{y}` with "
                        "`y` also extremal, so induction on rank produces `r` with `x = chain r` "
                        "(`Von.exists_chain_of_edgeCount_eq`).",
                        "note: The frontier records that the first plan for this direction — \"an arborescence whose "
                        "children are members must be a chain\", with two branches forced to share `∅` — was never "
                        "needed. The equality-in-a-sum argument is one line and avoids the tree theory entirely. "
                        "That is worth knowing as a pattern: **dissolve the structure, do not build it**.",
                    ],
                },
                {
                    "t": "Converse: singleton closures are extremal",
                    "b": [
                        "p: Assume every vertex is empty or a singleton. Then each contributes 0 or 1, and exactly "
                        "one vertex (namely `∅`) contributes 0, so the sum is `width − 1` — "
                        "`Von.edgeCount_eq_of_forall_singleton`. Combined, this gives the iff "
                        "`Von.edgeCount_eq_iff_forall_singleton`, from which the numeral form follows by the previous "
                        "step.",
                    ],
                },
                {
                    "t": "Cross-check by computation",
                    "b": [
                        "p: The result was measured before it was proved: `VON-E-028` enumerated all 65,536 sets below "
                        "rank 5 and found **exactly one** extremal set per rank, with Ackermann codes `0, 1, 2, 4, "
                        "16` — the tower, i.e. `enc (chain r) = T r`. The theorem `extremal_recognised` now states "
                        "that three different invariants pick out the same family at the same index:",
                        "f: E = width − 1  ⟹  x = chain r  ∧  rank x = r  ∧  A x = T r",
                    ],
                },
            ],
            "end": [
                "p: **What this is not.** The statement \"the tree-shaped hereditarily finite sets are exactly the "
                "Zermelo numerals\" is folklore in the sets-as-graphs literature (the frontier records the "
                "attribution, `VON-L-003`). The Lean formalisation, the counting proof of the floor, and the "
                "identification of the extremal family with the code's tower (`extremal_recognised`) are what the "
                "library adds.",
            ],
        },
        "paper": "VON-P-010",
    },
    {
        "name": "edgeCount_eq_choose_iff",
        "decl": "Von.edgeCount_eq_choose_iff",
        "title": "The ceiling is exactly the von Neumann numerals",
        "nav": "Ceiling ⟺ numerals",
        "theme": "graphs",
        "kicker": "Theorem · the harder of the two extremes",
        "says": "`E = C(width,2)` holds precisely when the set is `vNum n` for some `n` — the nested numerals, whose picture "
                "is a complete order. The equivalent form `2E = width(width−1)`, and the profile-refined form that subtracts "
                "the same-rank pairs, hold on the same family.",
        "concepts": ["clique", "numeral-von-neumann", "width", "level-profile", "chain"],
        "uses": ["comparable_of_extremal", "vertex_transitive_of_comparable",
                 "mem_iff_rank_lt_of_comparable", "exists_vNum_of_comparable", "two_mul_edgeCount_vNum",
                 "card_incomparable_eq"],
        "viz": "edgecount",
        "viz_args": {
            "n": 4, "mode": "clique",
            "caption": "The extremal shape at the top: a nest. Every numeral contains every earlier one, so every "
                       "pair of vertices carries an arrow — the maximum possible.",
        },
        "why": [
            "p: The lower extreme was easy to characterise because the family was already in the library. The upper "
            "extreme is the one with content: equality in a *packing* argument is a tight condition, and \"no room "
            "left over\" has to be turned into structure.",
            "p: The mechanism is worth stating before the proof: if `2E + width = width²`, then the three sets "
            "`edgePairs`, `edgePairsᵀ`, `diagPairs` fill the whole square `tc x × tc x`. So every off-diagonal pair "
            "carries an arrow in one direction — the closure is **totally comparable** by `∈`. And a finite set "
            "whose closure is totally comparable by membership is forced to be a numeral: comparability plus "
            "transitivity makes the vertices behave exactly like `0 < 1 < 2 < ⋯`.",
            "p: The library states it in three equivalent forms, which is itself informative:",
            "list: `E = C(width,2) ⟺ ∃ n, x = vNum n` | "
            "`2E = width(width−1) ⟺ ∃ n, x = vNum n` (`Von.two_mul_edgeCount_eq_iff`) | "
            "`2E = width(width−1) − #sameRank ⟺ ∃ n, x = vNum n` — the level-refined form, which is *strictly* sharper "
            "(`Von.two_mul_edgeCount_eq_iff_numeral`) | "
            "`#incomparable = 0 ⟺ ∃ n, x = vNum n` — the zero of the defect scale.",
        ],
        "read": [
            "p: `edgeCount_eq_choose_iff` states the binomial form and concludes `∃ n, x = vNum n`. The forward direction is "
            "`Von.exists_vNum_of_extremal`, the backward is `Von.exists_vNum_unique` + `Von.two_mul_edgeCount_vNum`. "
            "The `2E` form avoids division; the profile-refined form subtracts the same-rank pairs and forces the same family.",
        ],
        "proof": {
            "idea": [
                "p: Four moves: tightness ⟹ total comparability; comparability + the closure property ⟹ every vertex "
                "transitive; transitivity + comparability ⟹ members are the smaller-rank vertices; that ⟹ the "
                "vertex is `vNum` of its own rank count.",
            ],
            "steps": [
                {
                    "t": "Tightness forces every pair to be joined",
                    "b": [
                        "p: The three sets of pairs are disjoint and live in a square of size `width²`. The bound is "
                        "`|edgePairs| + |edgePairsᵀ| + |diag| = 2E + width ≤ width²`. If `2E = width(width−1)` then "
                        "`2E + width = width²`, so the inclusion of sets is an equality of cardinalities, hence an "
                        "equality of sets — no pair is left in the fourth class:",
                        "f: Von.comparable_of_extremal :  ∀ v u ∈ tc x, v ≠ u → u ∈ v ∨ v ∈ u",
                        "p: This is the library's *naming* lesson in action: the same three sets existed as local "
                        "`set` bindings inside the inequality proof, invisible to every other theorem. Naming them "
                        "(`edgePairs`, `edgePairsT`, `diagPairs`, each with a cardinality lemma) turned an inequality "
                        "proof into an equality proof with no new counting.",
                    ],
                },
                {
                    "t": "Comparability makes every vertex transitive",
                    "b": [
                        "p: Take `v` in the closure, `y ∈ v`, `z ∈ y`. All three are in the closure. Comparability "
                        "offers `v ∈ z` as an alternative to `z ∈ v`; but `v ∈ z ∈ y ∈ v` is a membership cycle, "
                        "impossible because rank strictly decreases. So `z ∈ v`:",
                        "f: Von.vertex_transitive_of_comparable",
                    ],
                },
                {
                    "t": "Members are exactly the smaller-rank vertices",
                    "b": [
                        "p: One direction is automatic (`u ∈ v → rank u < rank v`). For the other, comparability "
                        "gives `u ∈ v` or `v ∈ u`; the second is excluded by the rank inequality. So on a comparable "
                        "closure, membership *is* the rank order:",
                        "f: Von.mem_iff_rank_lt_of_comparable",
                        "p: Consequently two vertices of equal rank have the same members, hence are equal by "
                        "[[c:membership|extensionality]] — **one vertex per rank**. That injectivity is what makes "
                        "the index `n` recoverable.",
                    ],
                },
                {
                    "t": "Assemble the numeral",
                    "b": [
                        "p: Let `f v` be the number of vertices of rank below `rank v`. By the previous step, the "
                        "members of `v` are exactly the vertices at lower ranks, so `v` has `f v` members and, being "
                        "transitive, its members are `vNum 0, …, vNum (f v − 1)`. Hence `v = vNum (f v)`; applying "
                        "this at the root gives `x = vNum n` (`Von.exists_vNum_of_comparable`).",
                        "p: The last ingredient is a `Finset ℕ` lemma — a finite downward-closed subset of `ℕ` is an "
                        "initial segment (`Finset.eq_range_of_downwardClosed`, an upstream candidate). So even the "
                        "finish is infrastructure rather than set theory.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "0", "label": "0", "rank": 0}, {"id": "1", "label": "1", "rank": 1},
                                  {"id": "2", "label": "2", "rank": 2}],
                        "edges": [["1", "0"], ["2", "0"], ["2", "1"]],
                        "steps": [
                            {"hl": ["2", "0"], "cap": "Comparability: every pair joined, so 2 ∋ 0."},
                            {"hl": ["2", "1"], "cap": "and 2 ∋ 1, and 1 ∋ 0 — members are exactly the lower ranks."},
                            {"hl": ["0", "1", "2"], "cap": "One vertex per rank, transitive, downward closed: that is vNum 3."},
                        ],
                        "caption": "The forced shape: comparability + transitivity is exactly the numeral pattern.",
                    },
                },
                {
                    "t": "The reverse direction, and the defect reading",
                    "b": [
                        "p: For `vNum n` the closure is `{vNum 0, …, vNum n}`, every pair is comparable, and the arrow "
                        "count is `C(n+1,2) = width(width−1)/2` — so the bound is attained. With "
                        "`Von.card_incomparable_eq`, the same fact reads as: **the defect `C(width,2) − E` is half "
                        "the number of incomparable pairs, and it vanishes exactly on the numerals.**",
                        "p: That reformulation is the useful one: it turns a characterisation of an extremum into a "
                        "scale every set carries. It also answers the question \"does the numeral property descend "
                        "to vertices?\" — no, and better: it is the zero of a global measurement.",
                    ],
                },
            ],
            "end": [
                "p: **Three independent routes to the same family.** The numerals are also characterised by (i) the "
                "closure being a `⊆`-chain, equivalently the code order reflecting inclusion "
                "(`Von.enc_reflects_iff_vNum`); (ii) every vertex being transitive "
                "(`Von.transitive_vertices_iff_vNum`); (iii) the membership matrix being transitive as a relation "
                "(`Von.memMatrix_transitive_iff_numeral`). `VON-P-011` presents the hierarchy as the result: "
                "quantitative → pairwise → elementwise, each weaker as a hypothesis.",
            ],
        },
        "paper": "VON-P-010, VON-P-011",
    },
    {
        "name": "card_incomparable_eq",
        "decl": "Von.card_incomparable_eq",
        "title": "The gap is half the incomparable pairs",
        "nav": "Gap = incomparable",
        "theme": "comb",
        "kicker": "Theorem · giving the deficit a meaning",
        "says": "`C(width,2) − E = ½ · #(incomparable ordered pairs)`. The distance from the clique bound is exactly a count "
                "of pairs of vertices that are not related by `∈` either way.",
        "concepts": ["clique", "double-counting", "level-profile", "width"],
        "uses": ["card_memPairs", "card_incomparablePairs", "card_incomparable_split", "even_card_crossNonEdges",
                 "two_mul_edgeCount_add_sameRank_le"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "x", "label": "x", "rank": 2}, {"id": "a", "label": "a", "rank": 1},
                      {"id": "b", "label": "b", "rank": 1}, {"id": "z", "label": "∅", "rank": 0}],
            "edges": [["a", "x"], ["b", "x"], ["z", "a"]],
            "steps": [
                {"hl": ["a", "b"], "cap": "a and b are both members of x, so neither is a member of the other: an incomparable pair."},
                {"hl": ["b", "z"], "cap": "b and ∅: ∅ ∈ b? No. So another incomparable pair — cross-rank this time."},
                {"hl": ["a", "b", "z", "x"], "cap": "Four vertices, six unordered pairs, three edges. Deficit C(4,2) − 3 = 3, and indeed there are 3 incomparable unordered pairs."},
            ],
            "caption": "The deficit is not an abstract shortfall: each missing arrow is a pair of vertices that cannot "
                       "be compared.",
        },
        "why": [
            "p: \"How far is this set from the maximum?\" is usually answered by a number that means nothing. Here it "
            "has an exact combinatorial meaning, and the proof is a four-way partition of the closure's ordered pairs:",
            "f: #incomparable + 2E + width = width²        (Von.card_incomparablePairs)",
            "f: C(width,2) − E = ½ · #incomparable         (Von.card_incomparable_eq)",
            "p: Four classes, because two distinct vertices can be related one way (`u ∈ v`), the other way "
            "(`v ∈ u`), equal, or neither. The equal ones are the diagonal (`width` pairs), the two membership "
            "classes have `E` pairs each, and the rest are incomparable.",
            "p: With this, the numeral characterisation stops looking like a coincidence: `#incomparable = 0` *is* "
            "total comparability, so \"`E` is maximal\" and \"the closure is a chain under `∈`\" are the same "
            "statement. `VON-E-033` checks both forms on all 65,536 sets below rank 5 with zero violations.",
        ],
        "read": [
            "p: `card_incomparable_eq` is stated with `2 · (C(width,2) − E)` on the right, which avoids division. The "
            "left side is `card incomparablePairs`, a `Finset` of ordered pairs built with a filtered product; the "
            "definitions are `noncomputable def`s because the statement would not elaborate in a `module` file "
            "otherwise.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Two named sets of pairs",
                    "b": [
                        "p: `memPairs` is the set of ordered pairs `(u,v)` with `u ∈ v` inside the closure; "
                        "`incomparablePairs` is the set of distinct pairs unrelated either way. Both are filtered "
                        "products, and their cardinalities are the two numbers in the identity "
                        "(`Von.card_memPairs` says `|memPairs| = E`).",
                    ],
                },
                {
                    "t": "Partition the square",
                    "b": [
                        "p: Every ordered pair `(u,v)` in `tc x × tc x` falls in exactly one class: `u ∈ v`, `v ∈ u`, "
                        "`u = v`, or none of the above. Two of those classes are the membership pairs and their "
                        "transposes — the same `E` each, because transposition is a bijection — and the third is the "
                        "diagonal of size `width`. Adding up the four sizes gives `width²`, and moving terms gives the "
                        "identity.",
                        "p: The only set-theoretic input is that the classes really are disjoint: `u ∈ v` and "
                        "`v ∈ u` cannot both hold, by rank antisymmetry.",
                    ],
                },
                {
                    "t": "Read off the deficit",
                    "b": [
                        "p: From `#incomparable + 2E + width = width²` subtract `width` and halve: "
                        "`#incomparable = 2(C(width,2) − E)`. Both sides are even-counted, which is why the halved "
                        "form is well defined.",
                    ],
                },
                {
                    "t": "Refine by level",
                    "b": [
                        "p: The incomparable pairs split into two **disjoint** classes (`Von.card_incomparable_split`):",
                        "list: `sameRankPairs` — distinct vertices at the *same* rank. Always incomparable, because "
                        "membership strictly lowers rank. | `crossNonEdges` — pairs whose lower-rank vertex is not a "
                        "member of the higher one. Nothing more can go wrong, because the reverse membership is "
                        "impossible.",
                        "p: Both counts are even, by the same fixed-point-free-swap argument "
                        "(`Von.even_card_crossNonEdges`, `Von.even_card_sameRankPairs`). And the same-rank half yields "
                        "a *sharper* bound than the clique bound, since a repeated level costs edges directly:",
                        "f: 2E + #sameRank ≤ width(width−1)        (Von.two_mul_edgeCount_add_sameRank_le)",
                    ],
                },
            ],
            "end": [
                "p: **Where this leads.** Counting is not classification: for a fixed level profile the cross-non-edge "
                "count takes many values. `VON-E-036` shows every profile below rank 5 realises a *contiguous run* of "
                "even counts, which is the programme's one substantive open problem. The parity half is proved; the "
                "interval half is not.",
                "note: The four-way split is the kind of identity that is trivial to say and fiddly to formalise — the "
                "frontier records that the statement could not even be *elaborated* until the filtered products were "
                "wrapped as named definitions. Third occurrence of the same lesson: naming a construction is part of "
                "the theorem.",
            ],
        },
        "paper": "VON-P-011, VON-P-014",
    },
    {
        "name": "even_card_crossNonEdges",
        "decl": "Von.even_card_crossNonEdges",
        "title": "Cross-level incomparability comes in pairs",
        "nav": "Defect is even",
        "theme": "comb",
        "kicker": "Theorem · parity from symmetry",
        "says": "The number of ordered pairs, with the lower vertex not a member of the higher one, is even. Proof: swapping "
                "coordinates is a fixed-point-free involution.",
        "concepts": ["double-counting", "level-profile", "rank"],
        "uses": ["even_card_of_involution", "swap_mem_crossNonEdges", "card_crossNonEdges_eq_two_mul"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "hi", "label": "hi", "rank": 1}, {"id": "lo", "label": "lo", "rank": 0}],
            "edges": [],
            "steps": [
                {"hl": ["lo"], "cap": "Two vertices at different ranks, lo and hi, with no arrow between them."},
                {"hl": ["hi"], "cap": "The ordered pair (lo, hi) is a cross-non-edge."},
                {"hl": ["lo", "hi"], "cap": "Swap it: (hi, lo) is also a cross-non-edge — and no pair is its own swap, so the pairs come in twos."},
            ],
            "caption": "Swap is a symmetry with no fixed point, so the set of cross-non-edges splits into pairs.",
        },
        "why": [
            "p: A parity fact is worth a page because it is *free structure*: it constrains which edge counts are "
            "possible at all, and it was the first evidence for the interval conjecture. The proof is also a model of "
            "the library's method — replace a bespoke forty-line case analysis with one general lemma.",
            "p: The general lemma is `Finset.even_card_of_involution`: if a finset is invariant under an involution "
            "with no fixed point, its cardinality is even. Here the involution is coordinate swap on `tc x × tc x`, "
            "and the set is `crossNonEdges`.",
        ],
        "read": [
            "p: `even_card_crossNonEdges : 2 ∣ card (crossNonEdges x h)`. `crossNonEdges` is the set of ordered pairs "
            "`(u,v)` with `rank u < rank v` and `u ∉ v`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "The symmetry",
                    "b": [
                        "p: Swapping coordinates maps a cross-non-edge to a cross-non-edge "
                        "(`Von.swap_mem_crossNonEdges`) — the rank condition reverses, and non-membership is symmetric "
                        "once the ranks are strictly ordered (the reverse membership is impossible anyway).",
                    ],
                },
                {
                    "t": "No fixed points",
                    "b": [
                        "p: A fixed point would need `rank u < rank u`. So every orbit has exactly two elements, and "
                        "the set is a disjoint union of pairs.",
                    ],
                },
                {
                    "t": "Apply the general lemma",
                    "b": [
                        "p: `Finset.even_card_of_involution` packages the orbit argument once, by strong induction on "
                        "the cardinality: pick a point, delete it and its image, and observe the survivor is still "
                        "invariant. Applied here it gives evenness in one line — replacing a forty-line case "
                        "analysis that the library previously carried.",
                        "p: The quantitative form is stronger and also proved: the count is twice the number of "
                        "*unordered* cross-level pairs, `#crossNon = 2 · #{p : rank p.1 < rank p.2}` "
                        "(`Von.card_crossNonEdges_eq_two_mul`). So the halving in "
                        "[[t:card_incomparable_eq|the defect identity]] is not an accident of arithmetic.",
                    ],
                },
            ],
            "end": [
                "p: **Why the parity is the easy half.** The open question is not *whether* values are even but "
                "*which* even values occur for a fixed level profile. The mechanism there is a single-membership "
                "toggle, which moves the ordered count by exactly 2 — so the conjecture reduces to a connectivity "
                "statement about a configuration space, which no `Finset` cardinality argument can reach. Recording "
                "that obstruction is what made `VON-P-011`'s open list honest.",
            ],
        },
        "paper": "VON-P-011",
    },
    {
        "name": "edgeCount_mono",
        "decl": "Von.edgeCount_mono",
        "title": "Adding members never removes arrows",
        "nav": "E is monotone",
        "theme": "graphs",
        "kicker": "Theorem · a true statement made hard by its representation",
        "says": "If `S ⊆ T` then `E(S) ≤ E(T)`: a superset's picture has at least as many membership arrows.",
        "concepts": ["subset", "width", "cardinality"],
        "uses": ["edgeCount_eq_sum_setCard", "setCard", "card_tc_le_of_subset", "rank_lt_of_reach_of_ne"],
        "why": [
            "p: This looks obvious — a bigger set contains the smaller one, so it cannot have fewer memberships. It "
            "took four attempts, and none of them failed for a mathematical reason. The obstruction was the *shape of "
            "the definition*: `edgeCount` sums over `{v // v ∈ tc x}`, and for two different sets those are different "
            "types. So `E(S)` and `E(T)` could not even be compared by a rewriting lemma.",
            "p: The fix was to add a total function (`Von.setCard`) and restate the edge count as a sum of it. After "
            "that, monotonicity is three `Finset` lemmas. The lesson is recorded in the frontier as the programme's "
            "clearest case of a *representation* problem masquerading as a mathematical one: when a proof stalls on "
            "subtype coercions, ask what total function would remove the dependency.",
        ],
        "read": [
            "p: `edgeCount_mono (h : S ⊆ T) : edgeCount S hS ≤ edgeCount T hT`. Both are `ℕ`. The proof proceeds by "
            "showing the closure of `S` sits inside that of `T`, *except* for the roots, and then comparing the sums "
            "vertex by vertex.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Compare the closures",
                    "b": [
                        "p: If `S ⊆ T` then everything reachable from `S` other than `S` itself is reachable from `T` "
                        "(`Von.Reach.mono_of_ne`): the first step of any non-empty chain lands inside `S`, hence "
                        "inside `T`. So",
                        "f: tc S ∖ {S}  ⊆  tc T ∖ {T}",
                        "p: and `T ∉ tc S`, because a vertex of `tc S` other than `S` has strictly smaller rank while "
                        "`rank S ≤ rank T`. That is an ordinal comparison — `omega` is useless there, which is why "
                        "the proof uses `not_lt.mpr`.",
                    ],
                },
                {
                    "t": "Compare the sums",
                    "b": [
                        "p: With the count written as `Σ_{v ∈ tc} setCard v`, monotonicity is now a statement about "
                        "two sums over nested finsets with pointwise comparable summands. The only care needed is the "
                        "root's own contribution `|S| ≤ |T|`, which holds because `S ⊆ T` (a subset has no more "
                        "elements).",
                        "p: Three `Finset` lemmas: `sum_le_sum_of_subset_of_nonneg`-style reasoning, the subset "
                        "relation above, and `setCard`'s agreement with cardinality on HF sets.",
                    ],
                },
                {
                    "t": "Why the naive route failed four times",
                    "b": [
                        "p: Each earlier attempt tried to compare the two sums directly, and each hit the same wall: "
                        "the index types are `{v // v ∈ tc S hS}` and `{v // v ∈ tc T hT}`, which are not equal, so "
                        "no `Finset.sum_congr` applies. The library's own note calls this \"a dependent representation "
                        "turned a true theorem into a hard one\".",
                        "note: The same defect had already appeared in the library twice: `tc` being a `Finset` "
                        "rather than a set, and `tcVerts` carrying two incompatible `Fintype` instances. The standing "
                        "advice in `RESEARCH_FRONTIER.md` is to check, before proving anything about a new index "
                        "type, that sums over it reduce to sums over its underlying finset.",
                    ],
                },
            ],
            "end": [
                "p: **What it is good for.** Monotonicity is the rung that makes `E` a *usable* measurement under "
                "inclusion: it says the edge count is a monotone function on the lattice of sets, so it can serve as "
                "a potential function. The frontier notes that its strictness is not automatic — `E` can stay equal "
                "under a proper inclusion — and that this is the one place where a proved non-strict inequality "
                "licenses nothing about strictness (`VON-C-000074`).",
            ],
        },
        "paper": "VON-P-010",
    },
]
