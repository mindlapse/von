"""Theorem pages: depth, the collapse, ordinals, and the operational numerals."""

THEOREMS = [
    {
        "name": "memChain_iff",
        "decl": "ZFSet.memChain_iff",
        "title": "Rank is the length of the longest membership chain",
        "nav": "Rank = longest chain",
        "theme": "sets",
        "kicker": "Theorem · depth, measured by a witness",
        "says": "A set contains a strictly descending chain of `n` memberships exactly when `n ≤ rank x`. So the rank is the "
                "supremum of the chain lengths — for finite sets, the length of the longest chain.",
        "concepts": ["rank", "chain", "membership", "well-founded"],
        "uses": ["memChain_height", "exists_upChain", "exists_chain_of_edgeCount_eq"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "c", "label": "c", "rank": 3}, {"id": "b", "label": "b", "rank": 2},
                      {"id": "a", "label": "a", "rank": 1}, {"id": "z", "label": "∅", "rank": 0}],
            "edges": [["a", "b"], ["b", "c"], ["z", "a"]],
            "steps": [
                {"hl": ["z"], "cap": "A chain of length 1: ∅ alone, inside a."},
                {"hl": ["a", "z"], "cap": "Length 2: ∅ ∈ a. So rank c ≥ 1."},
                {"hl": ["b", "a", "z"], "cap": "Length 3: ∅ ∈ a ∈ b. So rank c ≥ 2."},
                {"hl": ["c", "b", "a", "z"], "cap": "Length 4: ∅ ∈ a ∈ b ∈ c. The chain stops here, so rank c = 3."},
            ],
            "caption": "Rank is what a chain certifies. You never compute a supremum over an infinite set — you exhibit "
                       "a chain, and the rank is the longest one available.",
        },
        "why": [
            "p: `rank` is defined as `1 + max{rank y : y ∈ x}` — a recursion that mentions a supremum. This theorem "
            "gives the same number a *witness form*, and witness forms are what proofs can use:",
            "f: ZFSet.MemChain x n   (a chain x ∋ a₁ ∋ ⋯ ∋ aₙ)   ⟺   n ≤ rank x",
            "p: Two directions, both used constantly. To *lower*-bound a rank you build a chain. To *upper*-bound it "
            "you show that a longer chain would descend forever, which well-foundedness forbids.",
            "p: The library's most-reused move is an instance: to know that a vertex of the closure has smaller rank "
            "than the root, you exhibit the membership step. `Von.rank_lt_of_mem_tc_of_ne` is that sentence, and it "
            "is what makes the matrix-rank argument (`Von.not_mem_of_mem_tc`) work without any ordinal arithmetic.",
        ],
        "read": [
            "p: Note the exact form: `MemChain x n ↔ (n : Ordinal) ≤ rank x`. Not equality — the rank is the "
            "*supremum*, so every shorter chain also exists (truncate one). For a finite set the supremum is attained, "
            "which is `Von.exists_chain_height` for the graph version.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Chain ⟹ rank bound, by induction on the chain",
                    "b": [
                        "p: A chain of length `n+1` is a chain of length `n` inside some member `y ∈ x`. By induction "
                        "`n ≤ rank y`, and `rank y < rank x` because `y ∈ x`. Composing: `n < rank x`, i.e. "
                        "`n + 1 ≤ rank x`.",
                        "f: MemChain x (n+1)  ⟹  MemChain y n  ∧  rank y < rank x  ⟹  n+1 ≤ rank x",
                        "p: The step uses the successor on ordinals, which is why the statement is phrased with "
                        "`Order.succ` and `(n : Ordinal)` rather than with natural-number arithmetic.",
                    ],
                },
                {
                    "t": "Rank bound ⟹ chain exists",
                    "b": [
                        "p: The converse is where the supremum definition is spent. If `n ≤ rank x` then `rank x > 0`, "
                        "so `x` has a member whose rank is at least `n − 1` — otherwise the maximum over members would "
                        "be too small, contradicting the definition of rank as a supremum. That member contains a "
                        "chain of length `n−1` by induction, and prepending the step gives the chain.",
                        "note: The member-selection step is `ZFSet.lt_rank_iff`: `o < rank x ↔ ∃ y ∈ x, o ≤ rank y`. "
                        "The frontier records that the first proposed proof of a later theorem failed exactly here — "
                        "it assumed `b.toZFSet ⊆ v` with `b.toZFSet ∉ v` was a contradiction, which it is not. The fix "
                        "was this lemma, and the lesson recorded was: **a missing library lemma is not a missing "
                        "idea**.",
                    ],
                },
                {
                    "t": "Why the witness form matters downstream",
                    "b": [
                        "p: Three later theorems take this shape directly. `Von.chain_le_rank` turns a chain into matrix "
                        "rank. `Von.exists_upChain` turns a chain into an actual function `ℕ → ZFSet`, which is what a "
                        "`Finset`-based proof needs. And `Von.exists_chain_of_edgeCount_eq` uses the extremal case to "
                        "force the numeral shape.",
                        "p: Without the witness form, each of those would have to re-derive \"a deep set has a long "
                        "chain\" from the supremum definition — which is precisely the re-derivation the theorem "
                        "index exists to prevent.",
                    ],
                },
            ],
            "end": [
                "p: **The graph statement.** The same fact appears twice more in graph language: "
                "`Von.memChain_height` (height is realised by an actual chain) and `Von.height_eq_rank` (the graph's "
                "height equals the set's rank, vertex by vertex). Those are on the next page.",
            ],
        },
        "paper": "VON-P-001, VON-P-005",
    },
    {
        "name": "height_eq_rank",
        "decl": "Von.height_eq_rank",
        "title": "The picture's height is the set's rank",
        "nav": "height = rank",
        "theme": "graphs",
        "kicker": "Theorem · an exact transport, not a bound",
        "says": "For every vertex of the membership graph, the graph height of that vertex equals the set rank of the set it "
                "names. In particular the whole picture's height is the root's rank.",
        "concepts": ["rank", "membership-graph", "digraph", "mostowski"],
        "uses": ["height_le_rank", "rank_le_height", "height_tcRoot", "sup_height_eq_tcRoot", "memChain_height"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "x", "label": "x", "rank": 3}, {"id": "a", "label": "a", "rank": 2},
                      {"id": "b", "label": "b", "rank": 1}, {"id": "z", "label": "∅", "rank": 0}],
            "edges": [["a", "x"], ["b", "a"], ["z", "b"]],
            "steps": [
                {"hl": ["z"], "cap": "Height of ∅ in the graph: no predecessors, so 0. And rank ∅ = 0."},
                {"hl": ["b"], "cap": "Height of b: one edge down to ∅, so 1. rank b = 1."},
                {"hl": ["a"], "cap": "Height of a: 2. rank a = 2."},
                {"hl": ["x"], "cap": "Height of x: 3, which is the picture's height and rank x."},
            ],
            "caption": "Height and rank agree vertex by vertex, not merely as bounds. Slide the steps to see the "
                       "longest path from each vertex.",
        },
        "why": [
            "p: A bound in each direction would be enough for most purposes, but the library proves **equality**, and "
            "the reason is that both numbers satisfy the same recursion:",
            "f: height v = 1 + max{height u : u → v}        rank a = 1 + max{rank y : y ∈ a}",
            "p: Same recursion, same base case (`∅` has no members, a source has no predecessors), and both are "
            "well-founded — so the functions agree by uniqueness of well-founded recursion. That argument is why "
            "the theorem is short despite being structural.",
            "p: Without it, \"depth\" would be two different measurements that happen to be comparable, and every "
            "transfer would need a lemma. With it, nilpotency can be proved on the graph side and stated on the set "
            "side.",
        ],
        "read": [
            "p: Stated vertex by vertex over the canonical closure: `(height (tcGraph_wf x h) v : Ordinal) = rank (v : "
            "ZFSet)`. The two halves are `Von.height_le_rank` and `Von.rank_le_height`; the graph-wide corollary is "
            "`Von.sup_height_eq_tcRoot`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Height ≤ rank, by well-founded induction",
                    "b": [
                        "p: A predecessor of `v` is a member of `v` (`tcGraph` is membership), and members have "
                        "strictly smaller rank, so the induction hypothesis applies: the height of each predecessor is "
                        "its rank, hence below `rank v`. Taking the max gives `height v ≤ rank v`.",
                        "f: Von.height_le_rank",
                    ],
                },
                {
                    "t": "Rank ≤ height: find the member of maximal rank",
                    "b": [
                        "p: This direction needs the supremum to be attained. Among the finitely many members of `v`, "
                        "pick one whose rank is maximal; its rank is `rank v − 1` by the definition of rank as a "
                        "supremum on a finite set. By induction its height is its rank, so `height v ≥ rank v − 1 + 1`.",
                        "p: That is `Von.rank_le_height`, and its only content is finiteness — without it the "
                        "supremum need not be attained and the equality can fail.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "v", "label": "v", "rank": 2}, {"id": "m", "label": "max member", "rank": 1},
                                  {"id": "z", "label": "∅", "rank": 0}],
                        "edges": [["m", "v"], ["z", "m"]],
                        "steps": [
                            {"hl": ["m"], "cap": "Among v's members, one has maximal rank — finiteness guarantees it exists."},
                            {"hl": ["m", "v"], "cap": "That member's height is its rank by induction, and it is one below rank v."},
                            {"hl": ["v", "m"], "cap": "So v's height is one more: equal to rank v."},
                        ],
                        "caption": "The supremum is attained because the member set is finite.",
                    },
                },
                {
                    "t": "Read the statement graph-wide",
                    "b": [
                        "p: Applying the equality at the root gives the headline form: the maximum height over the "
                        "canonical membership graph is `rank x`, attained at the root "
                        "(`Von.sup_height_eq_tcRoot`, `Von.height_tcRoot`). And `Von.memChain_height` supplies the "
                        "witness: there is an actual chain realising that height.",
                        "p: The transfer then reads off as one line: the graph's tallest path is the set's rank, and a "
                        "matrix power along paths vanishes exactly when the exponent exceeds it.",
                    ],
                },
            ],
            "end": [
                "p: **What this is an instance of.** The same pattern — prove at the graph level, transport by "
                "equality of recursions — recurs in `Von.height_add_depthP_le` for the interned-tree layer. The "
                "frontier's advice is to look for a shared recursion before writing a second induction.",
            ],
        },
        "paper": "VON-P-003, VON-P-005",
    },
    {
        "name": "mem_collapse",
        "decl": "Von.mem_collapse",
        "title": "Membership in a collapse is the edge relation",
        "nav": "Collapse ⟹ membership",
        "theme": "graphs",
        "kicker": "Theorem · the dictionary, one direction",
        "says": "For a well-founded graph, a set `y` is a member of the collapse of `a` exactly when `y` is the collapse of "
                "some predecessor of `a`.",
        "concepts": ["mostowski", "well-founded", "membership-graph", "extensionality"],
        "uses": ["collapse", "collapse_injective", "collapse_memGraph", "rootedIso_iff_collapse_eq"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "p", "label": "p", "rank": 2}, {"id": "q", "label": "q", "rank": 1},
                      {"id": "z", "label": "z", "rank": 0}],
            "edges": [["q", "p"], ["z", "q"]],
            "steps": [
                {"hl": ["z"], "cap": "z has no predecessors: collapse z = ∅."},
                {"hl": ["q"], "cap": "collapse q = {collapse z} = {∅}."},
                {"hl": ["p", "q"], "cap": "The members of collapse p are the collapses of p's predecessors — here just collapse q = {∅}."},
            ],
            "caption": "The collapse is computed bottom-up, and membership in the result is exactly the edge relation of "
                       "the original.",
        },
        "why": [
            "p: A graph is a picture; a set is a bracket expression. The collapse is the translation between them, and "
            "this theorem is the half that says the translation is faithful on membership:",
            "f: y ∈ collapse a   ↔   ∃ c, c → a and collapse c = y",
            "p: With the other half — injectivity on extensional graphs — the collapse becomes an isomorphism onto its "
            "image. And with `Von.collapse_memGraph` (collapsing a set's own membership graph returns the set) it is a "
            "round trip. Those three together are the finite Mostowski collapse theorem.",
            "p: The library also proves the sharper structural form: two rooted graphs have the same collapse at the "
            "root **iff** they are rooted-isomorphic (`Von.rootedIso_iff_collapse_eq`). So the collapse classifies, "
            "not merely maps.",
        ],
        "read": [
            "p: Stated for an arbitrary well-founded `E : α → α → Prop`: `y ∈ collapse hwf a ↔ ∃ c, E c a ∧ collapse "
            "hwf c = y`. It is `simp`-shaped — the defining equation of the collapse, oriented for rewriting.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Unfold the definition",
                    "b": [
                        "p: `collapse a` is defined as `{collapse c : c → a}` — the material set of the collapses of "
                        "the predecessors. So `y ∈ collapse a` unfolds to \"`y` is one of those collapses\", which is "
                        "exactly the right-hand side.",
                        "note: The definition is by well-founded recursion, so \"unfold\" is legitimate only because "
                        "the relation is well-founded. That is the hypothesis the statement carries.",
                    ],
                },
                {
                    "t": "Injectivity needs extensionality",
                    "b": [
                        "p: `Von.collapse_injective` says distinct vertices have distinct collapses — **provided** "
                        "distinct vertices have distinct predecessor sets. Without that, two vertices with identical "
                        "incoming edges collapse to the same set. The stepper on the "
                        "[[c:mostowski|Mostowski page]] shows the collision explicitly.",
                    ],
                },
                {
                    "t": "The round trip",
                    "b": [
                        "p: Take a hereditarily finite set `x`, build its membership graph on `tc x`, and collapse. You "
                        "get `x` back:",
                        "f: Von.collapse_memGraph :  collapse (memGraph x h) = x",
                        "p: That is the finite Mostowski theorem, and it is what licenses every picture drawn on this "
                        "site: the drawing is not an illustration of the set, it *is* the set with its vertices "
                        "named canonically.",
                    ],
                },
            ],
            "end": [
                "p: **Why a set-theorist cares.** Mostowski's collapse is usually a theorem about well-founded "
                "*models* of set theory. Here it is used in the finite case as an engineering tool: it makes the "
                "graph representation and the bracket representation interchangeable, so a theorem can be proved on "
                "whichever side is cheaper and transported. `Documentation/Bridges.md` lists it as one of the seven "
                "bridges, with what it preserves (membership, and rooted isomorphism) and what it loses (nothing, "
                "given extensionality).",
            ],
        },
        "paper": "VON-P-001",
    },
    {
        "name": "enc_reflects_iff_isOrdinal",
        "decl": "Von.enc_reflects_iff_isOrdinal",
        "title": "When the numeric order means inclusion",
        "nav": "Order reflection",
        "theme": "codes",
        "kicker": "Theorem · the exact repair of a broken dictionary row",
        "says": "On the closure of a set `x`, comparing codes numerically gives inclusion exactly when `x` is a hereditarily "
                "finite ordinal. Off the ordinals the implication fails, with an explicit counterexample.",
        "concepts": ["ordinal", "subset", "ackermann-code", "numeral-von-neumann", "chain"],
        "uses": ["enc_reflects_iff_vNum", "reflects_iff_chain", "ordinal_subset_iff_code_le",
                 "subset_chain_of_isOrdinal", "isOrdinal_of_mem_tc"],
        "viz": "codebits",
        "viz_args": {
            "S": [[]], "T": [[], [[]]], "bits": 6,
            "caption": "The counterexample lives in two bits: S = {∅} has code 1, T = {{∅}} has code 2, so 1 ≤ 2 — but "
                       "S ⊄ T. Numeric order is not inclusion.",
        },
        "why": [
            "p: This is the theorem that closes a hole the library found early and could not at first repair. The code "
            "is monotone for inclusion (`S ⊆ T → A S ≤ A T`), but the converse fails: `A {∅} = 1 ≤ 2 = A {{∅}}` while "
            "`{∅} ⊄ {{∅}}`. So \"smaller code\" does not mean \"smaller set\".",
            "p: The right characterisation turns out not to be about pairs of sets but about *families*: the numeric "
            "order reflects inclusion on a family exactly when the family is totally ordered by inclusion "
            "(`Von.reflects_iff_chain`). The ordinal version is the cleanest instance, and it is an iff:",
            "f: (∀ u v ∈ tc x, A u ≤ A v → u ⊆ v)   ↔   x is an ordinal",
            "p: The reason is structural. For an ordinal, `rank x` *is* `x` (Mathlib's "
            "`ZFSet.IsOrdinal.toZFSet_rank_eq`), so a finite ordinal is a numeral, and on numerals both `⊆` and `≤` "
            "reduce to `≤` of indices. Equality of the two orders is then immediate.",
        ],
        "read": [
            "p: The statement compares codes *within the closure*, using `encTC x h` — the code restricted to the "
            "canonical vertex set. The hypothesis quantifies over pairs of vertices: if `A u ≤ A v` then `u ⊆ v`. The "
            "conclusion is `x.IsOrdinal`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Ordinal ⟹ reflection",
                    "b": [
                        "p: If `x` is an ordinal then every vertex of its closure is an ordinal too "
                        "(`Von.isOrdinal_of_mem_tc`), and a finite ordinal is a von Neumann numeral. On numerals, "
                        "`vNum m ⊆ vNum n ↔ m ≤ n` and `A (vNum m) ≤ A (vNum n) ↔ m ≤ n`, so the two comparisons "
                        "coincide:",
                        "f: Von.ordinal_subset_iff_code_le",
                    ],
                },
                {
                    "t": "Reflection ⟹ the closure is a ⊆-chain",
                    "b": [
                        "p: Suppose the closure reflects. Take any two vertices `u`, `v`. Their codes are comparable "
                        "numbers, so (say) `A u ≤ A v`, and reflection gives `u ⊆ v`. Hence any two vertices are "
                        "comparable by inclusion: the closure is a `⊆`-chain.",
                        "p: That is exactly the general characterisation `Von.reflects_iff_chain`, so the ordinal "
                        "statement is the special case where a `⊆`-chain closure forces ordinality.",
                    ],
                },
                {
                    "t": "A ⊆-chain closure is an ordinal",
                    "b": [
                        "p: This is the hard direction, and it took the library six iterations. The route that worked "
                        "is: on a `⊆`-chain closure, every vertex is transitive "
                        "(`Von.transitive_of_chain`) — because if `v ⊆ y` and `y ∈ v` then `y ∈ y`, which rank forbids "
                        "— and then one shows `v = (rank v).toZFSet` for every vertex "
                        "(`Von.eq_rank_toZFSet_of_chain`), which is both ordinality and numeralhood at once.",
                        "p: Two shortcuts were tried and recorded as failures. One used "
                        "`IsOrdinal.toZFSet_rank_eq` directly, which is circular: that lemma *requires* ordinality. "
                        "The measurement that \"confirmed\" it (`VON-E-039`) could not have detected the circularity. "
                        "The recorded rule: **a measured equivalence is not a proof step; a lemma's hypotheses matter "
                        "more than its conclusion.**",
                    ],
                },
                {
                    "t": "The counterexample, for honesty",
                    "b": [
                        "p: The theorem is an iff, so it also says: if `x` is not an ordinal, there are two vertices "
                        "whose codes are numerically ordered but which are incomparable by inclusion. The smallest "
                        "witness is `x = {{∅}}`, whose closure is `{{{∅}}, {∅}, ∅}` — codes `2, 1, 0` — and `{∅}` has "
                        "the smaller code but is not a subset of `{{∅}}`.",
                        "p: `Von.reflects_iff_eq_empty` sharpens the failure: a *single* nonempty set reflects the "
                        "order against every set only if it is empty. So no nonempty set passes the one-sided test — "
                        "the reflection property is inherently about families, not individual sets.",
                    ],
                },
            ],
            "end": [
                "p: **Status of the attribution.** Mathlib already has `IsOrdinal.toZFSet_rank_eq` and "
                "`isOrdinal_iff_mem_range_toZFSet`, which make three of the four statements here corollaries. What is "
                "the library's own is the bridge to `vNum` and the `enc`-reflection form, because `enc` is not "
                "Mathlib's object. `VON-P-011` §7 says exactly this.",
            ],
        },
        "paper": "VON-P-011, VON-P-002",
    },
    {
        "name": "transitive_vertices_iff_vNum",
        "decl": "Von.transitive_vertices_iff_vNum",
        "title": "Three faces of the von Neumann numerals",
        "nav": "Every vertex transitive",
        "theme": "ordinals",
        "kicker": "Theorem · the weakest hypothesis that still works",
        "says": "A hereditarily finite set is a von Neumann numeral exactly when **every vertex** of its closure is a "
                "transitive set. No comparability condition is needed: the hypothesis has no order in it at all.",
        "concepts": ["numeral-von-neumann", "transitive-set", "level-profile", "clique"],
        "uses": ["exists_vNum_of_transitive_vertices", "eq_of_transitive_vertices", "eq_of_downward_same_rank",
                 "eq_range_of_downwardClosed", "memMatrix_transitive_iff_numeral"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "2", "label": "2", "rank": 2}, {"id": "1", "label": "1", "rank": 1},
                      {"id": "0", "label": "0", "rank": 0}],
            "edges": [["1", "2"], ["0", "2"], ["0", "1"]],
            "steps": [
                {"hl": ["0"], "cap": "∅ is transitive: it has no members, so there is nothing to escape."},
                {"hl": ["1", "0"], "cap": "1 = {∅} is transitive: its only member is ∅, whose members are none."},
                {"hl": ["2", "1", "0"], "cap": "2 = {0,1} is transitive: 1's member 0 is also in 2."},
                {"hl": ["0", "1", "2"], "cap": "Every vertex transitive — and the set is vNum 3. Conversely, any set with every vertex transitive has this shape."},
            ],
            "caption": "Transitivity, checked vertex by vertex, is enough to force the numeral. No pairwise comparison "
                       "appears in the statement.",
        },
        "why": [
            "p: There are now three equivalent characterisations of the numerals, and they form a **hierarchy of "
            "hypothesis strength**. The library treats the hierarchy as the result, because it tells you which form to "
            "use when transporting the numerals to another setting:",
            "list: **Quantitative**: `E = C(width,2)` — a count, needs the whole graph. | "
            "**Pairwise**: the closure is a `⊆`-chain (equivalently, the code order reflects inclusion) — a condition "
            "on pairs. | "
            "**Elementwise**: every vertex is transitive — no comparison at all, so it can be checked one vertex at a "
            "time.",
            "p: The last is the striking one: transitivity of a single set is a *local* property (all its members are "
            "subsets of it), so the characterisation has no global order condition in it. `VON-P-011` presents the "
            "hierarchy as the main contribution of that paper.",
        ],
        "read": [
            "p: `transitive_vertices_iff_vNum (h : HF x) : (∀ v ∈ tc x, v.IsTransitive) ↔ ∃ n, x = vNum n`. Both "
            "directions are in the library: `Von.exists_vNum_of_transitive_vertices` and "
            "`Von.eq_of_transitive_vertices` (uniqueness at a rank).",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Numerals have transitive vertices",
                    "b": [
                        "p: Every vertex of `tc (vNum n)` is a smaller numeral (`Von.mem_tc_vNum`), and every numeral "
                        "is transitive (`Von.vNum_transitive`). That is the easy direction, and it is three lines.",
                    ],
                },
                {
                    "t": "The converse: the index set is downward closed",
                    "b": [
                        "p: Suppose every vertex is transitive. Induct on rank. For a vertex `v`, its members are "
                        "transitive sets of smaller rank, hence numerals by induction. So `v = {vNum k : k ∈ M}` for "
                        "some finite set `M` of indices. Transitivity of `v` says every member of a member is a "
                        "member, i.e. `M` is **downward closed**: `k ∈ M` and `j < k` imply `j ∈ M`.",
                        "f: M downward closed in ℕ   ⟹   M = {0, 1, …, |M| − 1}",
                        "p: That last step is `Finset.eq_range_of_downwardClosed`, an upstream candidate lemma. With "
                        "it, `v = vNum (|M|)` — because a numeral is exactly the set of all smaller numerals. Applying "
                        "this at the root concludes `x = vNum n`.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "M", "label": "M = {0,1,2}", "rank": 1}, {"id": "3", "label": "3", "rank": 0}],
                        "edges": [["M", "3"]],
                        "steps": [
                            {"hl": ["M"], "cap": "The index set M of a vertex's members, downward closed."},
                            {"hl": ["3", "M"], "cap": "A downward-closed finite set of indices is an initial segment — here {0,1,2}."},
                            {"hl": ["M", "3"], "cap": "So the vertex is exactly the set of numerals below |M|, i.e. vNum |M|."},
                        ],
                        "caption": "The only combinatorial input: a finite downward-closed set of naturals is an "
                                   "initial segment.",
                    },
                },
                {
                    "t": "Uniqueness, and the matrix form",
                    "b": [
                        "p: `Von.eq_of_transitive_vertices` adds uniqueness: at most one set of each rank has a "
                        "transitive closure, and it is `vNum r`. So `VON-E-041`'s measurement — only 5 of 65,536 sets "
                        "below rank 5, exactly the numerals — is a theorem with its uniqueness half explicit.",
                        "p: The same statement transfers to the matrix: a 0/1 matrix is *transitive as a relation* "
                        "exactly on the numerals (`Von.memMatrix_transitive_iff_numeral`). So the elementwise "
                        "hypothesis can be checked on the matrix, which is the form a computation would use.",
                    ],
                },
            ],
            "end": [
                "p: **How the weakening was found.** Not by trying to weaken it. `VON-E-041` reported that exactly 5 "
                "sets below rank 5 have all vertices transitive, and that they are the numerals — a suspiciously "
                "small number. The experiment suggested looking for a weaker hypothesis, which produced this theorem. "
                "The frontier records the order as theorem → experiment → *better theorem*, unusual enough to be "
                "worth remembering.",
            ],
        },
        "paper": "VON-P-011",
    },
    {
        "name": "vNum_union",
        "decl": "Von.vNum_union",
        "title": "Union of numerals is the larger one",
        "nav": "∪ on numerals",
        "theme": "ordinals",
        "kicker": "Theorem · what set operations compute",
        "says": "`vNum m ∪ vNum n = vNum (max m n)` and `vNum m ∩ vNum n = vNum (min m n)`. Union and intersection on numerals "
                "compute maximum and minimum — but no set operation computes addition.",
        "concepts": ["numeral-von-neumann", "union-intersection", "ordinal"],
        "uses": ["vNum_subset_iff", "vNum_inter", "vNum_iterate_succ", "vNum_diff_numeral_iff", "vNum_mem_iff"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "a", "label": "vNum 2", "rank": 2}, {"id": "b", "label": "vNum 3", "rank": 3},
                      {"id": "u", "label": "union", "rank": 4}],
            "edges": [["a", "b"], ["b", "u"], ["a", "u"]],
            "steps": [
                {"hl": ["a", "b"], "cap": "vNum 2 is contained in vNum 3: nesting means inclusion is the index order."},
                {"hl": ["u", "b"], "cap": "So their union is just the larger one, vNum 3 = vNum (max 2 3)."},
                {"hl": ["u", "a"], "cap": "And their intersection is the smaller, vNum 2 = vNum (min 2 3)."},
            ],
            "caption": "Union is max, intersection is min. The numerals embed (ℕ, ≤, max, min) into the set operations.",
        },
        "why": [
            "p: This is the *operational* counterpart of the quantitative story about numerals. It asks not what a "
            "numeral's graph looks like but what the set operations *compute* on the family:",
            "f: Von.vNum_union :  vNum m ∪ vNum n = vNum (max m n)",
            "f: Von.vNum_inter :  vNum m ∩ vNum n = vNum (min m n)",
            "p: So `(ℕ, ≤, max, min)` embeds exactly into `(sets, ⊆, ∪, ∩)` restricted to the numerals. Inclusion is "
            "the index order (`vNum_subset_iff`), union is max, intersection is min — the numerals form a sublattice.",
            "p: Addition is the exception, and the exception is informative: no binary operation among `∪, ∩, ∖` "
            "computes `+`, because `∪` computes `max`. Addition is realised only by *iterating* the successor "
            "`x ↦ insert x x` (`Von.vNum_iterate_succ`). That is the ordinal fact that union is max while ordinal "
            "addition concatenates order types.",
        ],
        "read": [
            "p: `vNum_union (m n : ℕ) : vNum m ∪ vNum n = vNum (max m n)`. The companion row is `vNum_inter`. The "
            "negative rows are `vNum_diff_numeral_iff` (a difference is a numeral only in degenerate cases) and the "
            "Zermelo counterparts on [[t:chain_union_not_chain|the next page]].",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Inclusion is the index order",
                    "b": [
                        "p: First note `vNum m ⊆ vNum n ↔ m ≤ n` (`Von.vNum_subset_iff`). Both directions are immediate "
                        "from `vNum_mem_iff`: the members of `vNum n` are exactly `vNum j` for `j < n`.",
                    ],
                },
                {
                    "t": "Union: take the larger",
                    "b": [
                        "p: If `m ≤ n` then `vNum m ⊆ vNum n`, so the union is `vNum n = vNum (max m n)`. The other "
                        "case is symmetric. The proof is one `max` case-split plus the subset lemma, and no member "
                        "of either set has to be inspected individually.",
                    ],
                },
                {
                    "t": "Intersection: take the smaller, and difference fails",
                    "b": [
                        "p: The same argument gives `min`. Difference is where the lattice stops being a lattice: for "
                        "`0 < n < m`, `vNum m ∖ vNum n` is the interval `{vNum n, …, vNum m−1}` — nonempty but with no "
                        "bottom, so not a numeral (`Von.vNum_diff_numeral_iff`). The missing complement is literally "
                        "an interval of numerals, which connects this row to the programme's open realisability "
                        "question.",
                    ],
                },
                {
                    "t": "Addition is iteration, not an operation",
                    "b": [
                        "p: `Von.vNum_iterate_succ` says `k` applications of `x ↦ insert x x` to `vNum n` give "
                        "`vNum (n+k)`. So addition is present, but as an iteration of the successor rather than as a "
                        "binary set operation. This is the exact point where the numeral family differs from the "
                        "integers under `+`: no `∪`, `∩`, `∖` combination will do it.",
                        "p: `VON-P-012` §2 isolates the mechanism: an **existential** membership lemma "
                        "(`vNum_mem_iff`, \"`v ∈ vNum n` iff some `j < n` ...\") describes a nested family, and every "
                        "row of the table follows from that shape. The Zermelo family has an **equational** one "
                        "(`mem_chain`), and every row comes out opposite.",
                    ],
                },
            ],
            "end": [
                "p: **No novelty claimed.** The numerals are classical and this table is folklore in ordinal "
                "arithmetic. What the library adds is the complete machine-checked table — including the negative "
                "rows, which are usually omitted — and the shape-based explanation that predicts them.",
            ],
        },
        "paper": "VON-P-012",
    },
    {
        "name": "chain_union_not_chain",
        "decl": "Von.chain_union_not_chain",
        "title": "The Zermelo numerals support no binary operation",
        "nav": "No operation on chain",
        "theme": "ordinals",
        "kicker": "Theorem · a family with nothing to compute",
        "says": "The union of two distinct nonempty Zermelo numerals is never a Zermelo numeral; the same holds for "
                "difference and symmetric difference, and intersection only degenerately.",
        "concepts": ["numeral-zermelo", "union-intersection", "chain"],
        "uses": ["mem_chain", "chain_inter_eq", "chain_diff_eq", "chain_sdiff_eq", "chain_subset_iff"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "a", "label": "chain 2", "rank": 2}, {"id": "b", "label": "chain 3", "rank": 3},
                      {"id": "u", "label": "chain 2 ∪ chain 3", "rank": 4}],
            "edges": [["a", "b"], ["a", "u"], ["b", "u"]],
            "steps": [
                {"hl": ["a", "b"], "cap": "chain 2 = {{∅}} and chain 3 = {{{∅}}} are distinct and neither contains the other."},
                {"hl": ["u", "a", "b"], "cap": "Their union has two members — {∅} and {{∅}} — so it is not a singleton."},
                {"hl": ["u"], "cap": "Every nonempty Zermelo numeral is a singleton, so this union is not one of them."},
            ],
            "caption": "The whole proof is one line: nonempty Zermelo numerals are singletons, and a two-member set is "
                       "not a singleton.",
        },
        "why": [
            "p: This is a negative result, and the library's habit is to state those as carefully as the positive "
            "ones. Across the four standard binary operations, **no operation maps two distinct nonempty Zermelo "
            "numerals to a Zermelo numeral** — except intersection, which returns `∅` degenerately.",
            "f: chain m ∪ chain n  ≠ chain k        (m, n ≠ 0, m ≠ n)",
            "p: Compare the von Neumann table, where `∪` is `max` and `∩` is `min` and both stay in the family. The "
            "contrast is the point: the two encodings of `ℕ` differ not in which numbers they name but in what "
            "structure the set operations can see.",
            "p: And the reason is one line, which is why this theorem can be both true and short: every nonempty "
            "Zermelo numeral is a **singleton**, and a one-member set cannot combine members. `VON-P-012` calls this "
            "\"stacked\" versus \"nested\", and derives the whole table from the *shape* of the membership lemma.",
        ],
        "read": [
            "p: The hypotheses are `m ≠ 0`, `n ≠ 0`, `m ≠ n`, and the conclusion quantifies over every `k : ℕ`: the "
            "union is not `chain k` for any `k`. The companion rows are `Von.chain_diff_eq`, "
            "`Von.chain_sdiff_eq`, `Von.chain_sdiff_not_chain` and `Von.chain_inter_eq`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Every nonempty Zermelo numeral is a singleton",
                    "b": [
                        "p: `Von.mem_chain` says the only member of `chain (n+1)` is `chain n`. So each is a one-element "
                        "set, and its element is its predecessor.",
                        "f: 0 < n  ⟹  x ∈ chain n ↔ x = chain (n−1)",
                    ],
                },
                {
                    "t": "A union of two distinct singletons has two members",
                    "b": [
                        "p: If `m ≠ n` and both are nonzero, `chain m ≠ chain n` (injectivity) and each is nonempty, so "
                        "the union has exactly two members. Two members is not one member, so it is not a nonempty "
                        "Zermelo numeral; and it is not `∅` either. Hence it is not a numeral at all.",
                        "p: The same argument covers symmetric difference. Difference is even more degenerate: "
                        "`chain m ∖ chain n` is `chain m` when the indices differ and `∅` when they agree, because a "
                        "singleton either contains the other set or does not.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "s1", "label": "singleton", "rank": 1},
                                  {"id": "s2", "label": "another singleton", "rank": 1},
                                  {"id": "u", "label": "two members", "rank": 2}],
                        "edges": [["s1", "u"], ["s2", "u"]],
                        "steps": [
                            {"hl": ["s1"], "cap": "chain m: one member."},
                            {"hl": ["s2"], "cap": "chain n: one member, a different one."},
                            {"hl": ["u"], "cap": "Union: two members. Not a singleton, so not a Zermelo numeral."},
                        ],
                        "caption": "Counting members is the whole proof: 1 + 1 = 2, and numerals have 1.",
                    },
                },
                {
                    "t": "Intersection: closed, but degenerately",
                    "b": [
                        "p: `Von.chain_inter_eq`: the intersection of two Zermelo numerals is `chain m` when the "
                        "indices agree and `∅` otherwise. So the family *is* closed under `∩`, unlike under `∪` — the "
                        "opposite of the von Neumann case, where both are closed and informative.",
                        "p: `VON-P-012` records this asymmetry as the interesting row: degenerate closure on one side, "
                        "none on the other, which is what \"stacked\" means operationally.",
                    ],
                },
            ],
            "end": [
                "p: **Scope.** Product and powerset are deliberately excluded from the claim: they change size rather "
                "than selecting members, so the question is different and stays open. The frontier lists it as one of "
                "the paper's two remaining items.",
            ],
        },
        "paper": "VON-P-012",
    },
]
