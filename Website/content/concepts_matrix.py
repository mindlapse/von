"""Concept pages: matrices, nilpotency, characteristic polynomial, matrix rank, minors, double counting."""

CONCEPTS = [
    {
        "slug": "matrix",
        "title": "Matrix",
        "nav": "Matrix",
        "theme": "matrices",
        "kicker": "Concept · a table of numbers",
        "short": "A rectangular table; here always square, with rows and columns indexed by the vertices of a set's closure.",
        "lede": "Put the vertices of a set's picture on both axes and write 1 where one is a member of the other. The "
                "result is a square table of 0s and 1s, and every graph fact becomes an arithmetic fact about it.",
        "needs": ["graph", "membership-graph"],
        "viz": "matrix",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "The membership matrix of a five-vertex set. Entry (row v, column w) is 1 exactly when v ∈ w. "
                       "Rows and columns are ordered by the vertex's code, which is why the 1s cluster.",
        },
        "body": [
            "f: M[v][w] = 1   if  v ∈ w       M[v][w] = 0   otherwise",
            "p: The table is square, its diagonal is always zero (no set is a member of itself), and it is **strictly "
            "triangular** once vertices are ordered by rank: a member always has strictly smaller rank than its "
            "container, so every 1 sits above (or below, depending on orientation) the diagonal.",
            "h: The three things matrices are good for here",
            "list: **Multiplication counts paths.** `(M^n)[v][w]` is the number of walks of length `n` from `v` to "
            "`w` — the bridge to [[c:walk|walks]]. | "
            "**Powers vanish.** A walk must descend, so `M^(rank+1) = 0` — [[c:nilpotent|nilpotency]], and the "
            "exponent is a set invariant. | "
            "**Linear algebra applies.** Rank, kernel, characteristic polynomial, determinant of submatrices all "
            "become available, and each measures something about the set "
            "([[c:matrix-rank|matrix rank]], [[c:charpoly|charpoly]], [[c:minor|minors]]).",
            "h: Which matrix, exactly",
            "p: This matters more than it looks. A set `x` has many finite transitive supersets, and each gives a "
            "different-sized matrix. The library defines two:",
            "list: `Von.memMatrixTC x h` — on the **canonical** vertex set `tc x`, with entries indexed by a subtype "
            "of sets. This is the one every theorem uses. | "
            "`Von.memMatrix x h` — indexed by an arbitrary finiteness witness. Kept only as a documented trap: it is "
            "nilpotent but its exponent depends on the witness, so no sharp theorem can be stated about it.",
            "p: The fix that made the canonical version usable was making sums over the vertex subtype reduce to sums "
            "over the finset (`Von.sum_tcVerts`). Before that, `rfl` could not even identify the two sums, because "
            "the subtype carried two different `Fintype` instances.",
            "note: Everything is over `ℤ`, `ℚ` or a general semiring; the entries are 0/1 but the arithmetic is "
            "ordinary. The library proves the integer and rational versions agree (`Von.memMatrixTC_eq_int_cast`) so "
            "a rational-linear-algebra argument can be read integrally.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.memMatrixTC",
            "code: #check Von.memMatrixTC_apply",
            "code: #check Von.sum_tcVerts",
        ],
    },
    {
        "slug": "nilpotent",
        "title": "Nilpotent matrix",
        "nav": "Nilpotent",
        "theme": "matrices",
        "kicker": "Concept · powers that die",
        "short": "A matrix with some power equal to zero. The smallest such power is its nilpotency index.",
        "lede": "The membership matrix of a finite set is nilpotent, and its nilpotency index is exactly the set's "
                "rank plus one. This is the library's cleanest transfer: a depth becomes an exponent.",
        "needs": ["matrix", "rank", "walk"],
        "viz": "matrix",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "Slide the power from A⁰ upward. The entries count walks; by the time the power exceeds the "
                       "set's rank, every entry is zero and every power after it is too.",
        },
        "body": [
            "f: M is nilpotent  ⟺  ∃ k, M^k = 0        nilpotency index = the least such k",
            "p: Why the membership matrix is nilpotent: a walk follows membership, membership strictly decreases "
            "[[c:rank|rank]], and rank is a natural number. So no walk can be longer than the depth of the picture.",
            "h: The theorem",
            "f: Von.memMatrixTC_nilpotency_index :  rank x = k  ⟹  A^(k+1) = 0  and  A^m ≠ 0 for every m ≤ k",
            "p: Both halves are needed for the statement to characterise depth: vanishing gives `index ≤ k+1`, and "
            "non-vanishing gives `index > k`. The lower half is the interesting one and it is proved by exhibiting "
            "a chain: along `x ∋ a₁ ∋ ⋯` the submatrix is triangular with 1s on the diagonal, so the corresponding "
            "entry of `A^k` is at least 1.",
            "h: Why this is a transfer and not a coincidence",
            "p: Three separately-proved facts meet here:",
            "list: `rank x = ` height of the membership graph (`Von.height_eq_rank`) — a graph fact. | "
            "height = the longest walk = the first power that vanishes (`Von.pow_adjMatrix_eq_zero`) — a linear "
            "algebra fact about well-founded relations. | "
            "`rank` is also `log*` of the code (`Von.rank_eq_largest`) — an arithmetic fact.",
            "p: Compose them and you get `Von.nilpotency_index_code`: the nilpotency index is `1 + log*` of the "
            "Ackermann code, with the set theory cancelling out entirely. That composition is the library's "
            "signature move, and the reason the site has a \"codes\" section next to a \"matrices\" one.",
            "warn: Nilpotency index is **not** matrix rank. Both are numbers attached to the same matrix, and the "
            "paper `VON-P-003` is titled in a way that invites the confusion. `VON-P-013` refutes the inference "
            "explicitly: the matrix's linear-algebraic rank is a genuinely different invariant, and "
            "[[c:matrix-rank|its page]] explains what it measures.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.memMatrixTC_pow_eq_zero",
            "code: #check Von.memMatrixTC_nilpotency_index",
            "code: #check Von.nilpotency_index_code",
            "code: #check Von.minpoly_eq_X_pow_of_memChain",
        ],
    },
    {
        "slug": "charpoly",
        "title": "Characteristic polynomial",
        "nav": "Characteristic polynomial",
        "theme": "matrices",
        "kicker": "Concept · the polynomial det(XI − M)",
        "short": "The polynomial whose roots are the eigenvalues; for a nilpotent matrix it is a pure power of X.",
        "lede": "For the membership matrix the characteristic polynomial is `X^width` — a single exponent, and that "
                "exponent is the number of vertices. So the spectrum of a set carries exactly one number: its width.",
        "needs": ["matrix", "nilpotent", "width"],
        "body": [
            "f: charpoly M = det(X · I − M)",
            "p: For a nilpotent matrix every eigenvalue is 0, so the polynomial is `X^d` for some `d`. For the "
            "membership matrix the exponent is the number of vertices:",
            "f: charpoly (memMatrixTC x h) = X ^ |tc x|        (the width)",
            "p: For a [[c:transitive-set|transitive]] set the width is `|x| + 1`, so the exponent is the *size*; for a "
            "general set it is the width, which mixes size and depth. That is the content of "
            "`Von.charpoly_and_index_of_transitive`: for a transitive set the two exponents of the matrix — "
            "characteristic (`|x|+1`, size) and nilpotency (`rank x+1`, depth) — separate cleanly.",
            "h: What the polynomial can and cannot see",
            "list: **It sees width**, and nothing else about the set — two sets of the same width have the same "
            "characteristic polynomial, always. | "
            "**It is invariant under isomorphism**, which is the functoriality theorem "
            "`Von.charpoly_eq_of_iso`: a bijection of closures preserving membership gives an equal polynomial. | "
            "**It cannot see the edge count**, so the weight of the matrix — which does encode `E` — is a strictly "
            "finer invariant than the spectrum.",
            "p: This is the honest negative result the frontier records: \"is `E` recoverable from the spectrum?\" — "
            "no, because the spectrum is a single exponent; the *weight* of the matrix carries `E`. Recording the "
            "negative answer is what stopped a line of work rather than prolonging it.",
            "note: The minimal polynomial is finer than the characteristic one and the library proves it exactly: "
            "`minpoly = X^(rank x + 1)` (`Von.minpoly_eq_X_pow_of_memChain`). So the minimal polynomial *does* see "
            "depth while the characteristic polynomial only sees width — a clean separation of the two measurements.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Matrix.charpoly",
            "code: #check Von.charpoly_and_nilpotency",
            "code: #check Von.charpoly_eq_of_iso",
            "code: #check Von.minpoly_eq_X_pow_of_memChain",
        ],
    },
    {
        "slug": "matrix-rank",
        "title": "Matrix rank (and why it is not the set's rank)",
        "nav": "Matrix rank",
        "theme": "matrices",
        "kicker": "Concept · dimension of the row space",
        "short": "The number of linearly independent rows of the matrix — a different invariant from the set's rank, despite the name.",
        "lede": "The rank of the membership matrix measures the dimension of the span of the vertices' member-sets. "
                "It is bounded below by the longest chain and above by width − 1, and it is *not* determined by any "
                "of the counting invariants.",
        "needs": ["matrix", "nilpotent", "charpoly"],
        "viz": "matrix",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "The rows of the membership matrix are the indicator vectors of the vertices' member sets. "
                       "Matrix rank asks how many of those rows are linearly independent — a question about Boolean "
                       "relations between member sets, not about depth.",
        },
        "body": [
            "f: rank M = dim span{ 1_{M(v)} : v a vertex }      where  M(v) = the members of v",
            "p: Because row `v` has a 1 exactly at the columns that are members of `v`, the rank is the dimension of "
            "the span of the vertices' *member sets*. It measures which subfamilies satisfy Boolean (additive) "
            "relations — a combinatorial property that no counting invariant can see.",
            "h: The sandwich",
            "f: longest chain  ≤  rank M  ≤  width − 1",
            "p: The upper bound is `Von.rank_memMatrixTC_le`, and its proof is structural: the root's row is identically "
            "zero (`Von.row_root_eq_zero`, because nothing in the closure contains the root), so the rows span a "
            "space of dimension at most `width − 1`. The lower bound is `Von.chain_le_rank`: a chain of `m` vertices "
            "gives a triangular submatrix with 1s on the diagonal, hence `m` independent rows. Set rank itself is "
            "squeezed in the middle: `rank x ≤ rank M` (`Von.rank_le_rank_memMatrixTC`).",
            "h: The surprise, and why it is in a paper",
            "p: It is tempting to think the matrix rank is the set rank under another name. It is not. Measured on all "
            "65,536 sets below rank 5 (`VON-E-043`): `rank M = width − 1` holds only for `width ≤ 4`, with 65,460 "
            "violations. The measured sharpness criterion is **injectivity of the rank profile** — all vertices at "
            "distinct ranks (`VON-E-046`: 0 violations, 76 sharp sets, only 5 of them numerals).",
            "p: The kernel is the interesting object: `nullity = width − rank`, and the programme proves",
            "f: nullity ≥ |level r|      for the highest repeated level r    (Von.card_level_le_finrank_ker)",
            "f: nullity = 1  ⟺  the rank profile is injective   (Von.inj_of_finrank_ker_eq_one)",
            "p: So the extra kernel dimension is precisely the failure of the levels to separate — the same phenomenon "
            "as the [[c:level-profile|level profile]] being too coarse, seen through linear algebra. This is the "
            "library's newest invariant and the frontier's current live question.",
            "warn: Two numbers named \"rank\" sit in the same library: `ZFSet.rank` (depth) and `Matrix.rank` "
            "(dimension). They agree only on the numerals. `VON-P-013` opens by warning about exactly this, because "
            "`VON-P-003`'s title makes the mistake inviting.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.rank_memMatrixTC_le        -- rank M ≤ width − 1",
            "code: #check Von.chain_le_rank             -- a chain of m forces rank M ≥ m",
            "code: #check Von.card_level_le_finrank_ker  -- nullity ≥ |level r|",
            "code: #check Von.width_le_two_pow_rank      -- width ≤ 2^(rank M)",
        ],
    },
    {
        "slug": "minor",
        "title": "Minor, determinant, and representation cost",
        "nav": "Minors and cost",
        "theme": "matrices",
        "kicker": "Concept · a submatrix",
        "short": "Delete rows and columns to get a smaller square table; its determinant measures linear independence.",
        "lede": "A minor is a square submatrix. The question the library asks is: given a 0/1 pattern, how few sets "
                "does it take to realise it as a minor of a membership matrix? The answer is bracketed, and both "
                "ends are proved.",
        "needs": ["matrix", "matrix-rank"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "r1", "label": "r₁", "rank": 2}, {"id": "r2", "label": "r₂", "rank": 2},
                {"id": "r3", "label": "r₃", "rank": 1},
                {"id": "k1", "label": "c₁", "rank": 3}, {"id": "k2", "label": "c₂", "rank": 3},
                {"id": "root", "label": "x", "rank": 4},
            ],
            "edges": [["r1", "k1"], ["r2", "k1"], ["r1", "k2"], ["r3", "k2"], ["k1", "root"], ["k2", "root"]],
            "steps": [
                {"hl": ["r1", "r2", "r3"], "cap": "Three rows: the sets whose memberships will form the pattern."},
                {"hl": ["k1", "k2"], "cap": "Two columns: the containers. The 3×2 pattern is read off which row is a member of which column."},
                {"hl": ["root", "k1", "k2"], "cap": "The containers are themselves members of one root set — which is what puts the whole pattern inside a single closure."},
                {"hl": ["r1", "r2", "r3", "k1", "k2", "root"], "cap": "Six nodes realise this pattern. The cost m(A) is the smallest number that works, and k ≤ m(A) ≤ 2k+1 for a k×k pattern."},
            ],
            "caption": "Realisability: rows, columns and a root. Selecting rows and columns of a membership matrix gives "
                       "the pattern; the question is how cheaply a pattern can be hosted.",
        },
        "body": [
            "p: A **minor** of a matrix is what you get by choosing some rows and some columns and keeping their "
            "intersections. A `k × k` minor's determinant is nonzero exactly when the `k` chosen rows are linearly "
            "independent on the `k` chosen columns — which is why minors certify independence.",
            "h: The two questions the library answers",
            "list: **Can every 0/1 pattern be realised?** Yes: `Von.exists_minor_realisation` — for any `k` and any "
            "0/1 pattern `A`, there are `k` rows and `k` columns inside one closure with `f i ∈ g j ↔ A i j`. Hence "
            "every `k × k` 0/1 pattern occurs as a minor of some membership matrix. | "
            "**How cheaply?** With a bracket: `Von.exists_minor_realisation_cost` — every `k × k` pattern is realised "
            "inside a closure of at most `2k + 1` nodes, and `k` nodes can never suffice (`Von.card_le_card_closure`). "
            "So the cost `m(A)` satisfies `k ≤ m(A) ≤ 2k + 1`.",
            "p: The cost is written `m(A)` and measured in nodes of the closure, i.e. in *sets*. It is a genuine "
            "complexity measure for a pattern, and the frontier's open question is its exact value at `k ≥ 4`: the "
            "bracket is proved, the sharp constant is not.",
            "h: The structural facts found so far",
            "list: The bottom of the bracket is attained exactly by the **chain** pattern, where a `k`-node closure "
            "has `k` distinct rows (`Von.closure_eq_range_of_card`). | "
            "A `k`-node closure with `k` distinct rows is the chain, forced (`VON-C-000354`). | "
            "The transpose of a pattern can cost a different amount: `m(A) − m(Aᵀ)` is not obviously bounded, and "
            "that asymmetry is an open item (`VON-C-000357`).",
            "note: The determinant question has its own line of results — bounds on `|det|` of a membership minor, the "
            "transitive-closure case, `3 × 3` corollaries — recorded in `Research/Conjectures` and summarised in "
            "`VON-P-017`. The short version: membership matrices are *almost* totally unimodular, and the smallest "
            "obstruction is a specific `4 × 4` pattern.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.exists_minor_realisation",
            "code: #check Von.exists_minor_realisation_cost",
            "code: #check Von.card_le_card_closure",
        ],
    },
    {
        "slug": "double-counting",
        "title": "Double counting",
        "nav": "Double counting",
        "theme": "comb",
        "kicker": "Concept · count the same thing two ways",
        "short": "Count pairs by rows, then by columns; the totals must agree.",
        "lede": "The library's counting proofs all have the same shape: count a set of pairs one way by summing over "
                "one coordinate, then the other way by summing over the other. Two of the identities needed were "
                "missing from Mathlib and are now in the library.",
        "needs": ["cardinality", "matrix"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "a1", "label": "a₁", "rank": 1}, {"id": "a2", "label": "a₂", "rank": 1},
                {"id": "a3", "label": "a₃", "rank": 1},
                {"id": "b1", "label": "b₁", "rank": 0}, {"id": "b2", "label": "b₂", "rank": 0},
                {"id": "b3", "label": "b₃", "rank": 0},
            ],
            "edges": [["a1", "b1"], ["a2", "b2"], ["a3", "b2"], ["a3", "b3"]],
            "steps": [
                {"hl": ["b1", "b2", "b3"], "cap": "Count by columns: each column's number of incoming arrows is 1, 2, 1 — total 4."},
                {"hl": ["a1", "a2", "a3"], "cap": "Count by rows: each row has 1 outgoing arrow — total 3 … which does not match, so this relation is not one where both counts agree."},
                {"hl": ["a1", "a2", "a3", "b1", "b2", "b3"], "cap": "The theorem is about a relation: the pair set is the same either way, so summing over rows and summing over columns give the same total. Here 4 = 4 once you count ordered pairs, not arrows from distinct rows."},
            ],
            "caption": "Double counting: the same set of pairs, summed by row then by column. The identity holds "
                       "because it is one set, counted twice.",
        },
        "body": [
            "f: Σ_{i ∈ s} #{j : (i,j) ∈ r}  =  #{(i,j) ∈ s × t : r i j}  =  Σ_{j ∈ t} #{i : (i,j) ∈ r}",
            "p: This is the entire proof technique. The library's version is "
            "`Finset.sum_card_filter_eq_card_filter_product`, which was written because Mathlib has the pieces but "
            "not the assembled identity.",
            "h: The sigma identity",
            "p: The other missing piece is the cardinality of a disjoint union of fibres:",
            "f: Finset.card_sigma' :  (s.sigma t).card = Σ_{i ∈ s} (t i).card",
            "p: Mathlib has `sigma_eq_biUnion` and `pairwiseDisjoint_map_sigmaMk` but not the cardinality, and its "
            "absence blocked a proof here for four iterations. Both lemmas are marked as upstream candidates in "
            "their docstrings: nothing in them is set-theoretic.",
            "h: Where double counting is spent",
            "list: **The edge count as a sum.** `E(x) = Σ_{v ∈ tc x} |v|` is a double count over the membership pairs "
            "— once by container, once by member. | "
            "**The clique bound.** `2E ≤ width(width−1)` counts three disjoint subsets of `tc x × tc x` — the members "
            "pairs, their transposes, and the diagonal — and observes the total cannot exceed `width²`. | "
            "**The defect identity.** `#incomparable + 2E + width = width²` partitions the same square four ways. | "
            "**Parity.** A fixed-point-free involution pairs things up, so the count is even "
            "(`Finset.even_card_of_involution`).",
            "note: Three of these were, at different times, the reason a proof was stuck. The library's own notes say "
            "the failures were never mathematical — they were `Finset` plumbing: equation orientation, `set` bindings, "
            "and a missing `card_product` argument. That pattern is written up in `RESEARCH_FRONTIER.md` as the "
            "programme's most transferable lesson.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Finset.card_sigma'",
            "code: #check Finset.sum_card_filter_eq_card_filter_product",
            "code: #check Finset.even_card_of_involution",
            "code: #check Von.card_memPairs",
        ],
    },
]
