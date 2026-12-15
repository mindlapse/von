"""Theorem pages: the matrix bridge and the linear-algebraic frontier."""

THEOREMS = [
    {
        "name": "pow_adjMatrix_eq_walkCount",
        "decl": "Von.pow_adjMatrix_eq_walkCount",
        "title": "Matrix powers count walks",
        "nav": "Powers count walks",
        "theme": "matrices",
        "kicker": "Theorem · the bridge to linear algebra",
        "says": "The `(i,j)` entry of the `n`-th power of a 0/1 adjacency matrix is the number of walks of length `n` from "
                "`i` to `j`.",
        "concepts": ["matrix", "walk", "graph"],
        "uses": ["adjMatrix", "walkCount"],
        "viz": "matrix",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "The membership matrix and its powers. Each entry of Aⁿ counts the walks of length n between two "
                       "vertices — that is the entire content of the theorem, and everything about nilpotency follows "
                       "from it.",
        },
        "why": [
            "p: One equation opens the whole linear-algebra section of the library:",
            "f: (A^n)_{ij} = number of walks of length n from i to j",
            "p: It is the standard fact about adjacency matrices, but it is the *reason* set theory gets a spectral "
            "theory here. A walk in a membership picture must strictly descend in rank; so there are no long walks; so "
            "high powers vanish; so the matrix is nilpotent, and the first vanishing power is a set invariant.",
            "p: Everything on the next four pages depends on this one: nilpotency index, characteristic polynomial, "
            "minimal polynomial, and the matrix-rank sandwich.",
        ],
        "read": [
            "p: Stated for an arbitrary relation on a finite type: `(adjMatrix r ^ n) i j = walkCount r n i j`. `walkCount` "
            "is defined by recursion on `n`: a walk of length `n+1` from `i` to `j` is a walk of length `n` from `i` "
            "to some `k` plus an edge `k → j`.",
        ],
        "proof": {
            "idea": [
                "p: Induction on `n`, with matrix multiplication on the left and the recursive definition of "
                "`walkCount` on the right. The two recursions are literally the same recursion, which is why this is "
                "the shortest proof in the section — and the most used.",
            ],
            "steps": [
                {
                    "t": "Base case: length 0",
                    "b": [
                        "p: `A^0 = 1` (the identity matrix), and a walk of length 0 from `i` to `j` exists exactly when "
                        "`i = j`. Both sides are the indicator of equality.",
                    ],
                },
                {
                    "t": "Step: multiply by A and split the last edge",
                    "b": [
                        "p: `(A^(n+1))_{ij} = Σ_k (A^n)_{ik} · A_{kj}`. By induction the first factor counts walks of "
                        "length `n` from `i` to `k`; the second is 1 exactly when `k → j` is an edge. So the sum "
                        "counts walks of length `n+1` ending with that edge — which is precisely the recursive "
                        "definition of `walkCount` at `n+1`.",
                        "f: walkCount r (n+1) i j = Σ_k walkCount r n i k · (if r k j then 1 else 0)",
                    ],
                },
                {
                    "t": "Consequence: a walk cannot outrun the height",
                    "b": [
                        "p: Every edge lowers the vertex height, so a walk of length `n` from `i` to `j` forces "
                        "`height j ≥ n`. Contrapositive: if `height j < n` then the entry is zero "
                        "(`Von.walkCount_eq_zero_of_height_lt`). Take `n` above the maximum height and the whole "
                        "matrix vanishes:",
                        "f: r well founded  ⟹  (adjMatrix r) ^ (max height + 1) = 0",
                        "p: That is `Von.pow_adjMatrix_eq_zero`, and its instantiation for a finite strict order is "
                        "`Von.pow_adjMatrix_eq_zero_of_isStrictOrder`.",
                    ],
                },
            ],
            "end": [
                "p: **Why it matters that this is proved for an abstract relation.** Because nilpotency is then a "
                "statement about well-foundedness, not about sets of brackets. The membership application "
                "([[t:memMatrixTC_nilpotency_index|the next page]]) is a one-line instantiation, and the same theorem "
                "is reused for the interned-tree layer and for the strict-order results.",
            ],
        },
        "paper": "VON-P-003",
    },
    {
        "name": "memMatrixTC_nilpotency_index",
        "decl": "Von.memMatrixTC_nilpotency_index",
        "title": "The nilpotency index is the set's rank plus one",
        "nav": "Nilpotency = rank + 1",
        "theme": "matrices",
        "kicker": "Theorem · depth becomes an exponent",
        "says": "For a set of rank `k`, the membership matrix satisfies `A^(k+1) = 0` while every lower power is nonzero. "
                "So its nilpotency index is exactly `k+1`.",
        "concepts": ["nilpotent", "matrix", "rank", "walk", "chain"],
        "uses": ["pow_adjMatrix_eq_walkCount", "memMatrixTC_pow_eq_zero", "memMatrixTC_pow_ne_zero",
                 "memChain_iff", "exists_one_le_pow", "minpoly_eq_X_pow_of_memChain"],
        "viz": "matrix",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "Drag the power slider: entries count walks, and past the set's rank every entry is zero. The "
                       "first exponent that kills the matrix is rank + 1.",
        },
        "why": [
            "p: This is the library's flagship transfer, and it is a *two-sided* equality, not an estimate:",
            "f: rank x = k   ⟹   A^(k+1) = 0   and   A^m ≠ 0 for every m ≤ k",
            "p: Two separately proved halves. The upper half is a walk-counting fact (no walk outruns the height). The "
            "lower half is the interesting one: you must exhibit a walk of length exactly `k`, and that walk is a "
            "**chain** — the certificate that the depth is really there.",
            "p: The statement is deliberately formulated with both `MemChain x k` and `rank x ≤ k`, because the two "
            "together say `rank x = k` by `ZFSet.memChain_iff` and each is used for a different half of the proof.",
        ],
        "read": [
            "p: `memMatrixTC_nilpotency_index (hchain : MemChain x k) (hrank : rank x ≤ k) : "
            "memMatrixTC x h ^ (k+1) = 0 ∧ ∀ m, m ≤ k → memMatrixTC x h ^ m ≠ 0`. The matrix is over a semiring of "
            "characteristic zero; the `≠ 0` half is where the chain contributes entries of size at least 1.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Upper half: no walk survives the height",
                    "b": [
                        "p: The vertices are the closure, whose maximum height is `rank x` "
                        "(`Von.sup_height_eq_tcRoot`), and a walk of length `m` ends at a vertex of height at least "
                        "`m`. So every entry of `A^(rank x + 1)` counts walks that cannot exist:",
                        "f: A^(k+1) = 0        (Von.memMatrixTC_pow_eq_zero)",
                        "p: Nothing is estimated here — the entry is a natural number and it is zero because the "
                        "index set of the count is empty.",
                    ],
                },
                {
                    "t": "Lower half: build a chain of length k",
                    "b": [
                        "p: `MemChain x k` gives vertices `a₀ ∋ a₁ ∋ ⋯ ∋ a_k` inside the closure. That chain is a walk "
                        "of length `k`, so the corresponding entry of `A^k` counts at least that one walk:",
                        "f: ∃ i j, (A^k)_{ij} ≠ 0        (Von.exists_one_le_pow)",
                        "p: and a matrix with a nonzero entry is not the zero matrix. Both halves together give the "
                        "least vanishing exponent: index `= k+1`.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "a2", "label": "a₂", "rank": 3}, {"id": "a1", "label": "a₁", "rank": 2},
                                  {"id": "a0", "label": "a₀", "rank": 1}, {"id": "z", "label": "∅", "rank": 0}],
                        "edges": [["a1", "a2"], ["a0", "a1"], ["z", "a0"]],
                        "steps": [
                            {"hl": ["a0"], "cap": "The chain starts at a₀, the bottom of the walk."},
                            {"hl": ["a1", "a0"], "cap": "One edge: a₀ ∈ a₁. The A¹ entry for this pair is 1."},
                            {"hl": ["a2", "a1"], "cap": "Two edges: a₀ ∈ a₁ ∈ a₂. A² has an entry counting this walk."},
                            {"hl": ["a2", "a1", "a0"], "cap": "Three edges. A³ is nonzero — so the index is at least 4, and no walk of length 4 exists, so it is exactly 4."},
                        ],
                        "caption": "The lower bound is a witness: the chain itself is the walk that keeps the power "
                                   "nonzero.",
                    },
                },
                {
                    "t": "The chain is a certificate, not an estimate",
                    "b": [
                        "p: The library's phrasing matters: `Von.chain_le_rank` proves the same lower bound for the "
                        "*linear-algebraic* rank (see [[t:chain_le_rank|that page]]), and the mechanism is identical — "
                        "along a chain, membership is triangular with 1s on the diagonal, so the submatrix has "
                        "determinant 1 and the rows are independent. **Depth supplies independence; nothing is "
                        "estimated.**",
                    ],
                },
                {
                    "t": "Compose with the code: the index is 1 + log*",
                    "b": [
                        "p: Because `rank x` is also the tower index of the code "
                        "([[t:EncTower_rank_tight|rank = log*]]), the matrix statement can be re-read arithmetically:",
                        "f: Von.nilpotency_index_code :  A^m = 0  ↔  T k ≤ A x < T (k+1)   with  m = k+1",
                        "p: the set theory cancels out. That composition is the programme's signature move, and the "
                        "reason the library's abstract sections are laid out as codes / graphs / matrices rather than "
                        "by topic.",
                    ],
                },
            ],
            "end": [
                "p: **The hazard recorded in the paper itself.** `VON-P-003` is titled \"set rank is the nilpotency "
                "index of the membership matrix\", which invites the reader to assume the matrix's *rank* is also the "
                "set's rank. It is not. `VON-P-013` and [[c:matrix-rank|the matrix-rank page]] deal with that "
                "separately, and `VON-P-003` now carries a §0 caution pointing at the correction. Recording the "
                "hazard where the invitation is made is the honest place for it.",
            ],
        },
        "paper": "VON-P-003",
    },
    {
        "name": "charpoly_eq_of_iso",
        "decl": "Von.charpoly_eq_of_iso",
        "title": "Isomorphic pictures have the same characteristic polynomial",
        "nav": "charpoly is functorial",
        "theme": "matrices",
        "kicker": "Theorem · invariance under relabelling",
        "says": "A bijection between two closures that preserves membership gives the same characteristic polynomial — and "
                "the same vertex count. A representation invariant cannot depend on how vertices are named.",
        "concepts": ["charpoly", "matrix", "membership-graph", "function"],
        "uses": ["memMatrixTC_reindex", "card_tc_eq_of_iso"],
        "why": [
            "p: Every measurement in this library is supposed to be an invariant of the *set*, not of a chosen "
            "vertex ordering or a chosen finiteness witness. The characteristic polynomial is the case where that has "
            "to be proved rather than assumed, because `Matrix.charpoly` is defined on a matrix whose index type "
            "carries an order.",
            "p: The theorem says the polynomial is invariant under any membership-preserving bijection of closures. "
            "Its companion `Von.card_tc_eq_of_iso` records the trivial part (equal vertex counts) so that the "
            "functoriality block is complete.",
            "p: With `Von.memMatrixTC_reindex`, the proof has a clean shape: a bijection transports the matrix to a "
            "reindexed copy, and reindexing does not change the characteristic polynomial.",
        ],
        "read": [
            "p: The hypotheses are two hereditarily finite sets, a bijection `e` between their closures, and a "
            "preservation condition `∀ u v, tcGraph x hx u v ↔ tcGraph y hy (e u) (e v)`. The conclusion is an "
            "equality of `Matrix.charpoly` over an arbitrary field `K`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Transport the matrix along the bijection",
                    "b": [
                        "p: `Von.memMatrixTC_reindex` says the membership matrix of `y` is the reindexing of that of "
                        "`x` along `e` — entry by entry, the preservation hypothesis is exactly the statement that the "
                        "two matrices agree after relabelling.",
                        "f: memMatrixTC y hy = (memMatrixTC x hx).reindex e e",
                    ],
                },
                {
                    "t": "Reindexing does not change charpoly",
                    "b": [
                        "p: `Matrix.charpoly_reindex` (Mathlib) says the characteristic polynomial is invariant under "
                        "permuting indices — the determinant of `XI − M` is unchanged by simultaneously permuting "
                        "rows and columns. Substituting gives the result.",
                        "p: The library also has `Von.charpoly_eq_X_pow_succ_card_of_transitive`: for a transitive "
                        "set the polynomial is `X^(|x|+1)`, so in that case the invariance is visible as an equality "
                        "of exponents. For a general set the exponent is the width, which the bijection preserves "
                        "because it preserves the vertex set.",
                    ],
                },
                {
                    "t": "Why this is worth a theorem",
                    "b": [
                        "p: Because it closes a gap that a reader would otherwise assume. The library's `memMatrix` "
                        "is indexed by a *finiteness witness*, and different witnesses give different matrices; "
                        "`memMatrixTC` is indexed by the canonical closure. The reindexing theorem is what shows the "
                        "canonical choice loses nothing: any two witnesses are related by a bijection of their "
                        "vertex sets, so every invariant computed from the matrix agrees.",
                        "note: There is a limit worth stating: the *isomorphism* arrow between sets is vacuous, "
                        "because extensionality makes any membership-preserving bijection of closures the identity in "
                        "disguise. `VON-P-008` records that as the honest weakness of the functoriality section — the "
                        "theorems are true but the hypothesis almost never fires for two distinct sets.",
                    ],
                },
            ],
            "end": [
                "p: **What the spectrum can see.** For the membership matrix, `charpoly = X^width`, so the spectrum "
                "carries exactly one number: the vertex count. That negative result (recorded in `VON-P-013` §6) is "
                "what redirected the linear-algebra front from the spectrum to the matrix's *weight*, which does "
                "carry the edge count (`Von.entrySum_memMatrixTC`).",
            ],
        },
        "paper": "VON-P-003, VON-P-008",
    },
    {
        "name": "rank_memMatrixTC_le",
        "decl": "Von.rank_memMatrixTC_le",
        "title": "The matrix rank is at most width − 1",
        "nav": "rank ≤ width − 1",
        "theme": "matrices",
        "kicker": "Theorem · one row is always zero",
        "says": "The linear-algebraic rank of the membership matrix is at most one less than the number of vertices, "
                "because the root's row is identically zero.",
        "concepts": ["matrix-rank", "matrix", "transitive-closure", "rank"],
        "uses": ["row_root_eq_zero", "not_mem_of_mem_tc"],
        "viz": "matrix",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "Look for the row of the root: it is all zeros, because no vertex of the closure contains the "
                       "root. One zero row costs at most one dimension of rank.",
        },
        "why": [
            "p: Nilpotency says the matrix has a large kernel; the rank bound says the row space is one dimension "
            "short. Both come from the same structural fact, and the proof is two lines:",
            "f: x ∉ v  for every v ∈ tc x   ⟹   row of x is 0   ⟹   rank ≤ width − 1",
            "p: The first statement is `Von.not_mem_of_mem_tc` — nothing inside a set's closure contains the set "
            "itself, because that would give a membership cycle. This is the library's cleanest example of an "
            "ordinal argument: `rank x < rank v` and `rank v ≤ rank x` cannot both hold, and `omega` cannot see it.",
            "p: Nothing is counted. The bound is a dimension count on a space with a known zero row, which is why the "
            "statement is true for *every* set rather than on average.",
        ],
        "read": [
            "p: `rank_memMatrixTC_le : (memMatrixTC x h ℚ).rank ≤ (tc x h).card − 1`. The field is `ℚ`; the result "
            "transfers to any field, and the integer version is related by `Von.memMatrixTC_eq_int_cast`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "The root's row is zero",
                    "b": [
                        "p: Row `x` has a 1 in column `v` exactly when `x ∈ v`. But `v ∈ tc x` gives "
                        "`rank v ≤ rank x`, and `x ∈ v` would give `rank x < rank v` — impossible. So the row is "
                        "identically zero (`Von.row_root_eq_zero`).",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "x", "label": "x", "rank": 2}, {"id": "a", "label": "a", "rank": 1},
                                  {"id": "z", "label": "∅", "rank": 0}],
                        "edges": [["a", "x"], ["z", "a"]],
                        "steps": [
                            {"hl": ["x"], "cap": "The root x is the top of the picture — its row asks whether anything contains x."},
                            {"hl": ["a", "x"], "cap": "a ∈ x, so x is a member of nothing that a contains. The column of a at row x is 0."},
                            {"hl": ["z", "a"], "cap": "Likewise ∅'s column. Every column at row x is 0: the row vanishes."},
                        ],
                        "caption": "The root's row is zero because the root is maximal — nothing above it to contain it.",
                    },
                },
                {
                    "t": "A zero row costs a dimension",
                    "b": [
                        "p: The row space of an `n × n` matrix is spanned by its `n` rows. If one row is zero, the "
                        "span has at most `n − 1` generators, so the rank is at most `n − 1`. That is "
                        "`Matrix.rank_le_card_width`-style reasoning, instantiated at the root.",
                        "f: rank(A) ≤ width − 1",
                    ],
                },
                {
                    "t": "The other end of the sandwich",
                    "b": [
                        "p: The lower bound is not counting either: [[t:chain_le_rank|a chain gives a triangular "
                        "submatrix with determinant 1]], so the rank is at least the longest chain length. Between "
                        "them:",
                        "f: longest chain  ≤  rank A  ≤  width − 1",
                        "p: and for the numerals, where the closure is totally ordered, both ends coincide — the "
                        "kernel is exactly one-dimensional, spanned by the empty set's indicator "
                        "(`Von.finrank_ker_memMatrixTC_eq_one`).",
                    ],
                },
            ],
            "end": [
                "p: **The frontier this opened.** `VON-E-046` measured where the upper bound is attained: not on the "
                "numerals, but on sets whose vertices all have **distinct ranks** — 76 sets, only 5 of them numerals. "
                "So maximal matrix rank measures profile injectivity, not transitivity. The sharp converse (does a "
                "repeated rank force dependence?) is one of the library's named open steps.",
            ],
        },
        "paper": "VON-P-013",
    },
    {
        "name": "chain_le_rank",
        "decl": "Von.chain_le_rank",
        "title": "A chain is a certificate of matrix rank",
        "nav": "Chain ⟹ rank",
        "theme": "matrices",
        "kicker": "Theorem · independence from structure, not from counting",
        "says": "If `a₀ ∈ a₁ ∈ ⋯ ∈ a_{m−1}` are vertices of the closure, the membership matrix has rank at least `m`: the "
                "submatrix along the chain is triangular with 1s on the diagonal.",
        "concepts": ["matrix-rank", "chain", "determinant", "walk"],
        "uses": ["rank_mono_of_chain", "memMatrixTC_apply", "not_mem_of_mem_tc"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "a3", "label": "a₃", "rank": 3}, {"id": "a2", "label": "a₂", "rank": 2},
                      {"id": "a1", "label": "a₁", "rank": 1}, {"id": "a0", "label": "a₀", "rank": 0}],
            "edges": [["a0", "a1"], ["a1", "a2"], ["a2", "a3"]],
            "steps": [
                {"hl": ["a0", "a1"], "cap": "Rows a₀, a₁ on columns a₀, a₁. Entry (a₀,a₁)=1, (a₀,a₀)=0."},
                {"hl": ["a1", "a2"], "cap": "Extend to a₂: the diagonal (a₁,a₂)=1, below it all zeros — membership only goes up in rank."},
                {"hl": ["a0", "a1", "a2", "a3"], "cap": "The four-by-four block is upper triangular with 1s on its diagonal. Determinant 1, so the rows are independent and rank ≥ 4."},
            ],
            "caption": "The chain is the witness: along it, membership is a triangular matrix with a unit diagonal.",
        },
        "why": [
            "p: \"Rank at least `m`\" normally needs a determinant computation. Here the determinant is one, and the "
            "reason is structural: **membership strictly increases rank**, so if you take the rows and columns in "
            "chain order, every entry strictly below the diagonal would say `aᵢ ∈ aⱼ` for `j > i`, which is impossible.",
            "p: This is the theorem the library calls a *certificate*: it converts a combinatorial witness (a long "
            "chain) into an algebraic conclusion (independence), with no counting and no estimates. Its companion "
            "`Von.rank_mono_of_chain` makes the same point about the set rank along a chain.",
        ],
        "read": [
            "p: The chain hypothesis is bounded on purpose: `∀ i, i ≤ m → a i ∈ tc x` and `∀ i < m, a i ∈ a (i+1)`. "
            "Requiring it for all `i : ℕ` would be unsatisfiable, which the docstring records because the unbounded "
            "version was the first thing tried.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Take the submatrix on the chain",
                    "b": [
                        "p: Select rows and columns indexed by `a₀, …, a_{m−1}`. The `(i,j)` entry is 1 exactly when "
                        "`aᵢ ∈ aⱼ`, and by the chain hypothesis that can only happen when `i < j`.",
                    ],
                },
                {
                    "t": "It is triangular with unit diagonal",
                    "b": [
                        "p: The diagonal is zero (no self-membership), and the chain gives `aᵢ ∈ a_{i+1}`, which is the "
                        "entry one step above the diagonal — those are 1. So the submatrix is strictly upper "
                        "triangular with a unit superdiagonal, and its determinant is 1 (or ±1 depending on "
                        "orientation, which is all that matters).",
                        "f: det ≠ 0   ⟹   the m rows are independent   ⟹   rank A ≥ m",
                    ],
                },
                {
                    "t": "Combine with the height",
                    "b": [
                        "p: A chain of length `m` exists when `rank x ≥ m` (`Von.memChain_iff` plus "
                        "`Von.exists_upChain`), so the sandwich becomes",
                        "f: rank x  ≤  rank(A)  ≤  width − 1        (Von.rank_le_rank_memMatrixTC, Von.rank_memMatrixTC_le)",
                        "p: which is the shape of the whole linear-algebra section: matrix rank is squeezed between two "
                        "set invariants, and the gap between them is a new invariant.",
                    ],
                },
            ],
            "end": [
                "p: **The lesson the library keeps re-learning.** The construction here — rows and columns along a "
                "chain — was local to a proof until it was named. The same happened with `edgePairs`, `setCard` and "
                "`vertexMembers`: *if a proof keeps its construction local, the construction cannot be used twice.*",
            ],
        },
        "paper": "VON-P-013",
    },
    {
        "name": "card_level_le_finrank_ker",
        "decl": "Von.card_level_le_finrank_ker",
        "title": "A repeated level forces kernel dimension",
        "nav": "Nullity ≥ |level|",
        "theme": "matrices",
        "kicker": "Theorem · the newest invariant's structure",
        "says": "If no rank level strictly above `r` contains two vertices, the nullity of the membership matrix is at "
                "least the size of level `r`. So a repeated level is visible as extra kernel.",
        "concepts": ["matrix-rank", "level-profile", "matrix", "nilpotent"],
        "uses": ["support_rank_le_of_no_repeat_above", "finrank_vanishAbove", "mulVec_eq_zero_of_rank_ge",
                 "finrank_ker_truncMulVec_eq"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [{"id": "x", "label": "x", "rank": 3}, {"id": "p", "label": "p", "rank": 2},
                      {"id": "q", "label": "q", "rank": 2}, {"id": "a", "label": "a", "rank": 1},
                      {"id": "z", "label": "∅", "rank": 0}],
            "edges": [["p", "x"], ["q", "x"], ["a", "p"], ["a", "q"], ["z", "a"]],
            "steps": [
                {"hl": ["p", "q"], "cap": "A repeated level: p and q both have rank 2. They cannot be members of each other."},
                {"hl": ["a", "p", "q"], "cap": "Both contain a — so their rows differ only in the columns where they differ as containers."},
                {"hl": ["p", "q", "x"], "cap": "A kernel vector can separate p from q: give p weight +1, q weight −1, everything else 0. The constraint at each container of both cancels."},
            ],
            "caption": "A repeated level is a free direction: the two vertices can be weighted against each other "
                       "without violating any row of the matrix.",
        },
        "why": [
            "p: The matrix's nullity `width − rank` is the new invariant this programme found, and this theorem is "
            "the first structural lower bound on it:",
            "f: nullity ≥ |level r|        (no level above r is repeated)",
            "p: The reading is clean. Two vertices at the same rank cannot be members of each other, so a vector that "
            "puts `+1` on one and `−1` on the other is invisible to every row that contains both. The kernel is "
            "where same-level vertices can be traded against each other.",
            "p: Combined with `Von.inj_of_finrank_ker_eq_one`, this gives the sharp criterion: **nullity one ⟺ the "
            "rank profile is injective**. So the extra kernel dimension measures exactly the failure of levels to "
            "separate, which is the same phenomenon that makes the level profile too coarse a classification.",
        ],
        "read": [
            "p: The hypothesis is awkward to state and worth reading slowly: *no rank level strictly above `r` is "
            "repeated*. It is the induction hypothesis for the downward argument, not a property you would normally "
            "assume of a set.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Restrict to a truncation",
                    "b": [
                        "p: The proof works on the matrix truncated to rows of rank `< r` and vectors supported on "
                        "levels `≤ r`. `Von.finrank_ker_truncMulVec_eq` says nullity is unchanged by this truncation, "
                        "so nothing is lost — and the truncated matrix is triangular by level, which is what makes it "
                        "analysable.",
                    ],
                },
                {
                    "t": "Count the domain",
                    "b": [
                        "p: The supported functions on levels `≤ r` form a space of dimension equal to the number of "
                        "vertices there (`Von.finrank_vanishAbove`). The truncated multiplication map has a range, and "
                        "rank–nullity gives",
                        "f: nullity(A) + rank(truncated map) = dim (supported functions)",
                        "p: so a bound on the range gives a bound on the nullity.",
                    ],
                },
                {
                    "t": "The level's indicator vectors are independent in the kernel",
                    "b": [
                        "p: For a vertex `v` at level `r`, the constraint `Σ_{u ∈ v} c_u = 0` involves only vertices of "
                        "rank `< r`. So the rows at levels `≥ r` say nothing about level-`r` weights "
                        "(`Von.mulVec_eq_zero_of_rank_ge`), and the level-`r` block of the matrix is zero — every "
                        "vector supported on level `r` is in the kernel.",
                        "f: |level r| ≤ nullity",
                        "p: This is `Von.card_level_le_finrank_ker`, the theorem the programme calls the counting "
                        "bound, and its proof is dimension bookkeeping on a triangular matrix.",
                    ],
                },
            ],
            "end": [
                "p: **The unexplained part.** `VON-E-056` measures `nullity = max_i |L_i|` holds on 65,184 of 65,536 "
                "sets, which is *tighter* than the theorem. The frontier records that gap as the next question: the "
                "counting bound is proved, the observed extremal tightness is not.",
                "note: This is the one page whose material is genuinely frontier work rather than textbook material. "
                "The paper `VON-P-013` marks §7 with the status of each step: what is proved, what is proved on "
                "paper only, and what is measured.",
            ],
        },
        "paper": "VON-P-013",
    },
]
