"""Concept pages: functions, well-foundedness, rank, ordinals, closure, cardinality, Mostowski."""

CONCEPTS = [
    {
        "slug": "function",
        "title": "Function, injective, bijective",
        "nav": "Functions",
        "theme": "sets",
        "kicker": "Concept · maps between sets",
        "short": "A rule assigning to each input exactly one output; bijective when it pairs things up perfectly.",
        "lede": "A function from `A` to `B` gives every member of `A` exactly one partner in `B`. When no two inputs "
                "share an output it is injective; when every output is used it is surjective; when both, it is a "
                "perfect pairing — a bijection.",
        "needs": ["set"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "a1", "label": "a₁", "rank": 1}, {"id": "a2", "label": "a₂", "rank": 1},
                {"id": "a3", "label": "a₃", "rank": 1},
                {"id": "b1", "label": "b₁", "rank": 0}, {"id": "b2", "label": "b₂", "rank": 0},
            ],
            "edges": [["a1", "b1"], ["a2", "b2"], ["a3", "b2"]],
            "steps": [
                {"hl": ["a1", "b1"], "cap": "f(a₁) = b₁ — every input gets exactly one output."},
                {"hl": ["a2", "a3", "b2"], "cap": "f(a₂) = f(a₃) = b₂. Two inputs share an output, so f is NOT injective: you cannot undo it."},
                {"hl": ["a1", "a2", "a3", "b1", "b2"], "cap": "Both outputs are used, so f IS surjective (onto), but it is not a bijection."},
            ],
            "caption": "Injective = no two arrows land together. Surjective = nothing on the right is missed. "
                       "Bijective = both, i.e. the arrows pair the two columns off exactly.",
        },
        "body": [
            "p: Lean writes a function as `f : α → β`. Three properties matter here, and they are the vocabulary of "
            "the library's biggest theorem:",
            "list: **Injective** — `∀ a b, f a = f b → a = b`. Different inputs, different outputs. You can undo `f`. | "
            "**Surjective** — `∀ b, ∃ a, f a = b`. Every output is hit. | "
            "**Bijective** — both together; then `f` has an inverse `f⁻¹` and the two sets are \"the same size, "
            "arranged\".",
            "p: In Lean a bijection between types is an inhabitant of `α ≃ β`, and it carries its inverse as data. "
            "That is how the library states its central result:",
            "f: Von.ackermannEquiv : ℕ ≃ {x : ZFSet // ZFSet.HF x}",
            "p: read as *the natural numbers and the hereditarily finite sets are the same collection, seen through "
            "different glasses*. See [[t:enc_injective|the proof]].",
            "h: Why injectivity is the hard half",
            "p: Surjectivity of that map is easy to arrange: given a number, its binary digits tell you which members "
            "to pick. Injectivity is the real content — it says the recursion has no collisions, i.e. that a set is "
            "recoverable from its code. The library proves it by strong induction on the code itself, using the fact "
            "that members have strictly smaller codes (`Von.enc_lt_enc_of_mem`).",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Function.Injective   -- ∀ a b, f a = f b → a = b",
            "code: #check Function.Bijective  -- injective ∧ surjective",
            "code: #check Von.enc_injective",
        ],
    },
    {
        "slug": "well-founded",
        "title": "Well-founded relation",
        "nav": "Well-founded",
        "theme": "sets",
        "kicker": "Concept · the reason recursion terminates",
        "short": "A relation with no infinite descending chain — so \"look at the parts first\" always terminates.",
        "lede": "Every recursive definition in this library is justified by one fact: you cannot keep taking members "
                "forever. That is what well-foundedness says, and it is what makes the code a definition rather than "
                "a wish.",
        "needs": ["membership"],
        "body": [
            "p: A relation `r` is **well-founded** when there is no infinite descending chain `a₀ ← a₁ ← a₂ ← ⋯`. "
            "Equivalently: every nonempty collection of things has a minimal element.",
            "p: Membership on these sets is well-founded, and the reason is short: `y ∈ x → rank y < rank x`, and "
            "[[c:rank|rank]] is a natural number, so it cannot decrease forever. This is `ZFSet.mem_wf`.",
            "h: What it buys you",
            "list: **Recursive definitions** — \"define `A x` in terms of `A y` for `y ∈ x`\" is legal, because there "
            "is no circularity to worry about. | **Strong induction** — to prove something for every set it is "
            "enough to prove it assuming it for all members. | **Nilpotency** — a walk in the membership graph "
            "cannot be longer than the height of its endpoint, so a high enough matrix power is zero.",
            "p: The library uses the first two constantly. The third is the bridge to linear algebra: "
            "`Von.pow_adjMatrix_eq_zero` says the adjacency matrix of *any* well-founded relation on a finite type is "
            "nilpotent, with exponent `max height + 1`.",
            "note: Well-foundedness is also why \"the set of all sets that do not contain themselves\" is not a set "
            "here: the universe is built so that no set is a member of itself and no infinite descent exists. "
            "That is a feature — it is what makes the finite theory decidable and countable.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check WellFounded          -- the predicate",
            "code: #check ZFSet.mem_wf        -- ∈ is well-founded on ZFSet",
            "code: -- 'induction x using WellFounded.induction ZFSet.mem_wf' is the standard move",
        ],
    },
    {
        "slug": "rank",
        "title": "Rank",
        "nav": "Rank",
        "theme": "sets",
        "kicker": "Concept · the library's main measurement",
        "short": "How deep a set is nested: the length of the longest chain of members inside it.",
        "lede": "`rank x` is one number per set, measuring nesting depth: `rank ∅ = 0`, and a set's rank is one more "
                "than the largest rank among its members. It is the depth of the picture, and it controls almost "
                "everything else.",
        "needs": ["membership", "well-founded"],
        "viz": "hfset",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]]],
            "caption": "A set of three members. Look at the graph: the deepest chain is ∅ ∈ {∅} ∈ x, which has "
                       "length 2, so rank x = 2. The readout above the graph recomputes rank as you edit.",
        },
        "body": [
            "f: rank ∅ = 0        rank x = 1 + max { rank y : y ∈ x }",
            "p: Read that as a height. A set of members all of rank 0 has rank 1 — it sits one layer up. The empty "
            "set is the floor.",
            "h: Equivalently: the longest chain",
            "f: there is a chain of length n inside x   ⟺   n ≤ rank x",
            "p: That is `ZFSet.memChain_iff`, and it is the form the library actually uses: to bound the rank you "
            "exhibit a chain, and to prove a rank bound you show no longer chain exists. A chain here means a "
            "strictly descending sequence of members, so `rank x` is the supremum of the chain lengths — the length "
            "of the longest one, because lengths are natural numbers.",
            "h: Worked examples",
            "list: `rank ∅ = 0`. | `rank {∅} = 1`. | `rank {∅, {∅}} = 2`. | `rank {{∅}} = 2` — nesting counts, "
            "not size. | `rank {∅, {∅}, {{∅}}} = 3`.",
            "p: Two sets can have the same rank and no members in common; rank says nothing about how wide a set is. "
            "Width is a separate measurement, [[c:width|width]], and the pair `(rank, width)` is the library's "
            "basic coordinate system.",
            "h: Three independent readings of one number",
            "p: The library's most-reused fact is that three quite different things compute the same number:",
            "f: rank x  =  max height of the membership graph  =  log* of the Ackermann code  =  nilpotency index − 1",
            "p: The first is `Von.height_eq_rank`, the second `Von.rank_eq_largest`, the third "
            "`Von.memMatrixTC_nilpotency_index`. None of the three is a definition of the others; each is a theorem, "
            "proved separately, and their agreement is what lets a fact proved about \"nesting\" be spent in "
            "arithmetic or in linear algebra.",
            "note: Rank is an **ordinal** in the general theory, but for hereditarily finite sets it is always a "
            "natural number (`Von.hf_iff_rank_lt_omega`). The library keeps the ordinal type where the proof needs "
            "it, which is why a few statements mention `Ordinal` explicitly.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check ZFSet.rank            -- Ordinal-valued",
            "code: #check ZFSet.memChain_iff    -- rank x = n ↔ a chain of length n",
            "code: #check Von.height_eq_rank",
        ],
    },
    {
        "slug": "ordinal",
        "title": "Ordinal",
        "nav": "Ordinal",
        "theme": "ordinals",
        "kicker": "Concept · the well-ordered sets",
        "short": "A transitive set whose members are totally ordered by `∈` — the set-theoretic counting numbers.",
        "lede": "Ordinals are the sets that behave like counting numbers: transitive, and lined up so that any two are "
                "comparable by membership. The finite ones are exactly the sets this library calls the von Neumann "
                "numerals.",
        "needs": ["transitive-set", "rank"],
        "body": [
            "p: `x` is an **ordinal** (`ZFSet.IsOrdinal x`) when",
            "list: `x` is [[c:transitive-set|transitive]]: every member of a member is a member; | "
            "`∈` is a **total order** on `x`: for distinct `u, v ∈ x`, either `u ∈ v` or `v ∈ u`.",
            "p: The finite ordinals are `∅`, `{∅}`, `{∅, {∅}}`, `{∅, {∅}, {{∅}}}`, … — each one is the set of all "
            "earlier ones. Those are the [[c:numeral-von-neumann|von Neumann numerals]], and the library proves the "
            "two notions coincide for finite sets:",
            "f: Von.exists_vNum_iff_isOrdinal :  (∃ n, x = vNum n) ↔ x.IsOrdinal    (for HF x)",
            "h: Why ordinals matter here",
            "p: Because they are the one subfamily where the representations agree perfectly. On general finite sets "
            "the numeric order of codes is **not** the inclusion order: `A {∅} = 1 ≤ 2 = A {{∅}}` yet "
            "`{∅} ⊄ {{∅}}`. On ordinals it is exact:",
            "f: Von.ordinal_subset_iff_code_le :  S ⊆ T ↔ A S ≤ A T    (S, T ordinals)",
            "p: And the reason is not mysterious once you know that a finite ordinal is a numeral, where both `⊆` and "
            "`≤` of codes reduce to `≤` of indices. The library also characterises exactly which families have this "
            "property: those totally ordered by inclusion (`Von.reflects_iff_chain`), which is "
            "[[t:enc_reflects_iff_isOrdinal|its own theorem]].",
            "h: The asymmetry that makes the library interesting",
            "p: Ordinals are **nested** — `vNum 3` contains `vNum 2` contains `vNum 1`. The other classical "
            "encoding, the [[c:numeral-zermelo|Zermelo numerals]], is **stacked** — each contains only its "
            "predecessor. Both are legitimate encodings of `ℕ`. Their graphs are the two extremes of every "
            "measurement in this library, and one of the papers is devoted to the operational comparison.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check ZFSet.IsOrdinal",
            "code: #check Von.exists_vNum_iff_isOrdinal",
            "code: #check Von.vNum_eq_toZFSet   -- vNum n is literally the ordinal n",
        ],
    },
    {
        "slug": "transitive-set",
        "title": "Transitive set",
        "nav": "Transitive set",
        "theme": "sets",
        "kicker": "Concept · closure under members",
        "short": "A set all of whose members are also subsets of it.",
        "lede": "`x` is transitive when nothing inside a member escapes `x`: if `y ∈ x` and `z ∈ y`, then `z ∈ x`. "
                "It is the property that makes a set's own picture already complete.",
        "needs": ["subset", "membership"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "e", "label": "∅", "rank": 0},
                {"id": "s", "label": "{∅}", "rank": 1},
                {"id": "x", "label": "x", "rank": 2},
                {"id": "j", "label": "junk", "rank": 1},
            ],
            "edges": [["e", "s"], ["s", "x"], ["e", "x"], ["j", "x"]],
            "steps": [
                {"hl": ["x", "s", "e"], "cap": "x = {∅, {∅}}: it contains ∅ and {∅}, and the member of {∅} — namely ∅ — is also in x. Transitive."},
                {"hl": ["j"], "cap": "Add a member j = {{∅}} whose own member {{∅}} is not in x. Now x is NOT transitive: something inside a member has escaped."},
            ],
            "caption": "Transitivity is closure downwards: the picture of x is complete after one step, so the "
                       "transitive closure adds nothing.",
        },
        "body": [
            "f: x transitive   ⟺   ∀ y ∈ x, y ⊆ x   ⟺   ⋃x ⊆ x",
            "p: The [[c:numeral-von-neumann|von Neumann numerals]] are transitive: `vNum 3 = {0,1,2}` contains `2`, "
            "and `2 = {0,1}` is inside `3` as well. So is `∅`. A random finite set usually is not: "
            "`{{{∅}}}` contains `{{∅}}`, whose member `{∅}` is not in `{{{∅}}}`.",
            "h: The library's three uses",
            "list: **Ordinals need it** — being transitive is half the definition. | "
            "**It separates size from depth** — for a transitive set of size `n`, the membership matrix's "
            "characteristic polynomial is `X^(n+1)`, while for a general set the exponent is the width; transitivity "
            "is what makes the two measurements distinguishable "
            "(`Von.charpoly_and_index_of_transitive`). | "
            "**It is a characterisation of the numerals** — the strongest form in the library is elementwise: "
            "every vertex of the closure being transitive is equivalent to `x` being a von Neumann numeral "
            "(`Von.transitive_vertices_iff_vNum`).",
            "h: The closure operator",
            "p: Transitive sets are the fixed points of an operation: the [[c:transitive-closure|transitive closure]] "
            "`tc x` is the smallest transitive set containing `x`. The library proves the closure operator is a "
            "**reflector**: it is monotone, idempotent, extensive, and minimal — and it preserves rank, which is what "
            "makes it safe to replace a set by its closure when building the membership matrix.",
            "note: \"Transitive\" here has nothing to do with transitive relations in the usual sense, though the two "
            "are related: a set is transitive exactly when membership *restricted to the set and its members* is a "
            "transitive relation. The library uses the set-theoretic reading throughout.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check ZFSet.IsTransitive",
            "code: #check Von.vNum_transitive",
            "code: #check Von.transitive_vertices_iff_vNum",
        ],
    },
    {
        "slug": "transitive-closure",
        "title": "Transitive closure",
        "nav": "Transitive closure",
        "theme": "sets",
        "kicker": "Concept · the smallest complete picture",
        "short": "`tc x` collects x together with everything reachable from it by descending membership.",
        "lede": "The transitive closure of a set is the set of all vertices you can reach by going down: `x` itself, "
                "its members, their members, and so on. It is exactly the vertex set of the membership graph.",
        "needs": ["transitive-set", "well-founded"],
        "viz": "hfset",
        "viz_args": {
            "set": [[[], [[]]]],
            "caption": "x = {∅, {∅}}. Its transitive closure is {x, ∅, {∅}} — the three vertices drawn, which is "
                       "exactly what the graph shows. `|tc x| = 3`, the width.",
        },
        "body": [
            "f: Von.Reach x y   :   y is reached from x by a finite descending chain   x = a₀ ∋ a₁ ∋ ⋯ ∋ aₙ = y",
            "f: ZFSet.tc x h   :   the Finset of all such y      (a vertex set, so it can be summed over)",
            "p: For `x = {∅, {∅}}` the closure is `{x, {∅}, ∅}`: three vertices. `x` is always in its own closure "
            "(`Von.self_mem_tc`).",
            "h: Why the library uses it everywhere",
            "p: Because it is the **canonical** vertex set of the picture. Given `x`, the membership graph's vertices "
            "could be any finite transitive set containing `x` — and different witnesses would give different "
            "matrices. The library keeps a witness-indexed version (`memMatrix`) precisely to document the trap, and "
            "uses `tc` for every theorem. So the matrix, its powers, its rank and its characteristic polynomial are "
            "invariants of the *set*, not of a choice.",
            "h: Properties proved",
            "list: **Witness-independent** — `tc` does not depend on the proof that `x` is finite (`Von.tc_congr`). | "
            "**Closed** — a member of a member of the closure is in the closure (`Von.tc_closed`). | "
            "**Minimal** — `tc x` sits inside every transitive superset of `x`, except possibly for `x` itself "
            "(`Von.tc_subset_of_transitive`). | "
            "**Rank-preserving** — `rank` is unchanged and vertices other than the root have strictly smaller rank "
            "(`Von.rank_lt_of_reach_of_ne`). | "
            "**Bounded** — `|tc x| ≤ 1 + T(rank x)`, the sharp width bound.",
            "note: The closure is a `Finset`, not a set: it is a *list of vertices* with no duplicates, which is what "
            "lets the library sum over it and index a matrix by it. The distinction `ZFSet` vs `Finset ZFSet` "
            "cost this project several failed proofs, and it is worth knowing when reading the Lean: `tc x` is a "
            "finset, so `∈` into it is `Finset.mem`, not `ZFSet.mem`.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check ZFSet.tc",
            "code: #check Von.Reach",
            "code: #check Von.card_tc_le_succ_tower   -- |tc x| ≤ 1 + T(rank x)",
        ],
    },
    {
        "slug": "cardinality",
        "title": "Cardinality",
        "nav": "Cardinality",
        "theme": "sets",
        "kicker": "Concept · size",
        "short": "How many members a set has — which is also the number of 1-bits in its code.",
        "lede": "`|x|` counts the members of `x`. Two facts make it useful here: it is computable from the code as a "
                "popcount, and it is the quantity whose total over a closure gives the edge count.",
        "needs": ["set", "membership"],
        "viz": "codebits",
        "viz_args": {
            "S": [[]], "T": [[], [[]]], "bits": 6,
            "caption": "The code is a bit row: one bit per possible member. `|x|` is literally the number of bits "
                       "switched on, and adding a member switches exactly one more on. Click bits to watch the count "
                       "change.",
        },
        "body": [
            "f: |x| = number of members of x = number of 1-bits in A x = (A x).bitIndices.length",
            "p: That identity is `Von.card_eq_bitIndices_length`, and it converts a set-theoretic counting question "
            "into a bit-counting question. Underneath it is the injectivity of the code: distinct members get "
            "distinct codes, so distinct bit positions.",
            "h: The totalised version, and why it exists",
            "p: `ZFSet.elems x` needs a proof that `x` is finite, which makes sums over closures *dependently typed*: "
            "`E(S)` and `E(T)` for two different sets live in different types, so a theorem comparing them cannot "
            "even be stated. The library's fix is a **total** function:",
            "f: Von.setCard v = |v|   if v is hereditarily finite,   and 0 otherwise",
            "p: `setCard` is a plain function of one argument, so everything rewriting works. With it the edge count "
            "becomes `E(x) = Σ_{v ∈ tc x} setCard v` (`Von.edgeCount_eq_sum_setCard`) and monotonicity under "
            "inclusion takes three `Finset` lemmas instead of four failed attempts. This is the library's clearest "
            "example of a *representation* fix to a mathematical problem.",
            "h: Cardinality facts used later",
            "list: `|vNum n| = n` — the numeral `n` has `n` members. | `|x| ≤ 2^(rank x)` — a crude but useful "
            "bound. | The level-count theorem: the number of sets of rank `k` is `T(k+1) − T k`. | "
            "`|tc x| ≤ 1 + T(rank x)` — the sharp bound on how many vertices a set of rank `r` can have.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.setCard",
            "code: #check Von.card_eq_bitIndices_length",
            "code: #check Von.vNum_card",
        ],
    },
    {
        "slug": "mostowski",
        "title": "Mostowski collapse",
        "nav": "Mostowski collapse",
        "theme": "graphs",
        "kicker": "Concept · a graph turned back into a set",
        "short": "Turn a well-founded extensional graph into a set by collapsing each vertex to the set of its predecessors' collapses.",
        "lede": "The collapse is the dictionary in one direction: a finite picture becomes a set. It is injective, and "
                "on the membership graph it is the identity — which is why \"every set is a picture and every picture "
                "is a set\" is a theorem here, not a slogan.",
        "needs": ["well-founded", "membership-graph", "rank"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "p", "label": "p", "rank": 2}, {"id": "q", "label": "q", "rank": 1},
                {"id": "r", "label": "r", "rank": 1}, {"id": "z", "label": "z", "rank": 0},
            ],
            "edges": [["q", "p"], ["r", "p"], ["z", "q"], ["z", "r"]],
            "steps": [
                {"hl": ["z"], "cap": "z has no predecessors, so it collapses to the empty set: collapse z = ∅."},
                {"hl": ["q", "r", "z"], "cap": "q and r both have z as their only predecessor, so collapse q = collapse r = {∅}."},
                {"hl": ["p", "q", "r"], "cap": "p's predecessors are q and r, so collapse p = {collapse q, collapse r} = {{∅}}."},
                {"hl": ["q", "r"], "dim": ["p"], "cap": "q ≠ r but they collapse to the same set — the graph is not extensional (they have identical predecessors). Injectivity of the collapse is exactly extensionality."},
            ],
            "caption": "The collapse is computed bottom-up: each vertex becomes the set of its predecessors' images. "
                       "Distinct vertices with identical predecessor sets collide — that is the one hypothesis the "
                       "theorem needs.",
        },
        "body": [
            "f: collapse a = { collapse b : b → a is an edge }",
            "p: Defined by well-founded recursion, so it always terminates. Three theorems make it a usable "
            "dictionary:",
            "list: `Von.mem_collapse` — membership in the result is exactly the edge relation. | "
            "`Von.collapse_injective` — on an **extensional** graph (distinct vertices have distinct predecessor "
            "sets) the collapse is injective. | "
            "`Von.collapse_memGraph` — collapsing the membership graph of a set returns that set.",
            "p: The last is the round trip, and it is the finite Mostowski collapse theorem: the construction is not "
            "merely a map into sets, it is a bijection between isomorphism classes of finite extensional "
            "well-founded graphs and finite sets. The library also proves the sharp form: two rooted graphs have the "
            "same collapse at the root **iff** they are rooted-isomorphic "
            "(`Von.rootedIso_iff_collapse_eq`).",
            "h: Why the hypothesis is extensionality, and not something else",
            "p: Drop extensionality and two vertices with the same predecessors become the same set — exactly the "
            "failure the stepper above shows. Drop well-foundedness and the recursion has no floor. Nothing else is "
            "needed: finiteness is only used to make the recursion computable as a `Finset` fold.",
            "note: The practical consequence for this site: a picture and a bracket expression are two notations for "
            "one object, and the theorem that says so is `Von.collapse_memGraph`. When a page draws a set as a "
            "graph, that drawing is not an illustration of the set — it *is* the set, up to the canonical vertex "
            "naming.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.collapse",
            "code: #check Von.collapse_injective",
            "code: #check Von.collapse_memGraph   -- round trip: the finite Mostowski theorem",
        ],
    },
]
