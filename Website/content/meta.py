"""Site metadata: the front page, the reading order, and the guided tour."""

META = {
    "title": "Von",
    "tagline": "An interactive reading of a Lean 4 library about representation.",
    "hero_title": "What survives when you change the representation?",
    "hero_lede": (
        "A finite set can be written as brackets, as a single natural number, as a 0/1 matrix, "
        "as a picture. This library proves exactly which facts each written form keeps, which it "
        "destroys, and what the change costs. Nothing here is asserted: every statement on this "
        "site is copied from a machine-checked Lean declaration, and the proof of each one is in "
        "the repository."
    ),
    "theme_blurbs": {
        "sets": "The objects: finite sets, membership, rank, and the collapse that turns a graph back into a set.",
        "codes": "One number per set. Addition, intersection and symmetric difference become machine arithmetic.",
        "graphs": "The picture: a set is a directed graph, and its edge count measures how tangled it is.",
        "matrices": "The same picture as a 0/1 matrix: nilpotency, characteristic polynomial, and a rank nobody expected.",
        "ordinals": "The two classical ways to write the counting numbers as sets — and they are the two extreme graphs.",
        "comb": "The counting lemmas the proofs run on, including two that were missing from Mathlib.",
    },
    "howto": [
        "p: This site has two kinds of page. **Concept pages** define one idea in plain English with a worked "
        "example — no background assumed. **Theorem pages** give the exact Lean statement, a plain-English reading "
        "of it, an interactive diagram, and a step-by-step walkthrough of the real proof.",
        "list: Start with the guided tour if the words \"hereditarily finite\" mean nothing to you. | "
        "Every page links the concepts it uses, so you can always follow a word you do not know. | "
        "The [[c:ackermann-code|Ackermann code]] is the one idea the whole library is built around; it is worth four minutes. | "
        "[[t:edgeCount_eq_iff_exists_chain|The edge-count squeeze]] is the result a mathematician will want first.",
        "p: **On honesty.** The mathematics here is largely classical — the Ackermann bijection, Mostowski collapse, "
        "the von Neumann and Zermelo numerals, the `log*` of a tower. What the library contributes is the "
        "machine-checked form, the transfers between representations, and a handful of statements that were not "
        "written down before. Where a page states a result that exists in the literature, it says so.",
    ],
    "concept_order": [
        "set", "membership", "subset", "union-intersection", "finite", "hereditarily-finite",
        "function", "well-founded", "rank", "ordinal", "transitive-set", "transitive-closure",
        "cardinality", "binary", "ackermann-code", "tower",
        "numeral-von-neumann", "numeral-zermelo", "chain",
        "graph", "digraph", "membership-graph", "path", "tree", "clique", "bipartite-graph",
        "width", "level-profile", "walk",
        "mostowski",
        "matrix", "nilpotent", "charpoly", "matrix-rank", "minor",
        "double-counting",
    ],
    "tour": [
        ("c", "set", "What a set is, and why brackets are a complete description."),
        ("c", "membership", "One relation, `∈`, and the rule that makes sets equal or different."),
        ("c", "subset", "Inclusion: the relation the whole library keeps asking about."),
        ("c", "finite", "Finite, and the surprising fact that a set can be finite by being small all the way down."),
        ("c", "hereditarily-finite", "The objects of the library: sets whose elements, and elements of elements, are finite."),
        ("c", "ackermann-code", "One number that remembers everything. Start here if you read one page."),
        ("c", "binary", "Why that number is a row of bits, and why set operations are bit operations."),
        ("t", "enc_injective", "Proof that no two sets get the same number — with a diagram you can step through."),
        ("t", "subset_iff_land_eq", "Inclusion becomes a bit test: `S ⊆ T` exactly when `S &&& T = S`."),
        ("c", "rank", "How deep a set is nested. The library's main measurement."),
        ("c", "tower", "The tower of twos, and why rank is the iterated logarithm of the code."),
        ("c", "graph", "The same set drawn as a graph: boxes and arrows."),
        ("c", "membership-graph", "The membership graph: every set is a picture, and every picture is a set."),
        ("t", "memMatrixTC_nilpotency_index", "The picture's depth is the matrix's nilpotency index."),
        ("c", "width", "How many boxes the picture has — the second main measurement."),
        ("t", "edgeCount_squeeze", "Arrow counts are squeezed between two formulas. The extremes are the numerals."),
        ("c", "numeral-von-neumann", "The nested numerals: the densest possible set graph."),
        ("c", "numeral-zermelo", "The stacked numerals: the sparsest possible set graph."),
        ("t", "edgeCount_eq_choose_iff", "Only the nested numerals reach the ceiling."),
        ("c", "matrix-rank", "A measurement of the matrix that is *not* the depth — and why that matters."),
    ],
}
