"""Concept pages: sets, membership, inclusion, finiteness, rank, ordinals, closure."""

CONCEPTS = [
    {
        "slug": "set",
        "title": "Set",
        "nav": "Set",
        "theme": "sets",
        "kicker": "Concept · the object",
        "short": "A collection of things, described only by which things are in it.",
        "lede": "A set is a collection, and the only thing that matters about it is which things it contains. "
                "Order does not exist, repetition does not exist, and there is no separate \"structure\" layer: "
                "`{a, b}` and `{b, a, b}` are the same set.",
        "needs": [],
        "viz": "hfset",
        "viz_args": {
            "set": [[], [[]]],
            "caption": "A set built out of brackets. Click a member to see it highlighted in the picture on the right; "
                       "`+` adds an empty set as a member, `−` removes one. The numbers underneath (code, rank, size) are "
                       "defined on the next few pages — this is the object they are computed from.",
        },
        "body": [
            "p: We write `{a, b, c}` for the set whose members are `a`, `b`, `c`, and `∅` for the set with no members "
            "at all. The library only ever talks about **finite** sets, so you can always write one out by listing "
            "everything in it.",
            "f: {∅, {∅}}   is the set whose members are   ① ∅   ② {∅}",
            "p: The symbol `∈` is read \"is a member of\". So `∅ ∈ {∅, {∅}}` and `{∅} ∈ {∅, {∅}}`, but "
            "`{{∅}} ∉ {∅, {∅}}` — that set `{{∅}}` is not one of the two things listed.",
            "h: Why anyone cares about such a bare object",
            "p: Because \"describe a thing only by what it contains\" turns out to be enough to build the counting "
            "numbers, ordered pairs, functions, and — as this library shows — a complete picture of the thing as a "
            "graph and as a number. When you remove every incidental detail, what is left is a structure you can "
            "compare across representations.",
            "h: The two notations on this site",
            "list: `∅` — the empty set. | `{x}` — the set whose only member is `x`, called a **singleton**. | "
            "`{x, y}` — two members. | `x ∈ A` — `x` is a member of `A`; `x ∉ A` — it is not.",
            "p: Brackets nest: `{{∅}}` is a set with one member, and that member is `{∅}`, which is itself a set with "
            "one member, `∅`. Nothing stops a set containing a set containing a set. That nesting is what gives the "
            "library its main measurement, [[c:rank|rank]].",
            "note: A set is not a bag and not a list. `{a, a}` is just `{a}`. This is why the library can use sets as "
            "keys and why the code on the next pages can be injective: there is exactly one set with a given membership.",
        ],
        "aside": [
            "h: In Lean",
            "code: -- ZFSet is Mathlib's material set type; HF is the finite-set predicate",
            "code: #check ZFSet           -- the type of sets",
            "code: #check ZFSet.HF        -- the property 'hereditarily finite'",
            "code: example : (∅ : ZFSet) ∈ ({∅, {∅}} : ZFSet) := by simp",
        ],
    },
    {
        "slug": "membership",
        "title": "Membership and extensionality",
        "nav": "Membership",
        "theme": "sets",
        "kicker": "Concept · the relation",
        "short": "Two sets are equal exactly when they have the same members.",
        "lede": "There is one relation in set theory, `∈`, and one rule that decides equality: sets with the same "
                "members are the same set. Everything else in the library is built from these two facts.",
        "needs": ["set"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "a", "label": "a", "rank": 1},
                {"id": "b", "label": "b", "rank": 1},
                {"id": "A", "label": "A", "rank": 0},
                {"id": "B", "label": "B", "rank": 0},
            ],
            "edges": [["a", "A"], ["b", "A"], ["a", "B"], ["b", "B"]],
            "steps": [
                {"hl": ["A"], "cap": "A has members a and b."},
                {"hl": ["B"], "cap": "B has members a and b as well."},
                {"hl": ["a", "b", "A", "B"], "cap": "Two sets with the same members are the same set: A = B. There is nothing else to compare."},
            ],
            "caption": "Extensionality is the whole of set equality. A picture can only distinguish sets by which "
                       "boxes point at which — the boxes themselves carry no other label.",
        },
        "body": [
            "p: **Extensionality.** If every member of `A` is a member of `B` and vice versa, then `A = B`. "
            "Formally: `(∀ x, x ∈ A ↔ x ∈ B) → A = B`. The library gets this from Lean's `ZFSet`, where sets are "
            "quotiented by exactly this rule.",
            "p: That single rule has a sharp consequence, and it is the one the whole programme leans on: **a set is "
            "determined by its members and by nothing else.** No name, no ordering, no history. So if you can "
            "recover the members, you have recovered the set.",
            "h: What follows immediately",
            "list: `{a, b} = {b, a}` — there is no order to recover. | "
            "`{a, a} = {a}` — there is no multiplicity to recover. | "
            "There is no set of all sets that do not contain themselves — `ZFSet` is a well-founded universe, "
            "so `x ∈ x` is impossible for every set in this library. | "
            "A set with no members is `∅`, so **if `x` has no members then `x = ∅`** — used constantly.",
            "h: The trap this creates",
            "p: Extensionality makes **isomorphism vacuous** for these objects. In graph theory two different graphs "
            "can have the same shape; for sets, two structures with the same membership pattern are literally the same "
            "set. The library has a theorem about this (`Von.isIso_iff_bijective` and the surrounding notes): the "
            "\"isomorphism\" arrow between sets carries no information that equality does not already carry. "
            "That is why the interesting comparisons in this library are between *different representations* of one "
            "set, not between two sets of the same shape.",
            "h: `∈` is a well-founded relation here",
            "p: No set in this library is a member of itself, and there is no infinite descending chain "
            "`x₀ ∋ x₁ ∋ x₂ ∋ ⋯`. That is what makes recursion on membership legal — which is how the "
            "[[c:ackermann-code|Ackermann code]] is defined, and why every set here has a finite "
            "[[c:rank|rank]].",
        ],
        "aside": [
            "h: In Lean",
            "code: -- extensionality is a theorem, usable as a tactic",
            "code: example {A B : ZFSet} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := ZFSet.ext h",
            "code: -- no set is a member of itself; the library states this per case,",
            "code: -- e.g. Von.nat_not_mem_self (numerals) and Von.not_mem_of_mem_tc (the root)",
        ],
    },
    {
        "slug": "subset",
        "title": "Subset and inclusion",
        "nav": "Subset",
        "theme": "sets",
        "kicker": "Concept · the relation between sets",
        "short": "`S ⊆ T` means every member of S is a member of T.",
        "lede": "Inclusion is the relation the entire library keeps asking about: does the Ackermann code preserve "
                "it, does the numeric order reflect it, does the edge count respect it. Getting `⊆` right is what "
                "makes those questions precise.",
        "needs": ["set", "membership"],
        "body": [
            "f: S ⊆ T   ⟺   ∀ x, x ∈ S → x ∈ T",
            "p: Inclusion is a **partial** order, not a total one. Given two sets, usually neither contains the other. "
            "That is exactly the phenomenon the library measures: the [[c:width|width]] counts the boxes, the "
            "[[c:level-profile|level profile]] counts them level by level, and the incomparable pairs measure how far "
            "a picture is from being a single line.",
            "h: A worked example",
            "f: S = {∅, {∅}}      T = {∅, {∅}, {{∅}}}",
            "list: `S ⊆ T` — both members of `S` are listed in `T`. | `T ⊄ S` — `{{∅}}` is in `T` and not in `S`. | "
            "`S ∩ T = S` and `S ∪ T = T`, which is the general pattern: `S ⊆ T` iff `S ∩ T = S`.",
            "p: That last equivalence is not a curiosity — it is the proof of the library's sharpest dictionary entry. "
            "The [[c:ackermann-code|code]] turns `∩` into bitwise and, so `S ⊆ T` becomes "
            "`A S &&& A T = A S`: a **bit test**. See [[t:subset_iff_land_eq|inclusion is bitwise containment]].",
            "h: Two kinds of inclusion that are easy to confuse",
            "list: `S ⊆ T` — every member of `S` is a member of `T`. | "
            "`S ∈ T` — `S` itself is one of the things `T` contains. These are different: `∅ ⊆ {∅}` and also "
            "`∅ ∈ {∅}`; but `{∅} ⊆ {∅}` while `{∅} ∉ {∅}` (which would be a set containing itself).",
            "warn: The confusion is not cosmetic. The Zermelo numerals are stacked so that `chain m ⊆ chain n` holds "
            "only when `m = n` or `m = 0`, while the von Neumann numerals are nested so that `vNum m ⊆ vNum n` exactly "
            "when `m ≤ n`. Same index, opposite inclusion behaviour — see [[c:numeral-zermelo|Zermelo numerals]].",
        ],
        "aside": [
            "h: In Lean",
            "code: example {S T : ZFSet} (h : S ⊆ T) (x : ZFSet) (hx : x ∈ S) : x ∈ T := h hx",
            "code: -- 'proper subset' is written S ⊂ T",
        ],
    },
    {
        "slug": "union-intersection",
        "title": "Union, intersection, difference",
        "nav": "∪, ∩, ∖",
        "theme": "sets",
        "kicker": "Concept · operations",
        "short": "Combining two sets by taking members from one, both, or only one of them.",
        "lede": "Four operations turn sets into a Boolean algebra: union collects members, intersection keeps the "
                "shared ones, difference removes them, and symmetric difference keeps the ones that belong to exactly "
                "one side. Each has an exact arithmetic counterpart in the code.",
        "needs": ["set", "subset"],
        "body": [
            "f: S ∪ T = {x : x ∈ S or x ∈ T}          S ∩ T = {x : x ∈ S and x ∈ T}",
            "f: S ∖ T = {x : x ∈ S and x ∉ T}          S △ T = (S ∖ T) ∪ (T ∖ S)",
            "h: Worked example",
            "f: S = {∅, {∅}}      T = {{∅}}",
            "list: `S ∪ T = {∅, {∅}, {{∅}}}` — three members. | `S ∩ T = {∅}`? No: `∅` is in `S` but not in `T`; "
            "the shared member is nothing, so `S ∩ T = ∅`. | `S ∖ T = {∅, {∅}} = S` — nothing was removed. | "
            "`S △ T = S ∪ T` — the two sets share no members.",
            "h: The arithmetic image",
            "p: Under the [[c:ackermann-code|Ackermann code]] each row above becomes a machine operation on "
            "natural numbers, and the library proves all four:",
            "f: A(S ∪ T) = A S + A T      (when S, T share no members)",
            "f: A(S ∩ T) = A S &&& A T    A(S ∖ T) = A S - A(S ∩ T)    A(S △ T) = A S ^^^ A T",
            "p: The additive law is the one with content: it says the code is a **monoid homomorphism** from sets "
            "under disjoint union to numbers under addition. [[t:enc_union|That theorem]] is why the code is a "
            "usable encoding rather than merely a bijection.",
            "note: `∪` is only additive when the sets are disjoint. For overlapping sets the honest law carries an "
            "intersection term (inclusion–exclusion): `A(S∪T) + A(S∩T) = A S + A T`, proved as "
            "`Von.enc_union_add_inter`. The library states it additively because natural-number subtraction "
            "truncates at zero and would make the identity false-looking.",
        ],
        "aside": [
            "h: In Lean",
            "code: -- disjoint union is the additive case of enc",
            "code: #check @Von.enc_union        -- enc (S ∪ T) = enc S + enc T  (disjoint)",
            "code: #check @Von.enc_inter        -- enc (S ∩ T) = enc S &&& enc T",
            "code: #check @Von.enc_symmDiff     -- enc (S △ T) = enc S ^^^ enc T",
        ],
    },
    {
        "slug": "finite",
        "title": "Finite",
        "nav": "Finite",
        "theme": "sets",
        "kicker": "Concept · size",
        "short": "A set is finite when you can list all its members and stop.",
        "lede": "Every set in this library is finite, and that is what lets the code be a natural number: a finite "
                "set has finitely many members, so a sum over them terminates.",
        "needs": ["set", "cardinality"],
        "body": [
            "p: A set is **finite** when there is a natural number `n` and a listing of its members of length `n`. "
            "The library's `ZFSet.IsFinite` is Mathlib's notion for material sets, and `Von.SetTheory.ZFFinite` "
            "closes the gaps around it: finite sets are closed under `ofFinset`, and the powerset of a finite set "
            "is finite.",
            "h: The two facts the rest of the library needs",
            "list: **A finite set can be enumerated**, so `∑_{y ∈ x} f y` is a finite sum — this is what makes the "
            "recursive definition of the code legal. | **Membership strictly decreases the code**, proved as "
            "`Von.enc_lt_enc_of_mem`: `y ∈ x → A y < A x`. That converts \"induct on the nesting\" into "
            "\"induct on a natural number\", which is the form Lean prefers.",
            "h: Finiteness is not the same as being small",
            "p: A finite set can be enormous. There are 65,536 sets of [[c:rank|rank]] below 5, and the code of the "
            "deepest of them is 65,535 — but the code of a modest-looking set like `{{∅, {∅}}}` is much larger than "
            "the set looks, because the code grows like a tower of twos in the nesting depth "
            "([[c:tower|see the tower]]).",
            "p: The library measures finiteness in three different ways, and their agreement is a theorem, not an "
            "assumption:",
            "f: x is finite  ⟺  rank x < ω  ⟺  x is in the range of the Ackermann code",
            "p: The middle form is `Von.HF.rank_lt_omega`; the last is surjectivity of the encoding, "
            "`Von.enc_surjective`. So \"hereditarily finite\" (the next page) is not an extra hypothesis bolted on: "
            "it is the same condition as having a finite rank, which is the same as having a code.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check ZFSet.IsFinite      -- Mathlib's finiteness for material sets",
            "code: #check Von.HF              -- this library's hereditarily-finite predicate",
            "code: #check Von.hf_iff_rank_lt_omega",
        ],
    },
    {
        "slug": "hereditarily-finite",
        "title": "Hereditarily finite set",
        "nav": "Hereditarily finite",
        "theme": "sets",
        "kicker": "Concept · the objects of the library",
        "short": "A finite set all of whose members are finite, and whose members' members are finite, and so on.",
        "lede": "`HF x` says: `x` is finite, every member of `x` is finite, every member of a member is finite, and so "
                "on down to `∅`. These are the objects the whole library is about — and they are exactly the sets "
                "that can be written down with brackets alone.",
        "needs": ["finite", "rank"],
        "body": [
            "p: A set is **hereditarily finite** when its transitive closure is finite — equivalently, when the "
            "nesting terminates and every set you meet on the way down is finite. `∅` is HF; `{∅}` is HF; "
            "`{{{∅}}}` is HF. A set whose member is an infinite set is not.",
            "p: The predicate is `ZFSet.HF`, and it comes with closure properties the library needs: `HF` is closed "
            "under `insert`, `union`, `sep`, `sUnion`, `ofFinset`, intersection, difference, product, and powerset. "
            "So the operations of the previous page preserve the class.",
            "h: Why this class and not all sets",
            "list: **It can be enumerated.** There are countably many HF sets, and the library builds an explicit "
            "bijection with `ℕ` ([[t:enc_injective|the Ackermann equivalence]]). | "
            "**It is the class where `rank` is a natural number.** `HF x ↔ rank x < ω`. | "
            "**It is closed under everything the library does**, so no theorem needs a side condition about "
            "straying outside the class.",
            "h: The counting theorem",
            "p: The class is not just countable, it is counted exactly, level by level. Write `T r` for the tower "
            "`0, 1, 2, 4, 16, 65536, …` (each entry is two to the previous). Then",
            "f: #{x : HF x and rank x < r} = T r        #{x : rank x = k} = T(k+1) − T k",
            "p: The first is `Von.card_hfRankLt`, the second `Von.card_hfRankEq`. So the HF sets are not a vague "
            "collection: below rank 3 there are exactly 4 of them, below rank 4 exactly 16, below rank 5 exactly "
            "65,536 — which is why the experiments in this repository can be exhaustive at that scale.",
            "note: The name is standard (and old). What is not standard is that this library proves the class has a "
            "**code** that is itself a monoid homomorphism, and that the class's graph invariants have sharp "
            "extremes. The mathematics is classical; the machine-checked interface is the contribution.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check ZFSet.HF            -- the class",
            "code: #check ZFSet.hf_empty      -- ∅ is HF",
            "code: #check ZFSet.hf_singleton  -- {x} is HF when x is",
            "code: #check Von.card_hfRankLt   -- exactly T r sets below rank r",
        ],
    },
]
