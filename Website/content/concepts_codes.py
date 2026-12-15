"""Concept pages: binary, the Ackermann code, the tower of twos."""

CONCEPTS = [
    {
        "slug": "binary",
        "title": "Binary and bitwise operations",
        "nav": "Binary and bits",
        "theme": "codes",
        "kicker": "Concept · base 2",
        "short": "Writing a number as a sum of distinct powers of two, i.e. as a row of on/off switches.",
        "lede": "Any natural number is one sum of distinct powers of two, and that sum is unique. So a number is a "
                "set of positions — which is why a number can stand for a set.",
        "needs": ["finite"],
        "viz": "codebits",
        "viz_args": {
            "S": [[]], "T": [[], [[]]], "bits": 6,
            "caption": "Two sets as bit rows, bit 5 on the left. Click a bit to add or remove that member. The ∩, ∪, "
                       "△ rows underneath are computed with `&`, `|`, `^` — the operations of the library's theorems.",
        },
        "body": [
            "f: 11 = 8 + 2 + 1 = 2³ + 2¹ + 2⁰ = 0b1011",
            "p: The positions with a 1 — here 0, 1, 3 — are the **bit indices** of 11. Every natural number has "
            "exactly one such description, and that uniqueness is the reason a set can be encoded as a number "
            "without information loss.",
            "h: The four operations, in two columns",
            "f: arithmetic      bitwise           on bits",
            "f: a + b           a | b             union of positions",
            "f: — (no direct)   a & b             intersection of positions",
            "f: a - b           a & ~b            difference of positions",
            "f: — (no direct)   a ^ b             positions in exactly one",
            "p: Bitwise and, or, exclusive-or are computed independently at each position, which is why they "
            "correspond exactly to intersection, union and symmetric difference *of the underlying sets*. Addition "
            "does too, but only when the positions do not overlap — otherwise carries mix them.",
            "h: The three facts the library turns into theorems",
            "list: **Bit i of `n` is on exactly when some member has code `i`** — `Von.testBit_enc`. | "
            "**The number of 1-bits is the number of members** — `Von.card_eq_bitIndices_length`. | "
            "**Containment of bit sets is a bit test**: `a & b = a` exactly when every 1-bit of `a` is a 1-bit of "
            "`b` (`Von.subset_iff_land_eq`).",
            "note: `log*` — the iterated logarithm used later — is \"how many times you can take the logarithm before "
            "reaching 1\". On bit rows it is roughly \"how many times you can find the highest bit\". The library's "
            "version is the tower of twos, defined on the [[c:tower|next page]].",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Nat.testBit          -- bit i of n",
            "code: #check Nat.land            -- written &&&  : bitwise and",
            "code: #check Von.testBit_enc",
        ],
    },
    {
        "slug": "ackermann-code",
        "title": "The Ackermann code",
        "nav": "Ackermann code",
        "theme": "codes",
        "kicker": "Concept · the central object",
        "short": "A(x) = Σ_{y ∈ x} 2^(A y) — one natural number per finite set, and no two sets share one.",
        "lede": "Give each member of a set a number, then switch on the bit at that number. The result is a single "
                "natural number that remembers the entire set, including how it is nested. That is the Ackermann code, "
                "and every theorem on this site is about what it does and does not preserve.",
        "needs": ["binary", "hereditarily-finite", "membership"],
        "viz": "hfset",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "Edit the set and watch the code change. Each member contributes 2^(its own code), so a member "
                       "that is itself complicated contributes an enormous amount. The code is shown in decimal and "
                       "in binary.",
        },
        "body": [
            "f: A(∅) = 0        A(x) = Σ_{y ∈ x} 2^(A y)",
            "p: The definition is a recursion on membership, which terminates because of "
            "[[c:well-founded|well-foundedness]]. It is the classical Ackermann encoding (also called the Ackermann "
            "bijection), and the library's contribution is not the formula but the complete machine-checked "
            "dictionary that comes with it.",
            "h: Four values, by hand",
            "f: A(∅)            = 0                       (no members, no bits)",
            "f: A({∅})          = 2^0            = 1",
            "f: A({{∅}})        = 2^1            = 2",
            "f: A({∅, {∅}})     = 2^0 + 2^1      = 3",
            "f: A({{{∅}}})      = 2^2            = 4      — nesting is what gets expensive",
            "p: Note `{∅, {∅}}` and `{{∅}}` have codes 3 and 2: two different sets, two different numbers. And no two "
            "sets can collide, which is the theorem `Von.enc_injective` — see "
            "[[t:enc_injective|the walkthrough]].",
            "h: What the code preserves",
            "list: **Membership**: the members of `x` are exactly the bit positions of `A x` — `Von.testBit_enc`. | "
            "**Size**: `|x|` is the number of 1-bits. | "
            "**Disjoint union**: `A(S ∪ T) = A S + A T` when `S`, `T` share nothing. | "
            "**Intersection**: `A(S ∩ T) = A S &&& A T`. | "
            "**Symmetric difference**: `A(S △ T) = A S ^^^ A T`. | "
            "**Depth**: `rank x` is exactly `log*` of `A x`, in the sharp tower sense "
            "([[c:tower|tower]]). | "
            "**Inclusion**: `S ⊆ T` iff `A S &&& A T = A S` — a bit test, not a numeric comparison.",
            "h: What it does not preserve",
            "p: **The numeric order is not the inclusion order.** `A {∅} = 1 ≤ 2 = A {{∅}}`, yet "
            "`{∅} ⊄ {{∅}}`. So a smaller code does not mean a smaller set. That failure is a theorem "
            "(`Von.enc_mono_not_reflect`), and characterising exactly when numeric order *does* track inclusion is "
            "one of the library's results: only on families totally ordered by inclusion, and on ordinals in "
            "particular ([[t:enc_reflects_iff_isOrdinal|see it]]).",
            "p: Nor does the code respect cardinality in any useful way: `A {{∅}} = 2` is tiny while "
            "`A(chain 5)` is 65,536. The code is a *complete* record, not a compact one; its virtue is that the "
            "record is arithmetic.",
            "note: The code is **noncomputable** in the library (`Von.enc` uses classical choice to enumerate a "
            "finiteness witness). That is a proof-engineering detail, not a mathematical one: the value does not "
            "depend on the witness (`Von.enc_proof_irrel`), and an executable version is tabulated in "
            "`Research/Experiments/Ackermann.lean` and agrees on the first values `0, 1, 3, 11, 2059`.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.enc            -- the encoding",
            "code: #check Von.enc_eq         -- its defining recursion",
            "code: #check Von.ackermannEquiv -- ℕ ≃ {x // HF x}",
            "code: #check Von.subset_iff_land_eq",
        ],
    },
    {
        "slug": "tower",
        "title": "The tower of twos, and log*",
        "nav": "Tower and log*",
        "theme": "codes",
        "kicker": "Concept · the growth of the code",
        "short": "T(0)=0, T(n+1)=2^T(n): 0, 1, 2, 4, 16, 65536, … — the exact ruler for the code's size.",
        "lede": "Each level of nesting multiplies the code by roughly a tower, so the code explodes. The tower of "
                "twos is the precise staircase: a set of rank `r` has a code between `T r` and `T (r+1)`, and that "
                "bracket is sharp at both ends.",
        "needs": ["binary", "rank"],
        "viz": "tower",
        "viz_args": {
            "rank": 3,
            "caption": "Drag the slider: the bar heights are `T r = 0,1,2,4,16,65536` on a log scale. The selected "
                       "bar is the code of the Zermelo numeral of that rank — the smallest code any set of that rank "
                       "can have.",
        },
        "body": [
            "f: T 0 = 0        T(n+1) = 2 ^ T n        T = 0, 1, 2, 4, 16, 65536, 2^65536, …",
            "p: The name is deliberate: `T 4 = 16` and `T 5 = 65536`, but `T 6` already has 19,729 digits. The "
            "growth is not exponential, it is a tower — which is why `log*` (the number of times you must take the "
            "logarithm to get down to 1) is the right inverse.",
            "h: The theorem that makes it exact",
            "f: rank x = r   ⟹   T r  ≤  A x  <  T (r+1)",
            "p: The lower bound is `Von.EncTower_le_enc`, the upper `Von.EncTower_le_enc_lt`; together "
            "`Von.EncTower_le_enc_lt`. Both are sharp: `chain r` — the stack `∅, {∅}, {{∅}}, …` — attains `T r` "
            "exactly (`Von.EncTower_rank_tight`), so rank really is the iterated logarithm of the code in the "
            "strictest available sense.",
            "h: The counting consequence",
            "f: #{x : rank x < r} = T r",
            "p: `Von.card_hfRankLt`. So the tower is not only a ruler for one set's code, it is the *count* of the "
            "sets below a rank. Below rank 5 there are exactly 65,536 hereditarily finite sets — the population the "
            "repository's experiments enumerate exhaustively. Level by level:",
            "f: rank 0: 1 set     rank 1: 1     rank 2: 2     rank 3: 12     rank 4: 65,520",
            "p: those are `T(k+1) − T k` (`Von.card_hfRankEq`), so the levels explode just as fast as the codes do.",
            "note: A tower of twos is the standard `log*` hierarchy (the inverse of tetration). The library's "
            "contribution is not the function but the **two-sided, attained** bracket above, proved for the "
            "Ackermann code of every hereditarily finite set.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.EncTower",
            "code: #check Von.EncTower_le_enc",
            "code: #check Von.EncTower_rank_tight",
            "code: #check Von.card_hfRankLt",
        ],
    },
    {
        "slug": "numeral-von-neumann",
        "title": "The von Neumann numerals",
        "nav": "von Neumann numerals",
        "theme": "ordinals",
        "kicker": "Concept · one of the two encodings of ℕ",
        "short": "n = {0, 1, …, n−1}: each number is the set of all earlier numbers.",
        "lede": "`vNum n` is the set of all smaller numerals. It is the standard encoding, it is nested — each numeral "
                "contains every earlier one — and as a graph it is a **clique**, the densest a set of that size can be.",
        "needs": ["ordinal"],
        "viz": "edgecount",
        "viz_args": {
            "n": 3, "mode": "clique",
            "caption": "The von Neumann numerals of width 4. Every numeral contains every earlier one, so the picture "
                       "is complete: no arrow is missing. Slide to change the size and watch the edge count grow "
                       "quadratically.",
        },
        "body": [
            "f: vNum 0 = ∅        vNum(n+1) = vNum n ∪ {vNum n}",
            "f: vNum 0 = ∅    vNum 1 = {∅}    vNum 2 = {∅,{∅}}    vNum 3 = {∅,{∅},{∅,{∅}}}",
            "p: The defining property is the one you would want from a number-as-set: **the members of `n` are exactly "
            "the numerals smaller than `n`**:",
            "f: Von.vNum_mem_iff :  vNum k ∈ vNum n  ↔  k < n",
            "h: Everything the family does",
            "list: `|vNum n| = n` — it has the right size. | `rank (vNum n) = n` — it has the right depth. | "
            "`vNum n = ((n : Ordinal)).toZFSet` — it *is* the ordinal `n`. | `vNum` is injective. | "
            "`vNum m ⊆ vNum n ↔ m ≤ n` — **inclusion is the index order**, and that is unusual. | "
            "`vNum m ∪ vNum n = vNum (max m n)` and `vNum m ∩ vNum n = vNum (min m n)` — union and intersection are "
            "`max` and `min`, and they stay inside the family. | `vNum m ∖ vNum n` is a numeral only in the "
            "degenerate cases: otherwise it is a *gap* — the interval `{n, …, m−1}` without its bottom.",
            "h: Why the library cares",
            "p: Because the numerals are the **upper extreme of the edge count**. A set of width `w` can have at most "
            "`C(w,2)` membership edges, and the numerals are the only sets that attain it "
            "([[t:edgeCount_eq_choose_iff|the theorem]]). The operational reason is nesting: if every "
            "numeral contains every earlier one, no pair is left out.",
            "f: A(vNum n) = 0, 1, 3, 11, 2059, …      (n = 0,1,2,3,4)",
            "p: The codes grow like a tower because nesting grows like a tower — a nice illustration that the code's "
            "size measures depth, not size.",
            "note: `vNum` is the library's name; Mathlib also has `ZFSet.nat`. They are the same family, and the "
            "library proves the bridge: `Von.vNum_eq_toZFSet` and `ZFSet.nat_succ`.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.vNum",
            "code: #check Von.vNum_mem_iff",
            "code: #check Von.vNum_union",
        ],
    },
    {
        "slug": "numeral-zermelo",
        "title": "The Zermelo numerals",
        "nav": "Zermelo numerals",
        "theme": "ordinals",
        "kicker": "Concept · the other encoding of ℕ",
        "short": "0 = ∅, n+1 = {n}: each number is the singleton of the previous one.",
        "lede": "The Zermelo numerals count with singletons. As sets they are a tall thin stack — each numeral contains "
                "exactly one thing — and as a graph they are a **path**, the sparsest a set of that size can be.",
        "needs": ["membership", "chain"],
        "viz": "edgecount",
        "viz_args": {
            "n": 4, "mode": "chain",
            "caption": "The Zermelo numerals of width 5. Each contains only its predecessor, so the picture is a "
                       "single line and the edge count is width − 1 — the floor of the squeeze. Slide to change size.",
        },
        "body": [
            "f: chain 0 = ∅        chain(n+1) = {chain n}",
            "f: chain 0 = ∅    chain 1 = {∅}    chain 2 = {{∅}}    chain 3 = {{{∅}}}",
            "p: The library calls the family `chain` because that is what it is: a chain in the membership order, with "
            "exactly one edge per vertex. Its defining property is an **equation**, not an existential:",
            "f: Von.mem_chain :  0 < n → (x ∈ chain n ↔ x = chain (n−1))",
            "h: The opposite of von Neumann in every row",
            "list: **Inclusion** — `chain m ⊆ chain n` only when `m = 0` or `m = n`; the family is *stacked*, not "
            "nested. | **Union** — never a Zermelo numeral (`Von.chain_union_not_chain`). | **Intersection** — "
            "always one, but degenerately: `∅` unless the indices agree. | **Difference** — returns the left "
            "operand or nothing; there is no informative subtraction. | **Symmetric difference** — never a numeral.",
            "p: So no standard binary set operation maps two distinct nonempty Zermelo numerals to a Zermelo numeral. "
            "The reason is one line: every nonempty Zermelo numeral is a singleton, and a one-member set cannot "
            "combine members. The report `VON-P-012` states the four-row table on both families.",
            "h: Why the library cares",
            "p: Because the numerals are the **lower extreme of the edge count**: `E(chain r) = r` while `width = r+1` "
            "(`Von.edgeCount_chain_eq_rank`), attaining `E = width − 1`. And they are the only sets that do "
            "([[t:edgeCount_eq_iff_exists_chain|the theorem]]). It is also the family that makes the code's tower "
            "bound sharp: `A(chain r) = T r` exactly.",
            "note: Historically this is *the* original encoding: Zermelo's 1908 construction. It was superseded by "
            "von Neumann's because arithmetic on the stacked family is degenerate — which is precisely the "
            "comparison `VON-P-012` formalises.",
        ],
        "aside": [
            "h: In Lean",
            "code: #check Von.chain",
            "code: #check Von.chain_rank",
            "code: #check Von.chain_enc      -- A(chain r) = T r",
            "code: #check Von.edgeCount_chain_eq_rank",
        ],
    },
    {
        "slug": "chain",
        "title": "Chain (total order)",
        "nav": "Chain",
        "theme": "ordinals",
        "kicker": "Concept · the simplest shape",
        "short": "A family in which any two members are comparable — a single line, with no branching.",
        "lede": "\"Chain\" is used twice on this site and the two uses are consistent: a chain of *sets* is a family "
                "totally ordered by inclusion, and a chain of *vertices* is a descending walk in the picture. Both "
                "mean: one line, no alternatives.",
        "needs": ["subset", "membership"],
        "viz": "proofviz",
        "viz_args": {
            "nodes": [
                {"id": "z", "label": "∅", "rank": 0},
                {"id": "a", "label": "a", "rank": 1},
                {"id": "b", "label": "b", "rank": 2},
                {"id": "c", "label": "c", "rank": 3},
            ],
            "edges": [["z", "a"], ["a", "b"], ["b", "c"]],
            "steps": [
                {"hl": ["c", "b"], "cap": "c ∋ b — the first step down."},
                {"hl": ["b", "a"], "cap": "b ∋ a — continue. A descending chain of length 3 so far."},
                {"hl": ["a", "z"], "cap": "a ∋ ∅ — length 3. No further edge exists, so the longest chain has length 3 and the top vertex has rank 3."},
            ],
            "caption": "A membership chain is a descending path. Its length is the rank of its top vertex — the content "
                       "of `memChain_iff`.",
        },
        "body": [
            "p: Two readings, both used:",
            "list: **A chain of sets** — a family where for any two members `S`, `T`, either `S ⊆ T` or `T ⊆ S`. The "
            "[[c:numeral-von-neumann|von Neumann numerals]] form one; an [[c:ordinal|ordinal]] is a transitive set "
            "that is a chain under `∈`. | "
            "**A membership chain** — a sequence `a₀ ∋ a₁ ∋ ⋯ ∋ aₙ` inside a set's closure. Its length is the "
            "depth of the picture.",
            "h: Why chains are the library's workhorse",
            "list: **Rank is the longest chain.** `Von.memChain_iff` says a set has a chain of length `n` exactly when "
            "its rank is `n` — so a chain is a *certificate* of depth. | "
            "**A chain certifies matrix rank.** `Von.chain_le_rank`: `m` vertices on a chain force the membership "
            "matrix to have rank at least `m`, because the submatrix is triangular with 1s on the diagonal. | "
            "**The chain is the sparse extreme.** `E(chain r) = rank`, the floor of the edge-count squeeze, and the "
            "only family attaining it. | "
            "**A chain is what makes the code order reflect inclusion.** Numeric `≤` agrees with `⊆` exactly on "
            "families that are chains (`Von.reflects_iff_chain`).",
            "p: The word also appears in `Von.comparable_of_extremal`: attaining the clique bound forces the closure "
            "to be totally comparable by `∈`, which then forces it to *be* a chain of numerals. So the upper extreme "
            "is characterised by its absence of incomparable pairs — see [[c:clique|clique]].",
        ],
        "aside": [
            "h: In Lean",
            "code: #check ZFSet.memChain_iff    -- rank x = n ↔ chain of length n",
            "code: #check Von.chain_le_rank",
            "code: #check Von.reflects_iff_chain",
        ],
    },
]
