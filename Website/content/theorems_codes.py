"""Theorem pages: the Ackermann code and what it preserves."""

THEOREMS = [
    {
        "name": "enc_injective",
        "decl": "Von.enc_injective",
        "title": "No two sets share a code",
        "nav": "Code is injective",
        "theme": "codes",
        "kicker": "Theorem · the code loses nothing",
        "says": "If two hereditarily finite sets have the same Ackermann code, they are the same set. Combined with "
                "surjectivity, this makes the code a bijection between the finite sets and the natural numbers.",
        "concepts": ["ackermann-code", "binary", "hereditarily-finite", "membership"],
        "uses": ["enc_lt_enc_of_mem", "enc_eq_sum", "bitIndices_enc", "enc_injective_strong"],
        "viz": "hfset",
        "viz_args": {
            "set": [[[], [[]]], [[], [[]]], [[]], [], [[]]],
            "caption": "Two different sets, two different numbers. Build any set you like: the readout's code changes "
                       "as soon as the membership changes — this theorem says that can never fail.",
        },
        "why": [
            "p: The code is defined by a recursion, so the interesting question is whether the recursion loses "
            "information. It does not, and the reason is one sentence: **the bits of `A x` are exactly the codes of "
            "the members of `x`** (`Von.bitIndices_enc`). Recover the bits, recover the members, and by "
            "[[c:membership|extensionality]] recover the set.",
            "p: This is the theorem that lets the library treat a set as a number. Every later result — the tower "
            "bound, the bitwise dictionary, the `log*` characterisation of rank — is a statement about `A` that "
            "inherits this injectivity.",
        ],
        "read": [
            "p: Read the signature as: for HF sets `x`, `y`, if `enc x = enc y` then `x = y` (the underscores in Lean are the finiteness proofs). The `hx`, `hy` "
            "arguments are the proofs that `x` and `y` are finite — the code is only defined on those. The "
            "library proves `Von.enc_proof_irrel` first, so the choice of witness is invisible and the proof can "
            "compare the two without tracking how they were obtained.",
        ],
        "proof": {
            "idea": [
                "p: The proof is a **strong induction on the code itself**, not on the set. That is the key move: "
                "instead of talking about nesting, it counts down through `ℕ`, and uses one fact to justify the step — "
                "a member always has a strictly smaller code. The general statement proved is stronger than the "
                "theorem: for every bound `k`, if `A x = A y` and `A x ≤ k`, then `x = y`.",
            ],
            "steps": [
                {
                    "t": "The engine: membership strictly decreases the code",
                    "b": [
                        "p: `A x` is a sum of `2^(A y)` over the members `y`. Each term is a positive power of two, "
                        "and there is at least one of them, so",
                        "f: y ∈ x  ⟹  A y  <  2^(A y)  ≤  A x",
                        "p: which is `Von.enc_lt_enc_of_mem`. Everything else in the proof is bookkeeping on top of "
                        "this one inequality: it converts \"`x` is more nested than `y`\" into \"`A y` is smaller\", "
                        "so the induction hypothesis is available on the members.",
                    ],
                    "code": ["-- Von/SetTheory/Ackermann.lean",
                             "theorem enc_lt_enc_of_mem {y : ZFSet} (hx : ZFSet.HF x) (hy : y ∈ x) :",
                             "    enc y (hx.mem hy) < enc x hx"],
                },
                {
                    "t": "The bits of the code are the codes of the members",
                    "b": [
                        "p: A natural number is the sum of `2^i` over its set bits, and `A x` is the sum of `2^(A y)` "
                        "over members. Both descriptions are unique (this is the uniqueness of binary expansion), so "
                        "the set of bit positions of `A x` is exactly the set of codes of members:",
                        "f: Von.bitIndices_enc :  (A x).bitIndices = { A y : y ∈ x }",
                        "p: This is where injectivity of the *members'* codes is used — the fact that the map "
                        "`y ↦ A y` is injective on the members is not known yet, so the proof must say: the bit set "
                        "is the *image*, and it is the induction hypothesis that upgrades \"distinct bit positions\" "
                        "to \"distinct members\".",
                    ],
                },
                {
                    "t": "Suppose A x = A y = k and induct on k",
                    "b": [
                        "p: Strong induction on `k` means: assume the claim for every code strictly below `k`, prove "
                        "it for `k`. The hypothesis is available for every member of `x` and every member of `y`, "
                        "because both are strictly below `k` by the engine.",
                        "note: This is the move that makes the whole library work. \"Induct on the nesting\" is not "
                        "something Lean does well with a dependent predicate; \"induct on a natural number, using "
                        "that nesting decreases it\" is.",
                    ],
                },
                {
                    "t": "Match the members up, one bit at a time",
                    "b": [
                        "p: Take a member `c ∈ x`. Its code `A c` is a set bit of `k`. Since `A y = k` too, `A c` is a "
                        "set bit of `A y`, so — by the bit characterisation — there is a member `d ∈ y` with "
                        "`A d = A c`. Now the induction hypothesis applies (both codes are below `k`), giving "
                        "`c = d`, hence `c ∈ y`.",
                        "p: That is one direction: `x ⊆ y`. The other is the same argument with the roles swapped — "
                        "the two branches of the Lean proof are visibly symmetric.",
                    ],
                    "viz": "codebits",
                    "viz_args": {
                        "S": [[]], "T": [[], [[]]], "bits": 6,
                        "caption": "The same information on both sides: which bits are on. Because the bits are the "
                                   "codes of the members, matching bits forces matching members.",
                    },
                },
                {
                    "t": "Close by extensionality",
                    "b": [
                        "p: `x ⊆ y` and `y ⊆ x` give `x = y` by [[c:membership|extensionality]], and the theorem "
                        "follows at `k = A x` (the bound is discharged by `le_rfl`).",
                        "p: The same proof read in reverse gives the other half of the bijection: `dec` is defined by "
                        "strong recursion on `n` over its bit indices, and `Von.enc_decAux` proves "
                        "`A (dec n) = n`. So `Von.ackermannEquiv : ℕ ≃ {x // HF x}` is a genuine equivalence.",
                    ],
                },
            ],
            "end": [
                "p: **What this does not say.** The code is injective but not order-reflecting: injectivity says no "
                "information is lost, not that the *numeric* order means anything about sets. That is a separate "
                "theorem — [[t:subset_iff_land_eq|inclusion is a bit test]] — and the failure of the numeric order "
                "is the subject of [[t:enc_reflects_iff_isOrdinal|when numeric order does mean inclusion]].",
                "note: The Ackermann encoding is classical (Ackermann 1937); the injectivity proof here is the "
                "standard one, machine-checked. The library's own contribution is the interface around it: the "
                "bitwise dictionary, the tower bracket, and the composition with the membership matrix.",
            ],
        },
        "paper": "VON-P-001, VON-P-002",
    },
    {
        "name": "subset_iff_land_eq",
        "decl": "Von.subset_iff_land_eq",
        "title": "Inclusion is bitwise containment",
        "nav": "⊆ is a bit test",
        "theme": "codes",
        "kicker": "Theorem · the dictionary's sharpest row",
        "says": "`S ⊆ T` holds exactly when the code of `S` is bitwise contained in the code of `T`, i.e. `A S &&& A T = A S`. "
                "Not the numeric order — the bitwise one.",
        "concepts": ["subset", "ackermann-code", "binary", "union-intersection"],
        "uses": ["enc_inter", "enc_injective", "enc_congr", "enc_proof_irrel"],
        "viz": "codebits",
        "viz_args": {
            "S": [[]], "T": [[], [[]]], "bits": 6,
            "caption": "The default pair is S = {∅} ⊆ T = {∅,{∅}}. The verdict line reports the test `S & T = S`, which "
                       "is true. Flip bit 2 in S (adding {{∅}}) and the test fails — and so does inclusion.",
        },
        "why": [
            "p: Everyone's first guess is that a bigger set has a bigger code. It is false, and the counterexample is "
            "two bits long: `A {∅} = 1` and `A {{∅}} = 2`, so `A {∅} ≤ A {{∅}}`, yet `{∅} ⊄ {{∅}}`. Numeric `≤` is "
            "blind to structure.",
            "p: The right order is the one the bits themselves carry. `A S &&& A T = A S` says: every bit that is on "
            "in `S` is on in `T`. That is inclusion, read off the code without decoding anything.",
            "p: This is why the library can claim the code is a *bridge* rather than a curiosity: an operation on "
            "sets (⊆) becomes an operation on numbers (`&`), and the correspondence is an iff, not an implication.",
        ],
        "read": [
            "p: `S ⊆ T ↔ enc S hS &&& enc T hT = enc S hS`. The two `HF` hypotheses are the finiteness witnesses the "
            "code needs; `&&&` is `Nat.land`. Note the statement is an iff — both directions are used later, and the "
            "right-to-left direction is the one that produces inclusion proofs from arithmetic.",
        ],
        "proof": {
            "idea": [
                "p: The proof is two lines of bookkeeping once you have `Von.enc_inter` (`A (S ∩ T) = A S &&& A T`) "
                "and injectivity of the code. The whole argument is: `S ⊆ T` iff `S ∩ T = S` iff `A(S ∩ T) = A S` "
                "iff `A S &&& A T = A S`.",
            ],
            "steps": [
                {
                    "t": "Reduce inclusion to an equation between sets",
                    "b": [
                        "p: If `S ⊆ T` then intersecting with `T` changes nothing: `S ∩ T = S`. This is elementary and "
                        "proved by extensionality: a member of `S ∩ T` is in `S` (one side of the definition), and a "
                        "member of `S` is in both (the other side plus the hypothesis).",
                        "f: S ⊆ T  ⟹  S ∩ T = S        S ∩ T = S  ⟹  S ⊆ T",
                    ],
                },
                {
                    "t": "Apply the code to both sides",
                    "b": [
                        "p: The code is a function of the set (`Von.enc_proof_irrel` says the witness does not "
                        "matter), so equal sets have equal codes. Transporting `S ∩ T = S` along `enc` gives",
                        "f: A (S ∩ T) = A S",
                    ],
                },
                {
                    "t": "Rewrite the left side as a bitwise and",
                    "b": [
                        "p: That is exactly `Von.enc_inter`, whose proof is a bit-level argument: bit `k` of `S ∩ T` "
                        "is on iff some member of both has code `k` iff bit `k` is on in both codes.",
                        "f: A (S ∩ T) = A S &&& A T",
                        "p: Substituting gives `A S &&& A T = A S`, which is the forward direction.",
                    ],
                },
                {
                    "t": "Reverse: an equation of codes gives inclusion",
                    "b": [
                        "p: Assume `A S &&& A T = A S`. By `enc_inter` again, `A(S ∩ T) = A S`. Now "
                        "[[t:enc_injective|injectivity]] turns equality of codes into equality of sets: `S ∩ T = S`.",
                        "p: Then any `y ∈ S` is in `S ∩ T`, hence in `T` — inclusion. Done.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "and", "label": "S∩T", "rank": 1},
                                  {"id": "s", "label": "S", "rank": 0},
                                  {"id": "t", "label": "T", "rank": 0}],
                        "edges": [["and", "s"], ["and", "t"]],
                        "steps": [
                            {"hl": ["s", "t"], "cap": "Assume A S & A T = A S."},
                            {"hl": ["and", "s"], "cap": "By enc_inter, A(S∩T) = A S."},
                            {"hl": ["and", "s", "t"], "cap": "Injectivity gives S∩T = S, which is inclusion."},
                        ],
                        "caption": "The proof is a triangle: inclusion ↔ intersection ↔ bitwise and.",
                    },
                },
            ],
            "end": [
                "p: **The general story.** The same trick characterises *when* numeric `≤` tracks inclusion: on a "
                "family that is totally ordered by inclusion, and on ordinals in particular. "
                "[[t:enc_reflects_iff_isOrdinal|That theorem]] is where the failure and its repair are stated "
                "precisely.",
                "quote: \"Inclusion is not the numeric order ≤, it is the bitwise order &&&.\" — the docstring of the "
                "theorem, which is a good summary of the library's attitude: the right comparison is not always the "
                "obvious one.",
            ],
        },
        "paper": "VON-P-002",
    },
    {
        "name": "enc_union",
        "decl": "Von.enc_union",
        "title": "Disjoint union is addition",
        "nav": "∪ is +",
        "theme": "codes",
        "kicker": "Theorem · the code is a homomorphism",
        "says": "If `S` and `T` share no members, then `A(S ∪ T) = A S + A T`. The code is a monoid homomorphism from "
                "sets under disjoint union to numbers under addition.",
        "concepts": ["union-intersection", "ackermann-code", "binary"],
        "uses": ["enc_union_singleton", "elems_union", "enc_eq_sum", "encOf"],
        "viz": "codebits",
        "viz_args": {
            "S": [[]], "T": [[], [[]]], "bits": 6,
            "caption": "Two sets with no member in common: their bit rows are disjoint, so adding the numbers adds the "
                       "bit sets — no carries can happen. Make them overlap and the arithmetic stops matching the "
                       "union, which is exactly why the theorem needs disjointness.",
        },
        "why": [
            "p: Injectivity alone makes the code a *bijection* — impressive but inert. Additivity is what makes it "
            "computable and composable: you can build the code of a set member by member, and you can compute "
            "`A(S ∪ {x})` from `A S` and `A x` without touching `S`.",
            "f: A (S ∪ {x}) = A S + 2 ^ (A x)     (x ∉ S)",
            "p: That is `Von.enc_union_singleton`, the workhorse form. Everything else — inclusion–exclusion, the "
            "product row, the bitwise dictionary — is derived from it or from the same sum formula.",
            "p: The failure mode is worth naming: addition is *not* union in general, because binary addition carries. "
            "When `S` and `T` overlap, `A S + A T` double-counts the shared bits and the sum is wrong; the honest "
            "general law carries an intersection term (see below).",
        ],
        "read": [
            "p: Three hypotheses: both sets finite, and `∀ y, y ∈ S → y ∉ T` (disjointness, stated member-wise so no "
            "`DecidableEq` instance is needed). The conclusion is an equation in `ℕ`. The union is written `S ∪ T` "
            "with its finiteness witness supplied by closure of `HF` under union.",
        ],
        "proof": {
            "idea": [
                "p: Both sides are sums of powers of two over the members. The left side sums over `S ∪ T`; the right "
                "side sums over `S` and over `T` separately. Disjointness means the two groups of summands do not "
                "overlap, so `Finset.sum_union` splits the sum exactly.",
            ],
            "steps": [
                {
                    "t": "Write both sides as sums over elements",
                    "b": [
                        "p: The defining recursion of the code is already a sum: `A x = Σ_{y ∈ x} 2^(A y)`. The "
                        "library restates it as a plain sum over a function (`Von.enc_eq_sum`) so that `Finset` "
                        "rewriting lemmas apply — the raw definition carries a membership proof in each summand, "
                        "which blocks reindexing.",
                        "f: A x = Σ_{y ∈ x} 2 ^ (encOf y)",
                    ],
                },
                {
                    "t": "The elements of a union are the union of the element sets",
                    "b": [
                        "p: `Von.elems_union`: the member list of `S ∪ T` is the union of the member lists. This is "
                        "where `ZFSet` extensionality meets `Finset` extensionality, and it is a two-line `ext`.",
                    ],
                },
                {
                    "t": "Split the sum with Finset.sum_union",
                    "b": [
                        "p: `Finset.sum_union` needs the two index sets to be disjoint, which is exactly the "
                        "hypothesis. It produces",
                        "f: Σ_{y ∈ S∪T} f y = Σ_{y ∈ S} f y + Σ_{y ∈ T} f y",
                        "p: and the two right-hand sums are `A S` and `A T` by the previous step. The proof is a "
                        "`congr` and two rewrites — the mathematical content was all in the choice of statement.",
                    ],
                },
                {
                    "t": "The general law, for overlapping sets",
                    "b": [
                        "p: Without disjointness the identity acquires an intersection term. The library proves it at "
                        "the level of an arbitrary weight first, then instantiates:",
                        "f: A(S ∪ T) + A(S ∩ T) = A S + A T        (Von.enc_union_add_inter)",
                        "p: Note the additive form: over `ℕ`, subtraction truncates, so writing "
                        "`A(S∪T) = A S + A T − A(S∩T)` would be a different (and false-looking) statement. Only over "
                        "a ring is the subtracted form available (`Von.sum_inter_eq`).",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "u", "label": "S∪T", "rank": 2},
                                  {"id": "i", "label": "S∩T", "rank": 1},
                                  {"id": "s", "label": "S", "rank": 0},
                                  {"id": "t", "label": "T", "rank": 0}],
                        "edges": [["i", "u"], ["i", "s"], ["i", "t"], ["u", "s"], ["u", "t"]],
                        "steps": [
                            {"hl": ["s", "t"], "cap": "Start from the two sets."},
                            {"hl": ["i", "s", "t"], "cap": "Their intersection is counted twice on the right — once in A S, once in A T."},
                            {"hl": ["u", "i"], "cap": "Add the union on the left and the intersection on the right: every member is now counted exactly twice on both sides."},
                        ],
                        "caption": "Inclusion–exclusion, as a picture: the double-counted intersection is paid for on "
                                   "the other side.",
                    },
                },
            ],
            "end": [
                "p: **Why this is the load-bearing theorem.** With `enc_inter` (∩ is `&&&`) and `enc_symmDiff` "
                "(△ is `^^^`), it completes the dictionary: the Boolean algebra of finite sets is the Boolean algebra "
                "of bit rows, with disjoint union as `+`. Every later computation on codes — the tower bound, the "
                "popcount count, the numeral recurrences — is an instance of this sum.",
            ],
        },
        "paper": "VON-P-002",
    },
    {
        "name": "EncTower_rank_tight",
        "decl": "Von.EncTower_rank_tight",
        "title": "Rank is the iterated logarithm of the code, sharply",
        "nav": "Rank = log*",
        "theme": "codes",
        "kicker": "Theorem · a two-sided, attained bound",
        "says": "A set of rank `r` has code at least `T r` and less than `T (r+1)`, where `T` is the tower of twos. Both "
                "bounds are attained, so `rank` is exactly `log*` of the code.",
        "concepts": ["tower", "rank", "ackermann-code", "numeral-zermelo"],
        "uses": ["EncTower_le_enc", "EncTower_le_enc_lt", "chain_enc", "chain_rank"],
        "viz": "tower",
        "viz_args": {
            "rank": 4,
            "caption": "The bar for rank r is the code of the r-th Zermelo numeral, which is exactly T r. Slide: every "
                       "set of rank r has a code in the shaded interval [T r, T(r+1)), and the left end is attained.",
        },
        "why": [
            "p: Two different questions get the same answer here. *How big can a code be for a set of depth `r`?* — "
            "less than `T(r+1)`. *How small?* — at least `T r`, and the bound is exact. Together they say the code's "
            "size is a faithful, quantitative measure of depth: nothing else about the set can move the code out of "
            "its tower slot.",
            "p: The upper bound has a clean proof (each member has code below `T r`, so a sum of at most `|x|` powers "
            "of two is below `2^(T r)`); the lower bound is the sharp one and needs an induction on the code. The "
            "attainment is by the [[c:numeral-zermelo|Zermelo numerals]]: `A(chain r) = T r`.",
        ],
        "read": [
            "p: `EncTower_rank_tight` states: for every `r` there is a hereditarily finite set of rank `r` whose code "
            "is exactly `EncTower r`. The family is `chain`, and the two facts needed are `chain_rank` "
            "(`rank (chain r) = r`) and `chain_enc` (`A (chain r) = T r`).",
        ],
        "proof": {
            "idea": [
                "p: The bracket has two halves proved separately, then the witness closes it. The lower half is an "
                "induction on the code, exploiting that a member's code is a bit of the parent's; the upper half is "
                "a counting estimate on the sum.",
            ],
            "steps": [
                {
                    "t": "Lower bound: prove T r ≤ A x by induction on the code",
                    "b": [
                        "p: If `rank x = 0` then `x = ∅` and both sides are 0. Otherwise `rank x ≥ 1` forces a member, "
                        "and every member has rank at most `rank x − 1`; by induction its code is at least "
                        "`T(rank x − 1)`, so `A x ≥ 2^(T(rank x −1)) = T(rank x)`.",
                        "note: The recursion is on the code, not the rank, because membership gives "
                        "`A y < A x` directly — a fact Lean can use for well-founded recursion without any ordinal "
                        "arithmetic.",
                    ],
                },
                {
                    "t": "Upper bound: A x < T (r+1)",
                    "b": [
                        "p: The set bits of `A x` are the codes of the members, each below `T r` by the previous "
                        "step, and there are at most `2^(T r)` possible such bit positions. A sum of distinct powers "
                        "`2^i` with all `i < T r` is below `2^(T r)`:",
                        "f: Σ_{i < N} 2^i = 2^N − 1  <  2^N",
                        "p: so `A x < 2^(T r) = T(r+1)`. The library's two-sided form is `Von.EncTower_le_enc_lt`.",
                    ],
                    "viz": "proofviz",
                    "viz_args": {
                        "nodes": [{"id": "t0", "label": "T r", "rank": 0}, {"id": "t1", "label": "T(r+1)", "rank": 1}],
                        "edges": [["t1", "t0"]],
                        "steps": [
                            {"hl": ["t0"], "cap": "Members have codes below T r."},
                            {"hl": ["t1"], "cap": "So the bits all sit below position T r, and the sum is at most 2^(T r) − 1 < T(r+1)."},
                        ],
                        "caption": "The upper bound is a place-value argument: all bits live in the first T r positions.",
                    },
                },
                {
                    "t": "The bound is attained at every height",
                    "b": [
                        "p: Let `chain r` be the stack `∅, {∅}, {{∅}}, …` of height `r`. Its rank is `r` by "
                        "construction, and its code satisfies `A(chain (r+1)) = 2^(A(chain r))` — because it has "
                        "exactly one member, namely `chain r`, contributing a single bit at position `A(chain r)`. "
                        "With `A(chain 0) = 0` that is exactly the tower.",
                        "f: A(chain 0) = 0,  A(chain (r+1)) = 2^(A(chain r))  ⟹  A(chain r) = T r",
                    ],
                },
                {
                    "t": "Assemble: rank is log*, sharply",
                    "b": [
                        "p: With `T r ≤ A x < T(r+1)` and `T` strictly increasing, `rank x` is *the* unique `r` whose "
                        "slot contains `A x`. That is the content of `Von.rank_eq_largest`:",
                        "f: T s ≤ A x  ↔  s ≤ rank x",
                        "p: which is the general form (no hypothesis on `rank x`), and therefore usable for counting: "
                        "it says the sets of rank below `r` are exactly the sets with code below `T r`.",
                    ],
                },
            ],
            "end": [
                "p: **Consequence, next page.** Because the rank slots of the code are intervals `[T r, T(r+1))`, "
                "counting sets of bounded rank becomes counting natural numbers below a tower: there are exactly "
                "`T r` hereditarily finite sets of rank below `r`. See [[t:card_hfRankLt|the counting theorem]].",
                "note: The function `T` is called `EncTower` in Lean. A tower of twos is the standard `log*` "
                "hierarchy; the sharp two-sided attained bracket above is what this library proves about it.",
            ],
        },
        "paper": "VON-P-002",
    },
    {
        "name": "card_hfRankLt",
        "decl": "Von.card_hfRankLt",
        "title": "Exactly T r sets below rank r",
        "nav": "Counting a level",
        "theme": "comb",
        "kicker": "Theorem · a count, not a bound",
        "says": "The hereditarily finite sets of rank below `r` are in bijection with `Fin (T r)`, via the code. So there "
                "are exactly `T r` of them, and exactly `T(k+1) − T k` of rank `k`.",
        "concepts": ["tower", "rank", "hereditarily-finite", "function"],
        "uses": ["rank_decAux_lt_iff", "EncTower_le_iff", "hfRankLtEquivFin", "card_hfRankEq"],
        "viz": "tower",
        "viz_args": {
            "rank": 3,
            "caption": "The counts are the towers: 1 set of rank 0, 1 of rank 1, 2 of rank 2, 12 of rank 3, 65,520 of "
                       "rank 4. Slide the rank to see the next level's size — it is 2^(previous tower).",
        },
        "why": [
            "p: This is the theorem that makes the class of finite sets *countable in practice*: not merely \"there are "
            "countably many\" but \"here is the exact number below each depth\". It is also the reason the repository's "
            "experiments can be exhaustive — 65,536 is small enough to enumerate, and that is exactly `T 5`.",
            "p: The statement is an equivalence of types, not just a cardinality: `{x // HF x ∧ rank x < r} ≃ Fin (T r)`, "
            "sending `x` to its code. An equivalence is stronger than an equality of counts and is what you need to "
            "transport statements.",
        ],
        "read": [
            "p: `card_hfRankLt` is the cardinality corollary of `hfRankLtEquivFin`, whose proof uses "
            "`rank_decAux_lt_iff`: a number `n` is the code of a set of rank below `r` exactly when `n < T r`.",
        ],
        "proof": {
            "steps": [
                {
                    "t": "Codes of low-rank sets are exactly the small numbers",
                    "b": [
                        "p: Two implications, both already available: if `rank x < r` then `A x < T r` by the upper "
                        "half of [[t:EncTower_rank_tight|the tower bracket]]; and if `n < T r` then the decoded set "
                        "`dec n` has rank below `r`, because its code is `n`.",
                        "f: n < T r  ↔  rank (dec n) < r",
                    ],
                },
                {
                    "t": "Build the equivalence with Fin",
                    "b": [
                        "p: Map `x ↦ ⟨A x, proof that it is below T r⟩` and `⟨n, _⟩ ↦ dec n`. The round trips are "
                        "`enc_decAux` and injectivity. This gives `{x // HF x ∧ rank x < r} ≃ Fin (T r)` directly — no "
                        "choice, no counting argument.",
                    ],
                },
                {
                    "t": "Read off the counts",
                    "b": [
                        "p: Cardinality of `Fin (T r)` is `T r`, so `card_hfRankLt` follows. Subtracting consecutive "
                        "counts gives the level sizes:",
                        "f: #{x : rank x = k} = T(k+1) − T k        (Von.card_hfRankEq)",
                        "p: hence 1, 1, 2, 12, 65520 for levels 0–4.",
                    ],
                },
            ],
            "end": [
                "p: **Why a counting theorem belongs in a theorem-explainer.** Because it is the bridge between the "
                "abstract statement (\"the code is a bijection\") and the concrete work of the repository (\"we "
                "checked all 65,536 sets\"). Exhaustive verification is only meaningful if the population is exactly "
                "known, and this is that knowledge.",
            ],
        },
        "paper": "VON-P-002",
    },
]
