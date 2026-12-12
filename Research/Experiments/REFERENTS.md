# Referent registry — what each experiment actually measures

**Why this file exists.** `VON-C-000240` recorded an experiment (`VON-E-093`) that measured *single-membership-relation flips* and reported it as
overturning a claim about the *ancestor-rebuilding toggle graph*. Both objects are called "the toggle graph". The measurement was correct; the referent was
wrong; and the record carried the wrong verdict for three iterations.

The rule that file enforces:

> **Before calling a measurement a refutation, write the object the claim is about and the object the measurement is about in the same sentence.**
> If the two descriptions are not identical, it is not a refutation.

## Entries (most recent first)

| experiment | object measured | claim it addresses | verdict scope |
| --- | --- | --- | --- |
| `von-e-100` | whether `d_{0,b} = 0` for every set of rank < 5 | the prose claim "`∅` is a member of every nonempty set" (`-000238`) | **refutes that claim**: 162,687 violations. This is the check that caught a membership/inclusion confusion |
| `von-e-099` | for each coordinate pair, whether the whole interior box is realised | the pair-level boundary law (`-000243`) | about 2-projections of `V`; 20/21, one witness |
| `von-e-098` | missing cells of failing 2-projections, tested against "extreme in both coordinates" | the first form of the pair-level law (`-000243`) | **refuted** (8/21); the truthful form is "at least one coordinate extreme" |
| `von-e-097` | largest arity at which every projection of `V` is a full box | arity of the coupling (`-000242`) | 8/19 full boxes; 9 fail already at pairs |
| `von-e-096` | realised set `V` of per-level-pair incomparable-count vectors over rank `< 5`, and its coordinate-wise complement | whether the low/high deficits are dual (`-000236`) | **about `V` only** — says nothing about any toggle graph |
| `von-e-095` | marginal min/max vs realised min/max of `Σ d_{a,b}`, rank `< 5` | how far the extremes fall short (`-000235`) | about the *summary statistics* of `V` |
| `von-e-094` | per-level-pair vectors and their Minkowski sum, rank `< 5` | whether level pairs vary independently (`-000235`) | about `V`'s product structure |
| `von-e-093` | graph whose edges flip **one membership pair** of the relation, fixed `(profile, \|tc\|)` | — | **empty graph; NOT about the ancestor-rebuilding graph.** Do not cite as a refutation of §5 of `VON-P-014` |
| `von-e-090` | graph whose edges **add `a` as a child of `b` and rebuild ancestors**, all sets of rank ≤ 4 | the mechanism of `VON-P-014` §5 (`-000215`) | **this is the mechanism's graph**; connected 14/14, exact dichotomy |
| `von-e-089` | same construction as `-090`, connectivity per profile | connectivity half of the mechanism | connected 14/14 |

## Enumeration limit, recorded so it is not re-attempted

`von-e-089`/`-090` sweep **all** sets of rank ≤ 4 (65,536 sets). Rank ≤ 5 is **not** enumerable: `V_6` has `2^65536` elements. So the connectivity half of
 **cannot be extended computationally** at all — 14 profiles is the entire enumerable population, not a sample. The only way forward on that half is
a proof, which is what now records.

## How to use this file

When citing an experiment in a record, paper or frontier entry, check that the row's "object measured" matches the object the claim is about. If the
experiment is not listed, add it *before* citing it.
| `von-e-108` | **withdrawn** — measured membership *deletion*, which does not produce a set; zero edges. Superseded by `von-e-109`; recorded as an instance of the `VON-C-000240` error class (`VON-C-000263`). |
| `von-e-109` | ancestor-rebuild edges inside a fixed profile (rank ≤ 4, 5 profiles, 16 edges); per-coordinate |Δ| along each edge. Result: every edge changes exactly one coordinate by exactly one. Supports the connectivity + unit-step derivation of the interval property (`VON-C-000264`). |
| `von-e-111` | Ackermann code vs inclusion on rank ≤ 3 (16 sets): 65 inclusion pairs, 0 code violations, 24 maximal chains all code-ordered. **The 0 is a tautology** (`ack` is a positive sum over members), not a measurement; retained only as the record of a mis-posed question (`VON-C-000273`). |
| `von-e-112` | The converse on the same population: 120 code-ordered pairs, **55** violate inclusion; both-transitive insufficient (**1** of 15); ordinals clean (**0** of 4). First run had a defective ordinal predicate (consecutive-only comparability); fixed and re-run. |
| `von-e-113` | Exact identity for the inclusion/code comparison: `#{(x,y) : x ⊆ y ⊆ U} = 3^{|U|}` (each element of `U` in `x`, in `y\x`, or neither). Verified by brute force at rank ≤ 3 (81 = 3⁴, strict 65 matching `von-e-112`) and by hand at rank ≤ 2 (9 = 3²). Gives fraction `(3/4)^{N_{r-1}}` of the code order that is inclusion — super-exponentially vanishing (`VON-C-000276`). |
| `von-e-114` | Chains in the Boolean lattice: brute-force count for `N ∈ {1..4}`, `m ∈ {1..3}`; all 12 equal `(m+1)^N`. Companion of `von-e-113` (`m = 1`) and of `Von.sum_pow_card_powerset` (`VON-C-000281`). |
| `von-e-115` | **refuted**: the naive transfer "chains of divisors number `(m+1)^ω(n)`" — 2355 of 6000 cases fail, first at `n = 4`. Kept because the refutation is the informative half (`VON-C-000283`). |
| `von-e-116` | Corrected divisor-chain formula `∏_{p^e‖n} C(e+m,m)`: **8000/8000 cases** (`n ≤ 2000`, `m ≤ 4`), and the squarefree specialisation to `(m+1)^ω(n)` checked directly. |
| `von-e-117` | The divisor-chain count as a polynomial in `m`: degree `= Ω(n)`, leading coefficient `1/∏e_i!`, `m=0 → 1`, `m=1 → d(n)`. Exact rational interpolation, 8 factorisations. First run had `m=0` returning `d(n)` (one wrong input point) and every degree came out 23; caught by the degree-must-track-Ω invariant (`VON-C-000284`). |
| `von-e-118` | Extremiser of `f_m(n) = ∏C(e+m,m)` for `n ≤ 10^6`, `m = 1..6`: `720720` (m=1), `997920` (m=2,3), `907200` (m=4..6); `n_primes` 6→5→4 (concentration). Refutes "the divisor-count extremiser works for every m" (`VON-C-000285`). |
| `von-e-119` | Same at `X = 10^7`, `m = 1..4`: `8648640` then `9979200`; `n_primes` 6→5, `Ω` 13→14 — same direction, different breakpoint, confirming the `X`-dependence of the transition. |
| `von-e-120` | The interned move's height law: `H (rebuildCode a b t) = max (H a + 1 + D(b,t)) (H t)` with `D` the **greatest** occurrence depth — **0 failures, exact equality in 42,025/42,025** rows (`t ≤ 256`, `a ≤ 40`). Also refutes the depth-free bound `max (H a + 1) (H t)` (39,093 failures; witness `a = 2^16`, `t = 1`, `b = 0` → 7 > 6) and confirms `height_mono_rebuild` (0 failures). Heights computed **symbolically**: the moved codes are physically unwritable. |
| `von-e-121` | The formal `Von.depth` vs the measured occurrence depth: **511 disagreements** (`t ≤ 200`, `b` a child), and the exact law fails **3,940** times under the formal measure but **0** times under the true one. Establishes that `-000301`'s law is about a quantity the Lean definition did not yet express, and motivates `Von.depthB`'s `WithBot` sentinel (`VON-C-000303`). |
| `von-e-122` | Profile response of the interned edit: **21 of 120 instances change ≥ 3 entries, max 4** — refutes "only the two entries named by the exact law move". Smallest 3-entry witness: root-with-one-leaf (`H t = 1`), `a` a chain of two, target = root. Also refutes `Δ\|closure\| = #occ(b)·\|closure a\|` (80/100 rows) because finset insertion is idempotent. Trees computed **structurally** (node = frozenset of children), since codes become unwritable after one edit. |
| `von-e-123` | The interned edit **is** `VON-P-014`'s single-membership toggle: 253 edits over the complete rank ≤ 2 population, **52 (20.6%) preserve the level profile**, and the unit step `\|Δc\| ≤ 1` holds with **0 violations** on those 52. Establishes that Mechanism 5.1's profile restriction is necessary (the toggle leaves the fibre 79.4% of the time). Trees computed structurally; `c` computed from the closure directly. |
| `von-e-124` / `-124b` | The unit step in both rank regimes: lower-rank insertion gives **`Δc = −1` in 205/205**; higher-rank insertion gives **`Δc ∈ [+3, +27]`** with **0/1,280** profile-preserving. Shows the operative hypothesis is rank monotonicity, not the level profile (27 of the 205 profile-changing edits still drop `c` by exactly one). |
| `von-e-125`, `-126` | Cross-tabulation of `Δnodes` against `Δc` in the 205 lower-rank toggles: both classes (`0` and `−1` nodes) give `Δc = −1`, so **27 toggles identify two nodes and still drop `c` by exactly one**. Minimal witness `t = {{0,{0}},{{0}}}`, `a = 0`, `b = {{0}}` (target becomes its own sibling; closure 5 → 4). Kills the bijection proof of the unit step. |
