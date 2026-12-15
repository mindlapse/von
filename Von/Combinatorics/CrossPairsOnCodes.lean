module

public import Von.GraphTheory.InternedTree

set_option autoImplicit false

/-!
# Incomparable cross-level pairs on codes

`VON-P-014` counts, for a hereditarily finite set, the unordered pairs of its transitive closure that are **cross-level**
(different ranks) and **incomparable** (neither is an element of the other).  This module computes that count on the interned
representation, where a set is a natural number: members are `kids`, the transitive closure is `closure`, and the rank is any
function `ℕ → ℕ` supplied by the caller.

The main result is `VON-P-014`'s parity theorem in this representation: the ordered incomparable cross-level pairs number twice
the unordered ones, because they split into the two rank orders — equinumerous by the rank-swap, and disjoint because no pair
carries both orders.

The rank is a **parameter** rather than the code height, for two reasons.  The parity argument uses no property of the rank
beyond its being a function into a linear order, so parameterising it strengthens the statement; and the code height is a
`WellFounded.fix` term, so any tactic that must unfold a definition containing it hits a `whnf` heartbeat timeout
(`VON-C-000314`).  The code-height instance is `crossCount` and the theorems named without `Of`.
-/

namespace Von


local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- Incomparable: neither code is a member of the other.

An `abbrev`, not a `def`: a `def` returning a `Prop` is not unfolded by typeclass search or by `unfold`, so `Decidable (incomp u v)`
would not be found and every `filter` on it would fail with a `synthInstanceFailed` naming the whole predicate.  As an `abbrev` the
definition is reducible, decidability is found automatically, and `unfold` works (`VON-C-000314`). -/
public abbrev incomp (u v : ℕ) : Prop := u ∉ kids v ∧ v ∉ kids u

/-- Ordered incomparable cross-level pairs of `t`, lower rank first, for an arbitrary rank function `r`. -/
public noncomputable def crossLtOf (r : ℕ → ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
  ((closure t) ×ˢ (closure t)).filter (fun p => r p.1 < r p.2 ∧ incomp p.1 p.2)

/-- The same, higher rank first. -/
public noncomputable def crossGtOf (r : ℕ → ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
  ((closure t) ×ˢ (closure t)).filter (fun p => r p.2 < r p.1 ∧ incomp p.1 p.2)

/-- Membership, stated once. -/
public theorem mem_crossLtOf {r : ℕ → ℕ} {t : ℕ} {p : ℕ × ℕ} :
    p ∈ crossLtOf r t ↔ p.1 ∈ closure t ∧ p.2 ∈ closure t ∧ r p.1 < r p.2 ∧ incomp p.1 p.2 := by
  classical
  unfold crossLtOf
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩

/-- Membership for the higher-rank-first set. -/
public theorem mem_crossGtOf {r : ℕ → ℕ} {t : ℕ} {p : ℕ × ℕ} :
    p ∈ crossGtOf r t ↔ p.1 ∈ closure t ∧ p.2 ∈ closure t ∧ r p.2 < r p.1 ∧ incomp p.1 p.2 := by
  classical
  unfold crossGtOf
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩

/-- **Rank-swap**: the two rank-orderings of the incomparable cross-level pairs are equinumerous — `VON-P-014`'s Theorem 3.1
in the coded world, for an arbitrary rank function.  The ordered count is twice the unordered one because the swap is a
fixed-point-free involution: no pair carries both rank orders, and a fixed point would need equal ranks. -/
public theorem card_crossGtOf_eq_card_crossLtOf (r : ℕ → ℕ) (t : ℕ) :
    (crossGtOf r t).card = (crossLtOf r t).card := by
  classical
  have key : (crossLtOf r t).image (fun p : ℕ × ℕ => (p.2, p.1)) = crossGtOf r t := by
    ext q
    simp only [Finset.mem_image, mem_crossLtOf, mem_crossGtOf]
    constructor
    · rintro ⟨p, ⟨h1, h2, hlt, hi⟩, rfl⟩
      exact ⟨h2, h1, by omega, hi.2, hi.1⟩
    · rintro ⟨h1, h2, hlt, hi1, hi2⟩
      exact ⟨(q.2, q.1), ⟨h2, h1, by omega, hi2, hi1⟩, rfl⟩
  rw [← key, Finset.card_image_of_injOn]
  intro p _ q _ hpq
  simp only [Prod.mk.injEq] at hpq
  exact Prod.ext hpq.2 hpq.1

/-- The paper's count `c`, on codes: incomparable cross-level pairs of the coded set, unordered. -/
public noncomputable def crossCount (t : ℕ) : ℕ := (crossLtOf H t).card

/-- Rank-swap at the code height: `VON-P-014` Theorem 3.1's two orderings are equinumerous. -/
public theorem card_crossGt_eq_card_crossLt (t : ℕ) :
    (crossGtOf H t).card = (crossLtOf H t).card :=
  card_crossGtOf_eq_card_crossLtOf H t

/-- The two orderings are disjoint: no pair has both rank orders. -/
public theorem disjoint_crossLt_crossGt (t : ℕ) :
    Disjoint (crossLtOf H t) (crossGtOf H t) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_crossLtOf] at hp
  rw [mem_crossGtOf] at hq
  omega

/-- **The ordered count is twice the unordered one** — the parity statement of `VON-P-014` §3, on codes: the ordered
incomparable cross-level pairs number `2 · c(t)`, because they split into the two rank orders, which are equinumerous and
disjoint. -/
public theorem card_ordered_eq_two_mul_crossCount (t : ℕ) :
    ((crossLtOf H t) ∪ (crossGtOf H t)).card = 2 * crossCount t := by
  classical
  rw [Finset.card_union_of_disjoint (disjoint_crossLt_crossGt t), card_crossGt_eq_card_crossLt]
  simp [crossCount, two_mul]

end Von
