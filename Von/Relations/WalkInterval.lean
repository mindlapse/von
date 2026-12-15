module

public import Mathlib

set_option autoImplicit false

/-!
# Discrete intermediate value along a walk

If every step of a relation moves an integer-valued function by at most one, then along any walk the function
attains every value between its value at the start and its value at the end.  This is the discrete analogue of the
intermediate value theorem, stated for `Relation.ReflTransGen` so that it applies to any transitive closure
(a graph's reachability, a rewrite system's reduction, a set's membership chain) without a graph structure.

The proof is a single induction on the walk, splitting at the start: if the first step lands at or above the target
value, recurse; if it lands above it, the step bound forces the start itself to carry the target value.  The
conclusion is exactly what turns a connected class of states with unit steps into an interval of integers — the
mechanism behind the realisable-region results.

* `Von.exists_reflTransGen_eq_of_le_le` — upwards: a value between `f a` and `f b` is attained.
* `Von.exists_reflTransGen_eq_of_ge_ge` — downwards: the same with the endpoints' roles swapped.
* `Von.ordConnected_image_reflTransGen` — the two together: the set of values attained anywhere in the reachable
  class is **order-convex**, i.e. an interval in the sense of `Set.OrdConnected`.
-/

namespace Von

open Relation

/-- **Discrete intermediate value (upwards).**  If `hstep` bounds every `r`-step by one in both directions, then a
value between `f a` and `f b` is attained at some vertex reachable from `a`. -/
public theorem exists_reflTransGen_eq_of_le_le {α : Type*} (r : α → α → Prop) (f : α → ℕ)
    (hstep : ∀ x y, r x y → f x ≤ f y + 1 ∧ f y ≤ f x + 1) {a b : α}
    (h : Relation.ReflTransGen r a b) {n : ℕ} (h1 : f a ≤ n) (h2 : n ≤ f b) :
    ∃ c, Relation.ReflTransGen r a c ∧ f c = n := by
  revert h1 h2
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro h1 h2
      exact ⟨_, Relation.ReflTransGen.refl, le_antisymm h1 h2⟩
  | head hab hbc ih =>
      rename_i a' c'
      intro h1 h2
      by_cases hcn : f c' ≤ n
      · obtain ⟨d, hd, hfd⟩ := ih hcn h2
        exact ⟨d, hd.head hab, hfd⟩
      · have hlt : n < f c' := not_le.mp hcn
        have hle : f c' ≤ f a' + 1 := (hstep a' c' hab).2
        have : f a' = n := by omega
        exact ⟨_, Relation.ReflTransGen.refl, this⟩

/-- **Discrete intermediate value (downwards).**  The same statement with the endpoint bounds swapped: a value
between `f b` and `f a` is attained somewhere on the walk.  This is what makes the conclusion symmetric in the
endpoints, and it is not derivable from the upwards form without a converse walk. -/
public theorem exists_reflTransGen_eq_of_ge_ge {α : Type*} (r : α → α → Prop) (f : α → ℕ)
    (hstep : ∀ x y, r x y → f x ≤ f y + 1 ∧ f y ≤ f x + 1) {a b : α}
    (h : Relation.ReflTransGen r a b) {n : ℕ} (h1 : f b ≤ n) (h2 : n ≤ f a) :
    ∃ c, Relation.ReflTransGen r a c ∧ f c = n := by
  revert h1 h2
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro h1 h2
      exact ⟨_, Relation.ReflTransGen.refl, le_antisymm h1 h2⟩
  | head hab hbc ih =>
      rename_i a' c'
      intro h1 h2
      by_cases hcn : n ≤ f c'
      · obtain ⟨d, hd, hfd⟩ := ih h1 hcn
        exact ⟨d, hd.head hab, hfd⟩
      · have hlt : f c' < n := not_le.mp hcn
        have hle : f a' ≤ f c' + 1 := (hstep a' c' hab).1
        have : f a' = n := by omega
        exact ⟨_, Relation.ReflTransGen.refl, this⟩

/-- **The reachable values are an interval.**  If every `r`-step moves `f` by at most one, then the set of values
of `f` on everything reachable from `a` is order-convex.  Consequently, in any application where a class of states
is connected under unit steps, the values of any integer-valued coordinate form an interval — with no further
mathematics. -/
public theorem ordConnected_image_reflTransGen {α : Type*} (r : α → α → Prop) (f : α → ℕ)
    (hstep : ∀ x y, r x y → f x ≤ f y + 1 ∧ f y ≤ f x + 1) (a : α) :
    Set.OrdConnected (f '' {c | Relation.ReflTransGen r a c}) := by
  refine ⟨fun x hx y hy => ?_⟩
  intro z hz
  obtain ⟨hxz, hzy⟩ := hz
  obtain ⟨c₁, hc₁, rfl⟩ := hx
  obtain ⟨c₂, hc₂, rfl⟩ := hy
  by_cases hfa : f a ≤ z
  · obtain ⟨c, hc, hfc⟩ := exists_reflTransGen_eq_of_le_le r f hstep hc₂ hfa hzy
    exact ⟨c, hc, hfc⟩
  · have hza : z ≤ f a := le_of_lt (not_le.mp hfa)
    obtain ⟨c, hc, hfc⟩ := exists_reflTransGen_eq_of_ge_ge r f hstep hc₁ hxz hza
    exact ⟨c, hc, hfc⟩

end Von
