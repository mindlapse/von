module

public import Mathlib

set_option autoImplicit false

/-!
# Heights in locally finite relations

`Von.height` (`Von/GraphTheory/Digraph.lean`) defines a vertex height from a well-founded edge relation, but takes its
predecessors as `Finset.univ.filter (E · a)` — so it requires `[Fintype α]`.  Here the predecessor set is an arbitrary
`α → Finset α`, which is the whole content of "locally finite": no global finiteness is needed, so the construction now
applies to infinite carrier types such as `ℕ`.

The motivating instance is the code layer (`Research/ProofAttempts/DagCode.lean`): `kids t` is the set of bit positions of
`t`, `kid_lt` makes membership well founded, and the height of a code is then literally this definition.
-/

namespace Von

/-- The height of a vertex of a locally finite relation: the supremum of `height c + 1` over the predecessors `d a`.
A vertex with no predecessors has height `0`, because the supremum of the empty set of naturals is `0`. -/
public noncomputable def locallyFiniteHeight {α : Type*} (d : α → Finset α)
    (hwf : WellFounded fun c a : α => c ∈ d a) : α → ℕ :=
  WellFounded.fix hwf fun a rec => (d a).attach.sup fun c => rec c.1 c.2 + 1

/-- The recursion equation for the height. -/
public theorem locallyFiniteHeight_eq {α : Type*} (d : α → Finset α)
    (hwf : WellFounded fun c a : α => c ∈ d a) (a : α) :
    locallyFiniteHeight d hwf a
      = (d a).attach.sup (fun c => locallyFiniteHeight d hwf c.1 + 1) := by
  rw [locallyFiniteHeight, WellFounded.fix_eq]

/-- A predecessor is strictly lower than its successor. -/
public theorem locallyFiniteHeight_lt {α : Type*} {d : α → Finset α}
    {hwf : WellFounded fun c a : α => c ∈ d a} {c a : α} (hc : c ∈ d a) :
    locallyFiniteHeight d hwf c < locallyFiniteHeight d hwf a := by
  have h1 : locallyFiniteHeight d hwf c + 1 ≤ locallyFiniteHeight d hwf a := by
    conv_rhs => rw [locallyFiniteHeight_eq]
    exact Finset.le_sup (f := fun c => locallyFiniteHeight d hwf c.1 + 1)
      (Finset.mem_attach _ ⟨c, hc⟩)
  omega

/-- Height zero characterises the vertices with no predecessors.  This is not a triviality about the supremum: it says the
height is a faithful measure of depth, vanishing exactly at the sources. -/
public theorem locallyFiniteHeight_eq_zero_iff {α : Type*} {d : α → Finset α}
    {hwf : WellFounded fun c a : α => c ∈ d a} {a : α} :
    locallyFiniteHeight d hwf a = 0 ↔ d a = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := locallyFiniteHeight_lt (d := d) (hwf := hwf) hc
    omega
  · intro h
    rw [locallyFiniteHeight_eq, h]
    simp

end Von
