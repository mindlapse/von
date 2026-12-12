import Mathlib

open Classical

namespace Von

/-- Two pre-sets with the same members but different index types: extensionally equal, structurally not. -/
def bTwin : PSet := PSet.mk Unit (fun _ => PSet.empty)
def uTwin : PSet := PSet.mk (Fin 2) (fun _ => PSet.empty)

theorem bTwin_equiv_uTwin : PSet.Equiv bTwin uTwin := by
  rw [PSet.equiv_iff]
  refine ⟨?_, ?_⟩
  · intro i
    exact ⟨⟨0, by decide⟩, PSet.Equiv.refl _⟩
  · intro j
    exact ⟨Unit.unit, PSet.Equiv.refl _⟩

theorem uTwin_ne_bTwin : uTwin ≠ bTwin := by
  intro h
  have h2 := (PSet.mk.injEq Unit (fun _ => PSet.empty) (Fin 2) (fun _ => PSet.empty)).mp h.symm
  have hc : Nat.card Unit = Nat.card (Fin 2) := by rw [h2.1]
  simp at hc

end Von
