import Mathlib

open Classical

namespace Von

/-- The empty pre-set, with its index type exposed. -/
def e0 : PSet := PSet.mk Empty (fun i => i.elim)

noncomputable def rebuild (a b : PSet.{u}) : PSet.{u} → PSet.{u}
  | t => if t = b then PSet.insert a b else PSet.mk t.Type (fun i => rebuild a b (t.Func i))
termination_by t => PSet.rank t
decreasing_by exact PSet.rank_lt_of_mem (PSet.func_mem t i)

theorem rebuild_self (a b : PSet.{u}) : rebuild a b b = PSet.insert a b := by
  rw [rebuild]
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem rebuild_mk (a b : PSet.{u}) (α : Type u) (F : α → PSet.{u})
    (h : (PSet.mk α F : PSet.{u}) ≠ b) :
    rebuild a b (PSet.mk α F) = PSet.mk α (fun i => rebuild a b (F i)) := by
  rw [rebuild]
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Rebuilding never touches the empty set. -/
theorem rebuild_e0 (a b : PSet) (h : e0 ≠ b) : rebuild a b e0 = e0 := by
  have hdef : e0 = PSet.mk Empty (fun i => i.elim) := rfl
  rw [hdef] at h ⊢
  have hmk := rebuild_mk a b Empty (fun i => i.elim) h
  rw [hmk]
  congr 1
  funext i
  exact i.elim

def bTwin : PSet := PSet.mk Unit (fun _ => e0)
def uTwin : PSet := PSet.mk (Fin 2) (fun _ => e0)

theorem bTwin_equiv_uTwin : PSet.Equiv bTwin uTwin := by
  rw [PSet.equiv_iff]
  refine ⟨?_, ?_⟩
  · intro i; exact ⟨⟨0, by decide⟩, PSet.Equiv.refl _⟩
  · intro j; exact ⟨Unit.unit, PSet.Equiv.refl _⟩

theorem uTwin_ne_bTwin : uTwin ≠ bTwin := by
  intro h
  have h2 := (PSet.mk.injEq Unit (fun _ => e0) (Fin 2) (fun _ => e0)).mp h.symm
  have hc : Nat.card Unit = Nat.card (Fin 2) := by rw [h2.1]
  simp at hc

theorem e0_ne_bTwin : e0 ≠ bTwin := by
  intro h
  have h2 := (PSet.mk.injEq Unit (fun _ => e0) Empty (fun i => i.elim)).mp h.symm
  have hc : Nat.card Unit = Nat.card Empty := by rw [h2.1]
  simp at hc

theorem bTwin_not_equiv_e0 : ¬ PSet.Equiv bTwin e0 := by
  intro h
  obtain ⟨j, -⟩ := (PSet.equiv_iff.mp h).1 Unit.unit
  exact j.elim

/-- **The rebuild move is not extensional**: two equivalent pre-sets whose images under the move are not equivalent. -/
theorem rebuild_not_extensional :
    ∃ a b u : PSet.{0}, PSet.Equiv b u ∧ ¬ PSet.Equiv (rebuild a b b) (rebuild a b u) := by
  refine ⟨bTwin, bTwin, uTwin, bTwin_equiv_uTwin, ?_⟩
  rw [rebuild_self bTwin bTwin]
  change ¬ PSet.Equiv (PSet.insert bTwin bTwin) (rebuild bTwin bTwin (PSet.mk (Fin 2) (fun _ => e0)))
  rw [rebuild_mk bTwin bTwin (Fin 2) (fun _ => e0) uTwin_ne_bTwin]
  have he : (fun _ : Fin 2 => rebuild bTwin bTwin e0) = (fun _ : Fin 2 => e0) :=
    funext fun _ => rebuild_e0 bTwin bTwin e0_ne_bTwin
  rw [he]
  intro h
  have hb : bTwin ∈ PSet.insert bTwin bTwin := PSet.mem_insert bTwin bTwin
  obtain ⟨i, hi⟩ := PSet.mem_def.mp hb
  obtain ⟨j, hj⟩ := (PSet.equiv_iff.mp h).1 i
  exact bTwin_not_equiv_e0 (hi.trans (hj.trans (PSet.Equiv.refl e0)))

end Von
