import Mathlib

open Classical

/-- Ancestor rebuild on pre-sets: replace every subterm structurally equal to `b` by `insert a b`.
This is the move the experiments perform on interned trees (`node == target`), where `b` is compared
structurally. Defined by recursion on rank; `PSet.func_mem` supplies the descent. -/
noncomputable def rebuild (a b : PSet.{u}) : PSet.{u} → PSet.{u}
  | t => if t = b then PSet.insert a b else PSet.mk t.Type (fun i => rebuild a b (t.Func i))
termination_by t => PSet.rank t
decreasing_by
  exact PSet.rank_lt_of_mem (PSet.func_mem t i)

/-- The move is the identity on its own target, up to one insertion. -/
theorem rebuild_self (a b : PSet.{u}) : rebuild a b b = PSet.insert a b := by
  rw [rebuild]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Away from the target, the definition is structural. -/
theorem rebuild_mk (a b : PSet.{u}) (α : Type u) (F : α → PSet.{u})
    (h : (PSet.mk α F : PSet.{u}) ≠ b) :
    rebuild a b (PSet.mk α F) = PSet.mk α (fun i => rebuild a b (F i)) := by
  rw [rebuild]
  split_ifs with h'
  · exact absurd h' h
  · rfl
