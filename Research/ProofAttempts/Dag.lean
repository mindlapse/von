import Mathlib

/-!
The interned finite DAG layer (VON-C-000291, F128 next-1).

A `Dag` is a children map on natural-number labels.  Labels are values (that is the whole point: interned nodes are
canonical representatives, so structural equality of labels IS value equality), which is what `PSet` and `ZFSet`
could not both provide.
-/

namespace Von

/-- A children map on labels.  Acyclicity is not required for the definitions here; it is required for termination of
closure computations, which is why `reach` carries fuel. -/
def Dag := ℕ → Finset ℕ

/-- The labels reachable from `r` in at most `k` steps (with `r` itself at every step). -/
def reach (d : Dag) : ℕ → ℕ → Finset ℕ
  | 0, r => {r}
  | k + 1, r => insert r ((d r).biUnion fun c => reach d k c)

theorem self_mem_reach (d : Dag) : ∀ (k r : ℕ), r ∈ reach d k r
  | 0, r => Finset.mem_singleton_self r
  | k + 1, r => Finset.mem_insert_self r _

theorem reach_succ (d : Dag) (k r : ℕ) :
    reach d (k + 1) r = insert r ((d r).biUnion fun c => reach d k c) := rfl

/-- Reachability grows with fuel. -/
theorem reach_mono (d : Dag) : ∀ (k r : ℕ), reach d k r ⊆ reach d (k + 1) r
  | 0, r => by
      intro x hx
      simp only [reach, Finset.mem_singleton] at hx
      rw [hx]
      exact self_mem_reach d 1 r
  | k + 1, r => by
      intro x hx
      rw [reach_succ]
      rw [reach_succ] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · obtain ⟨c, hc, hcx⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨c, hc, reach_mono d k c hcx⟩))

/-- If all children of every label below `N` stay below `N`, then reachability from a label below `N` never leaves `range N`.
This is the boundedness half of stabilisation: a reachable set inside `range N` has at most `N` elements, so a strictly
growing chain of reachable sets cannot run longer than `N` steps. -/
theorem reach_subset_range (d : Dag) {N r : ℕ} (hr : r < N)
    (h : ∀ x, x < N → d x ⊆ Finset.range N) : ∀ k : ℕ, reach d k r ⊆ Finset.range N
  | 0 => by
      intro x hx
      simp only [reach, Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.mem_range.mpr hr
  | k + 1 => by
      intro x hx
      rw [reach_succ] at hx
      rcases Finset.mem_insert.mp hx with h' | h'
      · rw [h']
        exact Finset.mem_range.mpr hr
      · obtain ⟨c, hc, hcx⟩ := Finset.mem_biUnion.mp h'
        have hcN : c < N := Finset.mem_range.mp (h r hr hc)
        exact reach_subset_range d hcN h k hcx

end Von
