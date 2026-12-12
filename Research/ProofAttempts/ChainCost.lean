import Von.GraphTheory.InternedTree

/-! Row cost: the `k`-chain occupies exactly `k` nodes (`VON-C-000352`). -/

namespace Von

/-- `2 ^ m` codes the singleton `{m}`. -/
theorem kids_two_pow (m : ℕ) : kids (2 ^ m) = {m} := by
  have h : 2 ^ m = code {m} := by simp [code]
  rw [h, kids_code]

/-- The only child of `sp (n+1)` is `sp n`. -/
theorem kids_sp_succ (n : ℕ) : kids (sp (n + 1)) = {sp n} := by
  simp only [sp]
  exact kids_two_pow _

/-- Membership in the closure of the next chain node. -/
theorem mem_closure_sp_succ {c n : ℕ} : c ∈ closure (sp (n + 1)) ↔ c = sp (n + 1) ∨ c ∈ closure (sp n) := by
  rw [mem_closure_iff, mem_closure_iff]
  constructor
  · intro h
    cases h with
    | self => exact Or.inl rfl
    | kid hc hsub =>
      right
      rw [kids_sp_succ] at hc
      rw [Finset.mem_singleton] at hc
      exact hc ▸ hsub
  · rintro (rfl | h)
    · exact Subtree.self _
    · exact subtree_kid (by rw [kids_sp_succ]; exact Finset.mem_singleton_self _) h

/-- The chain node `sp (n+1)` is not in the closure of `sp n`. -/
theorem sp_succ_not_mem_closure (n : ℕ) : sp (n + 1) ∉ closure (sp n) := by
  intro h
  have hle : sp (n + 1) ≤ sp n := subtree_le (mem_closure_iff.mp h)
  have := sp_lt n
  omega

/-- **The `k`-chain costs exactly `k` nodes**: `closure (sp n)` has `n + 1` elements. -/
theorem card_closure_sp (n : ℕ) : (closure (sp n)).card = n + 1 := by
  induction n with
  | zero =>
    have hz : closure (0 : ℕ) = {0} := by
      ext c
      rw [mem_closure_iff, Finset.mem_singleton]
      constructor
      · intro hs
        have := subtree_le hs
        omega
      · intro hc
        rw [hc]
        exact Subtree.self 0
    show (closure (sp 0)).card = 1
    rw [sp, hz, Finset.card_singleton]
  | succ n ih =>
    have hsplit : closure (sp (n + 1)) = insert (sp (n + 1)) (closure (sp n)) := by
      ext c
      rw [mem_closure_sp_succ, Finset.mem_insert]
    rw [hsplit, Finset.card_insert_of_notMem (sp_succ_not_mem_closure n), ih]

end Von
