import Von.GraphTheory.InternedTree

set_option maxHeartbeats 1200000

/-! The ceiling: `m(A) ≤ 2k + 1` (`VON-C-000352`). -/

namespace Von

/-- The row family: the `k`-chain. -/
def rowsOf (k : ℕ) : Fin k → ℕ := fun i => sp i.val

/-- The column family: each column codes the set of rows it must contain. -/
def colsOf (k : ℕ) (A : Fin k → Fin k → Bool) : Fin k → ℕ :=
  fun j => code ((Finset.univ.filter fun i => A i j = true).image (rowsOf k))

/-- The nodes used: the rows and the columns. -/
def nodeSet (k : ℕ) (A : Fin k → Fin k → Bool) : Finset ℕ :=
  Finset.univ.image (rowsOf k) ∪ Finset.univ.image (colsOf k A)

theorem rowsOf_injective (k : ℕ) : Function.Injective (rowsOf k) := by
  intro i j h
  exact Fin.ext (sp_injective h)

theorem kids_colsOf (k : ℕ) (A : Fin k → Fin k → Bool) (j : Fin k) :
    kids (colsOf k A j) = (Finset.univ.filter fun i => A i j = true).image (rowsOf k) :=
  kids_code _

/-- A chain row's children are rows (its predecessor, or nothing at the bottom). -/
theorem kids_rowsOf_subset (k : ℕ) (i : Fin k) :
    kids (rowsOf k i) ⊆ Finset.univ.image (rowsOf k) := by
  intro c hc
  rw [Finset.mem_image]
  obtain ⟨iv, hiv⟩ := i
  cases iv with
  | zero =>
    have h0 : rowsOf k ⟨0, hiv⟩ = 0 := rfl
    rw [h0, kids_zero] at hc
    simp at hc
  | succ iv' =>
    have hsp : rowsOf k ⟨iv' + 1, hiv⟩ = sp (iv' + 1) := rfl
    rw [hsp, kids_sp_succ, Finset.mem_singleton] at hc
    exact ⟨⟨iv', by omega⟩, Finset.mem_univ _, by rw [hc]; rfl⟩

/-- Every node's children are nodes. -/
theorem kids_nodeSet_subset (k : ℕ) (A : Fin k → Fin k → Bool) {x : ℕ} (hx : x ∈ nodeSet k A) :
    kids x ⊆ nodeSet k A := by
  intro c hc
  refine Finset.mem_union_left _ ?_
  rcases Finset.mem_union.1 (show x ∈ Finset.univ.image (rowsOf k) ∪ Finset.univ.image (colsOf k A) from hx) with hin | hin
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hin
    exact kids_rowsOf_subset k i hc
  · obtain ⟨j, -, hji⟩ := Finset.mem_image.1 hin
    rw [← hji] at hc
    obtain ⟨i, -, hci⟩ := Finset.mem_image.1 (kids_colsOf k A j ▸ hc)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hci⟩

/-- If everything in `S` has its children in `S`, then `t ∈ S` puts the whole `t`-subtree inside `S`. -/
theorem subtree_mem_of_closed {S : Finset ℕ} (hS : ∀ x ∈ S, kids x ⊆ S) :
    ∀ {c t : ℕ}, Subtree c t → t ∈ S → c ∈ S := by
  intro c t h
  induction h with
  | self => intro ht; exact ht
  | kid hc _ ih => intro ht; exact ih (hS _ ht hc)

/-- **Every `k × k` pattern is realised inside a closure of at most `2k + 1` nodes.** -/
theorem exists_minor_realisation_cost (k : ℕ) (A : Fin k → Fin k → Bool) :
    ∃ (t : ℕ) (f g : Fin k → ℕ), Function.Injective f ∧
      (∀ i j, f i ∈ kids (g j) ↔ A i j = true) ∧ (closure t).card ≤ 2 * k + 1 := by
  classical
  have hfinj : Function.Injective (rowsOf k) := rowsOf_injective k
  refine ⟨code (nodeSet k A), rowsOf k, colsOf k A, hfinj, ?_, ?_⟩
  · intro i j
    rw [kids_colsOf]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', hi', he⟩
      have hii : i' = i := hfinj he
      rw [hii] at hi'
      exact hi'
    · intro h
      exact ⟨i, h, rfl⟩
  · have hclosed : ∀ x ∈ insert (code (nodeSet k A)) (nodeSet k A),
        kids x ⊆ insert (code (nodeSet k A)) (nodeSet k A) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [kids_code]
        exact Finset.subset_insert _ _
      · exact fun c hc => Finset.mem_insert_of_mem (kids_nodeSet_subset k A hx hc)
    have hcard : (nodeSet k A).card ≤ 2 * k := by
      have h1 : (Finset.univ.image (rowsOf k)).card = k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have h2 : (Finset.univ.image (colsOf k A)).card ≤ k := by
        calc (Finset.univ.image (colsOf k A)).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by rw [Finset.card_univ, Fintype.card_fin]
      calc (nodeSet k A).card
          ≤ (Finset.univ.image (rowsOf k)).card + (Finset.univ.image (colsOf k A)).card :=
            Finset.card_union_le _ _
        _ ≤ k + k := by omega
        _ = 2 * k := by ring
    have hsub : closure (code (nodeSet k A)) ⊆ insert (code (nodeSet k A)) (nodeSet k A) := by
      intro c hc
      exact subtree_mem_of_closed hclosed (mem_closure_iff.mp hc) (Finset.mem_insert_self _ _)
    calc (closure (code (nodeSet k A))).card ≤ (insert (code (nodeSet k A)) (nodeSet k A)).card :=
          Finset.card_le_card hsub
      _ ≤ (nodeSet k A).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 * k + 1 := by omega

end Von
