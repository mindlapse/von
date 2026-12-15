/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.Digraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Defs.Unbundled

set_option autoImplicit false

@[expose] public section

/-!
# Chains in a strict order

A chain `a₀ → a₁ → ⋯ → aₙ` in an irreflexive transitive relation has pairwise distinct vertices:
transitivity gives `aᵢ → aⱼ` for `i < j`, and irreflexivity then rules out `aᵢ = aⱼ`.  Consequently a
chain on a finite type has at most `Fintype.card α` vertices.

This is the combinatorial fact behind the `Fintype.card` form of nilpotency: a walk of length `n`
in the `0/1` adjacency matrix of a strict order needs `n + 1` vertices, so `A ^ card = 0`.

## Main results

* `Von.edge_of_lt` — transitivity along a chain.
* `Von.injOn_of_chain` — the vertices of a chain are distinct.
* `Von.chain_length_le_card` — a chain of length `n` needs `n + 1 ≤ Fintype.card α`.
-/

universe u

namespace Von

variable {α : Type u} {E : α → α → Prop}

/-- **Transitivity along a chain**: if `g` is a chain of `E`-steps up to `n`, then `g i → g j` for
`i < j`. -/
theorem edge_of_lt (htrans : IsTrans α E) {n : ℕ} {g : ℕ → α}
    (hstep : ∀ i, i < n → E (g i) (g (i + 1))) :
    ∀ j, j ≤ n → ∀ i, i < j → E (g i) (g j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj i hi
    have hj0 : j ≠ 0 := by rintro rfl; exact absurd hi (Nat.not_lt_zero i)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact htrans.trans (g i) (g m) (g (m + 1))
        (ih m (by omega) (by omega) i hlt) (hstep m (by omega))
    · rw [heq]
      exact hstep m (by omega)

/-- **The vertices of a chain are distinct.** -/
theorem injOn_of_chain (hirr : Std.Irrefl E) (htrans : IsTrans α E) {n : ℕ} {g : ℕ → α}
    (hstep : ∀ i, i < n → E (g i) (g (i + 1))) :
    ∀ i, i ≤ n → ∀ j, j ≤ n → g i = g j → i = j := by
  have h := edge_of_lt htrans hstep
  intro i hi j hj heq
  rcases Nat.lt_trichotomy i j with hlt | heq' | hlt
  · have hedge : E (g i) (g j) := h j hj i hlt
    exact absurd (heq ▸ hedge) (hirr.irrefl (g j))
  · exact heq'
  · have hedge : E (g j) (g i) := h i hi j hlt
    exact absurd (heq ▸ hedge) (hirr.irrefl (g j))

/-- **A chain in a finite strict order has at most `Fintype.card α` vertices.** -/
theorem chain_length_le_card [Fintype α] (hirr : Std.Irrefl E) (htrans : IsTrans α E)
    {n : ℕ} {g : ℕ → α} (hstep : ∀ i, i < n → E (g i) (g (i + 1))) :
    n + 1 ≤ Fintype.card α := by
  have hinj : Function.Injective fun i : Fin (n + 1) => g i.val := by
    intro i j hij
    apply Fin.ext
    exact injOn_of_chain hirr htrans hstep i.val (by omega) j.val (by omega) hij
  simpa using Fintype.card_le_of_injective _ hinj

/-! ### Attainment: the height is realised by an actual chain -/

/-- **The height of a vertex is realised by a chain.**  `height` is a supremum over a finite set of
predecessors, hence attained; this is the graph-theoretic counterpart of `Von.memChain_height`. -/
theorem exists_chain_height [Fintype α] {E : α → α → Prop} (hwf : WellFounded E) (v : α) :
    ∃ g : ℕ → α, (∀ i, i < height hwf v → E (g i) (g (i + 1))) ∧ g (height hwf v) = v := by
  induction v using WellFounded.induction hwf with
  | h v ih =>
    rw [height_eq hwf]
    by_cases hs : (preds E v).attach = ∅
    · rw [hs, Finset.sup_empty, Nat.bot_eq_zero]
      exact ⟨fun _ => v, by intro i hi; omega, rfl⟩
    · obtain ⟨c, hc, hsup⟩ :=
        Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hs)
          (fun c : {c // c ∈ preds E v} => height hwf c.1 + 1)
      rw [hsup]
      obtain ⟨g, hg, hgn⟩ := ih c.1 (mem_preds.mp c.2)
      refine ⟨fun i => if i ≤ height hwf c.1 then g i else v, ?_, ?_⟩
      · intro i hi
        by_cases hin : i < height hwf c.1
        · simp only [ite_eq_left (by omega : i ≤ height hwf c.1),
            ite_eq_left (by omega : i + 1 ≤ height hwf c.1)]
          exact hg i hin
        · have hie : i = height hwf c.1 := by omega
          subst hie
          simp only [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ height hwf c.1 + 1 ≤ height hwf c.1), hgn]
          exact mem_preds.mp c.2
      · simp only [ite_eq_right (by omega : ¬ height hwf c.1 + 1 ≤ height hwf c.1)]

/-- **Every vertex height is bounded by the vertex count**: `height a < Fintype.card α`. -/
theorem height_lt_card [Fintype α] (hwf : WellFounded E) (hirr : Std.Irrefl E)
    (htrans : IsTrans α E) (v : α) : height hwf v < Fintype.card α := by
  obtain ⟨g, hg, -⟩ := exists_chain_height hwf v
  have := chain_length_le_card hirr htrans hg
  omega

/-- **An intact chain has height at least its length.** -/
public theorem height_ge_of_intact_chain {β : Type*} [Fintype β] {E : α → α → Prop} {E' : β → β → Prop}
    (hwfE' : WellFounded E')
    (f : α → β) (C : ℕ → α) :
    ∀ r : ℕ, (∀ i < r, E' (f (C i)) (f (C (i + 1)))) → r ≤ height hwfE' (f (C r)) := by
  intro r
  induction r with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
      intro h
      have hstep : height hwfE' (f (C n)) < height hwfE' (f (C (n + 1))) :=
        height_lt (h n (Nat.lt_succ_self n))
      have := ih fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))
      omega

end Von
