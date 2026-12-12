import Von.LinearAlgebra.MatrixEdgeCount
open Matrix

namespace Von
section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- **Nullity one forces injective rank.** -/
public theorem inj_of_finrank_ker_eq_one {x : ZFSet.{u}} (h : ZFSet.HF x)
    (h1 : Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) = 1) :
    ∀ v w : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) = ZFSet.rank (w : ZFSet.{u}) → v = w := by
  classical
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  have hle : ∀ v : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) ≤ (N : Ordinal.{u}) := by
    intro v; rw [← hN]; exact ZFSet.rank_le_of_mem_tc h v.2
  -- downward induction: level r has at most one element whenever N - r ≤ k
  have key : ∀ k : ℕ, ∀ r : ℕ, N - r ≤ k →
      Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have hrN : N ≤ r := by omega
      have hrE : r = N := le_antisymm ?_ hrN
      · subst hrE
        refine card_level_le_one_of_finrank_ker_eq_one h N ?_ h1
        intro v w s hs hv hw
        have : (N : Ordinal.{u}) < (s : Ordinal.{u}) := by
          rw [← hrE]; rw [← hv]; exact lt_of_le_of_lt (hle v) (by exact_mod_cast hs)
        exact absurd this (not_lt.mpr (le_of_lt (hle w)))
      · -- r ≤ N
        by_contra hlt
        push_neg at hlt
        have : N < r := Nat.lt_of_le_of_ne hlt (Ne.symm (by omega))
        omega
    | succ k ih =>
      intro r hr
      by_cases hsmall : N - r ≤ k
      · exact ih r hsmall
      · push_neg at hsmall
        have hNr : N - r = k + 1 := by omega
        refine card_level_le_one_of_finrank_ker_eq_one h r ?_ h1
        intro v w s hrs hv hw
        have hsN : s ≤ N := by
          have := hle w
          rw [hw] at this
          exact_mod_cast this
        have hNs : N - s ≤ k := by omega
        exact eq_of_card_level_le_one h s (ih s hNs) hv hw
  -- conclude
  intro v w hvw
  have hvN : ZFSet.rank (v : ZFSet.{u}) ≤ (N : Ordinal.{u}) := hle v
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ZFSet.rank (v : ZFSet.{u}) = (n : Ordinal.{u}) := by
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp ?_
    · exact ⟨n, hn⟩
    · rw [← hN]; exact lt_of_le_of_lt hvN (by exact_mod_cast Nat.lt_succ_self N)
  have hnN : n ≤ N := by
    have : (n : Ordinal.{u}) ≤ (N : Ordinal.{u}) := by rw [← hn]; exact hvN
    exact_mod_cast this
  exact eq_of_card_level_le_one h n (key (N - n) n (by omega)) hn (hvw.trans hn.symm ▸ rfl)

end
end Von
