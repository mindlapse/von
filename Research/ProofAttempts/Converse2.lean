import Von.LinearAlgebra.MatrixEdgeCount
open Matrix
#check @Von.exists_natCast_of_le
#check @Ordinal.lt_omega0

namespace Von
section
attribute [local instance] Classical.propDecidable Classical.decEq

public theorem inj_of_finrank_ker_eq_one {x : ZFSet.{u}} (h : ZFSet.HF x)
    (h1 : Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) = 1) :
    ∀ v w : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) = ZFSet.rank (w : ZFSet.{u}) → v = w := by
  classical
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  have hle : ∀ v : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) ≤ (N : Ordinal.{u}) := by
    intro v; rw [← hN]; exact ZFSet.rank_le_of_mem_tc h v.2
  have key : ∀ k r : ℕ, r ≤ N → N - r ≤ k →
      Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro r hrN hr
      have hrE : r = N := by omega
      refine card_level_le_one_of_finrank_ker_eq_one h r ?_ h1
      intro v w s hs hv hw
      have hlt : (N : Ordinal.{u}) < (s : Ordinal.{u}) := by
        rw [← hrE]; exact_mod_cast hs
      exact absurd hlt (not_lt.mpr (by rw [← hw]; exact hle w))
    | succ k ih =>
      intro r hrN hr
      by_cases hsmall : N - r ≤ k
      · exact ih r hrN hsmall
      · push_neg at hsmall
        have hNr : N - r = k + 1 := by omega
        refine card_level_le_one_of_finrank_ker_eq_one h r ?_ h1
        intro v w s hrs hv hw
        have hsN : s ≤ N := by
          have := hle w; rw [hw] at this; exact_mod_cast this
        exact eq_of_card_level_le_one h s (ih s hsN (by omega)) hv hw
  intro v w hvw
  obtain ⟨n, hn1, hn⟩ := exists_natCast_of_le (o := ZFSet.rank (v : ZFSet.{u})) (N + 1) (by
    exact le_trans (hle v) (by exact_mod_cast Nat.le_succ N))
  have hnN : n ≤ N := by
    have : (n : Ordinal.{u}) ≤ (N : Ordinal.{u}) := by rw [← hn]; exact hle v
    exact_mod_cast this
  have hv' : ZFSet.rank (v : ZFSet.{u}) = (n : Ordinal.{u}) := hn
  rw [hvw] at hn
  exact eq_of_card_level_le_one h n (key (N - n) n hnN (by omega)) hv' hn

end
end Von