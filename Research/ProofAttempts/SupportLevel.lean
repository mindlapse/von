import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe for : the support step of the counting bound -- weights vanish above the highest repeated level. -/

namespace Von

variable {x : ZFSet.{u}}

/-- **Support step of the counting bound.**  If no level above `r` is repeated, every kernel vector vanishes above level `r`.
This is `support_rank_zero_of_inj` with the descent stopped at `r`; it is the hypothesis the counting argument needs in order to restrict
to vectors supported on levels `≤ r`. -/
public theorem support_rank_le_of_no_repeat_above (h : ZFSet.HF x) (r : ℕ)
    (hinj : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w)
    {c : tcVerts x h → ℚ} (hc : (memMatrixTC x h ℚ).mulVec c = 0)
    {v : tcVerts x h} (hv : c v ≠ 0) :
    ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u}) := by
  classical
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  have key : ∀ k, ∀ n, r ≤ n → n ≤ N → N - n = k →
      ∀ w : tcVerts x h, c w ≠ 0 → ZFSet.rank (w : ZFSet.{u}) ≤ (n : Ordinal.{u}) := by
    intro k
    induction k with
    | zero =>
      intro n hr hn hk w hw
      have hnN : n = N := by omega
      subst hnN
      rw [← hN]
      exact ZFSet.rank_le_of_mem_tc h w.2
    | succ k ih =>
      intro n hr hn hk w hw
      have hPn1 : ∀ w : tcVerts x h, c w ≠ 0 →
          ZFSet.rank (w : ZFSet.{u}) ≤ ((n + 1 : ℕ) : Ordinal.{u}) :=
        ih (n + 1) (by omega) (by omega) (by omega)
      by_contra hcon
      simp only [not_le] at hcon
      obtain ⟨i, hi, hrank⟩ := exists_natCast_of_le (o := ZFSet.rank (w : ZFSet.{u})) (n + 1) (hPn1 w hw)
      have hgt : ((n : ℕ) : Ordinal.{u}) < ((i : ℕ) : Ordinal.{u}) := by rw [hrank] at hcon; exact hcon
      have hni : n < i := by exact_mod_cast hgt
      have hieq : i = n + 1 := by omega
      subst hieq
      have htwo := exists_two_of_weight_ne_zero h hc hPn1 hw hrank
      rcases htwo with hr0 | ⟨w', hw'ne, hw'rank⟩
      · omega
      · exact hw'ne (hinj w' w (n + 1) (by omega) hw'rank hrank)
  by_cases hrN : r ≤ N
  · exact key (N - r) r le_rfl hrN (by omega) v hv
  · simp only [not_le] at hrN
    have h1 : ZFSet.rank (v : ZFSet.{u}) ≤ ((N : ℕ) : Ordinal.{u}) := by
      rw [← hN]; exact ZFSet.rank_le_of_mem_tc h v.2
    have h2 : ((N : ℕ) : Ordinal.{u}) ≤ ((r : ℕ) : Ordinal.{u}) := by exact_mod_cast le_of_lt hrN
    exact le_trans h1 h2

end Von