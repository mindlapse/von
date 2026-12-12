import Von.LinearAlgebra.MatrixEdgeCount
namespace Von
section

/-- **`rank` is attained**: a set of rank `k+1` has a member of rank `k`. -/
public theorem exists_mem_rank_eq {v : ZFSet.{u}} {k : ℕ}
    (hv : ZFSet.rank v = ((k + 1 : ℕ) : Ordinal.{u})) :
    ∃ u ∈ v, ZFSet.rank u = (k : Ordinal.{u}) := by
  by_contra h
  push_neg at h
  have hle : ZFSet.rank v ≤ (k : Ordinal.{u}) := by
    rw [ZFSet.rank_le_iff]
    intro u hu
    have h1 : ZFSet.rank u < ((k + 1 : ℕ) : Ordinal.{u}) := by
      rw [← hv]; exact ZFSet.rank_lt_of_mem hu
    obtain ⟨n, _, hn⟩ := exists_natCast_of_le (o := ZFSet.rank u) (k + 1) (le_of_lt h1)
    have hn1 : n < k + 1 := by
      rw [hn] at h1
      exact_mod_cast h1
    have hnk : n ≠ k := by
      intro hnk
      exact h u hu (by rw [hn, hnk])
    have : n < k := by omega
    rw [hn]
    exact_mod_cast this
  rw [hv] at hle
  exact absurd hle (not_le.mpr (by exact_mod_cast Nat.lt_succ_self k))

end
end Von
