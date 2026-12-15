module

public import Von.LinearAlgebra.ChainMatrix

@[expose] public section

namespace Von

open Classical Matrix

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- **The exact nilpotency index of the code layer's adjacency matrix.** `A ^ r` vanishes **exactly** when `r` exceeds every height in the bound:

    (A ^ r = 0) ↔ ∀ v ≤ n, H v < r

So the nilpotency index is `max H + 1`, and this is an equivalence, not just an upper bound — which is the spectral form of `VON-C-000433`'s triangle. -/
public theorem adjMatrix_codeEdge_pow_eq_zero_iff (n r : ℕ) :
    (adjMatrix (codeEdge n) ℕ) ^ r = 0 ↔ ∀ v ≤ n, H v < r := by
  constructor
  · -- a nonzero ladder count would make some column nonzero
    intro hzero v hv
    by_contra hnot
    rw [not_lt] at hnot
    have hpos : 0 < codeChainCount r v := (codeChainCount_pos_iff).mpr hnot
    have hcol := adjMatrix_pow_colsum n r v hv ℕ
    have hz : (Finset.univ.sum fun c : Fin (n + 1) =>
        (adjMatrix (codeEdge n) ℕ ^ r) c ⟨v, by omega⟩) = 0 := by
      rw [hzero]
      simp
    rw [hz] at hcol
    have hzero' : codeChainCount r v = 0 := by simpa using hcol.symm
    omega
  · -- every entry of every column vanishes
    intro h
    ext c v
    have hv : (v : ℕ) ≤ n := by omega
    have hcol := adjMatrix_pow_colsum n r (v : ℕ) hv ℕ
    have hzero : codeChainCount r (v : ℕ) = 0 :=
      codeChainCount_eq_zero_of_lt (h (v : ℕ) hv)
    rw [hzero, Nat.cast_zero] at hcol
    -- the column sums to zero and every entry is a natural number, so the entry is zero
    have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ (adjMatrix (codeEdge n) ℕ ^ r) x v := fun x _ => Nat.zero_le _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hcol c (Finset.mem_univ c)
    simpa using this

end Von
