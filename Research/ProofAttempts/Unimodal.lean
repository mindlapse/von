module

public import Von.GraphTheory.CodeLevel

@[expose] public section

namespace Von

/-- **A negative margin plus a negative peak step stays negative.** The recursion `peakStep w (k+1) = topMargin w k +
w (k+2) · peakStep w k` has both terms negative, so the sign cannot recover. Three lines, and it is the structural
reason the elementary symmetric coefficients are unimodal: once the share starts to descend, it keeps descending. -/
public theorem peakStep_neg_step (w : ℕ → ℕ) (k : ℕ)
    (ht : topMargin w k < 0) (hs : peakStep w k < 0) : peakStep w (k + 1) < 0 := by
  rw [peakStep_succ]
  have hw : (0 : ℤ) ≤ (w (k + 2) : ℤ) := Int.natCast_nonneg _
  have hprod : (w (k + 2) : ℤ) * peakStep w k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw (le_of_lt hs)
  linarith

/-- **The margin is negative exactly when the reciprocal sum exceeds one.** This is `topMargin_eq_prod_mul_recip` with
the sign read off, and it connects the unimodality below to `VON-C-000492`'s drop condition: the same inequality
`1 < Σ 1/w_j` that makes the top rung fall is what makes the descent irreversible. -/
public theorem topMargin_neg_of_one_lt_recipSum (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ)
    (hσ : 1 < recipSum w (k + 2)) : (topMargin w k : ℚ) < 0 := by
  rw [topMargin_eq_prod_mul_recip w hw k]
  have hne : prefixProd w (k + 2) ≠ 0 := by
    simp only [prefixProd]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hw j)
  have hP : (0 : ℚ) < (prefixProd w (k + 2) : ℚ) := by
    have h : (0 : ℕ) < prefixProd w (k + 2) := Nat.pos_of_ne_zero hne
    exact_mod_cast h
  nlinarith

/-- **Once the peak step is negative it stays negative** — the unimodality of the coefficients, stated as the
irreversibility of the descent. Requires the margin to be negative throughout the range, which
`topMargin_neg_of_one_lt_recipSum` supplies wherever the reciprocal sum exceeds one. -/
public theorem peakStep_neg_all (w : ℕ → ℕ) (j : ℕ)
    (ht : ∀ m, j ≤ m → topMargin w m < 0) :
    ∀ n, j ≤ n → peakStep w j < 0 → peakStep w n < 0 := by
  intro n hjn h
  induction n, hjn using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact peakStep_neg_step w m (ht m hm) ih

/-- The ladder's reciprocal sum is at least two, from two terms on: `1/w_0 + 1/w_1 = 2`. -/
public theorem two_le_recipSum_ladderWeight (m : ℕ) (hm : 2 ≤ m) : (2 : ℚ) ≤ recipSum ladderWeight m := by
  have hsplit : recipSum ladderWeight 2
      = 1 / (ladderWeight 0 : ℚ) + 1 / (ladderWeight 1 : ℚ) := by
    simp only [recipSum, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have h2 : recipSum ladderWeight 2 = 2 := by
    rw [hsplit, ladderWeight_zero, ladderWeight_one]
    norm_num
  calc (2 : ℚ) = recipSum ladderWeight 2 := h2.symm
    _ ≤ recipSum ladderWeight m := recipSum_mono ladderWeight hm

/-- **The ladder's top margin is negative at every index** — its reciprocal sum exceeds one, so the top rung always
falls. -/
public theorem ladder_topMargin_neg (k : ℕ) : topMargin ladderWeight k < 0 := by
  have hw : ∀ j, ladderWeight j ≠ 0 := fun j => ne_of_gt (ladderWeight_pos j)
  have hσ : (1 : ℚ) < recipSum ladderWeight (k + 2) := by
    have h := two_le_recipSum_ladderWeight (k + 2) (by omega)
    linarith
  have h := topMargin_neg_of_one_lt_recipSum ladderWeight hw k hσ
  exact_mod_cast h

/-- **The ladder's elementary symmetric coefficients are unimodal, with the descent irreversible.** Once the peak step
is negative at any index, it is negative at every later index. Combined with `ladder_peak_at_top_all` — which says the
steps are positive up to the top — this says the ladder's share rises monotonically to the top and then descends: exactly
one sign change, and it is the reason the peak cannot move more than one rung under a weight increase (`von-e-237`).

Note that this needs nothing about the tower's growth: it is a consequence of `1 < Σ 1/w_j` alone, i.e. of the top rung's
drop condition holding at every prefix. -/
public theorem ladder_peakStep_neg_stays (j n : ℕ) (hjn : j ≤ n) (h : peakStep ladderWeight j < 0) :
    peakStep ladderWeight n < 0 :=
  peakStep_neg_all ladderWeight j (fun m _ => ladder_topMargin_neg m) n hjn h

end Von
