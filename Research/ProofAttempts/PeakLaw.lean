module

public import Von.GraphTheory.CodeLevel

@[expose] public section

namespace Von

/-- **The full share rises wherever the deleted share rises.** With `j` isolated in `range h`, the rung difference of the
full family is a positive combination of two rung differences of the family with `j` removed:

    e_r − e_{r−1}  =  (E_r − E_{r−1})  +  w_j · (E_{r−1} − E_{r−2})

so if the deleted family's share is still rising at both `r−1` and `r`, the full family's share is still rising at `r`.

**This is the mechanism behind the measured law that deleting one weight lowers the peak by at most one rung**
(`von-e-239`: `p − q ∈ {0,1}` over 52,353 single-weight deletions, never outside). Since the deleted sequence is unimodal
(`VON-C-000516`), it rises at every rung up to its own peak, so the full family rises at every rung up to that peak too —
its peak is never lower. -/
public theorem esymmSub_step_of_deletion (w : ℕ → ℕ) (j h r : ℕ) (hj : j < h) (hr : 2 ≤ r)
    (h1 : esymmFin w (r - 1) ((Finset.range h).erase j) ≤ esymmFin w r ((Finset.range h).erase j))
    (h2 : esymmFin w (r - 2) ((Finset.range h).erase j)
      ≤ esymmFin w (r - 1) ((Finset.range h).erase j)) :
    esymmSub w (r - 1) h ≤ esymmSub w r h := by
  have e1 : esymmSub w r h
      = esymmFin w r ((Finset.range h).erase j) + w j * esymmFin w (r - 1) ((Finset.range h).erase j) := by
    have h := esymmSub_affine_in_weight w j h (r - 1) hj
    rwa [show r - 1 + 1 = r from by omega] at h
  have e2 : esymmSub w (r - 1) h
      = esymmFin w (r - 1) ((Finset.range h).erase j)
        + w j * esymmFin w (r - 2) ((Finset.range h).erase j) := by
    have h := esymmSub_affine_in_weight w j h (r - 2) hj
    rwa [show r - 2 + 1 = r - 1 from by omega] at h
  rw [e1, e2]
  nlinarith [h1, h2]

/-- The first rung: `e_1 ≥ e_0` whenever the deleted family's `E_1` is at least `E_0 = 1`. The `r = 1` case of
`esymmSub_step_of_deletion`, handled separately because it has no `E_{r−2}`. -/
public theorem esymmSub_step_one_of_deletion (w : ℕ → ℕ) (j h : ℕ) (hj : j < h)
    (h1 : esymmFin w 0 ((Finset.range h).erase j) ≤ esymmFin w 1 ((Finset.range h).erase j)) :
    esymmSub w 0 h ≤ esymmSub w 1 h := by
  have e1 : esymmSub w 1 h
      = esymmFin w 1 ((Finset.range h).erase j) + w j * esymmFin w 0 ((Finset.range h).erase j) := by
    have h := esymmSub_affine_in_weight w j h 0 hj
    rwa [show 0 + 1 = 1 from rfl] at h
  have hE0 : esymmFin w 0 ((Finset.range h).erase j) = 1 := by simp [esymmFin]
  have hzero : esymmSub w 0 h = 1 := by simp [esymmSub]
  rw [hE0] at h1
  rw [e1, hzero, hE0]
  omega

/-- **Deletion lowers every rung.** The `r`-subsets of `range h` avoiding `j` are a subfamily of all `r`-subsets, so
`E_r ≤ e_r` for every `r`. -/
public theorem esymmFin_erase_le (w : ℕ → ℕ) (j h r : ℕ) (_hj : j < h) :
    esymmFin w r ((Finset.range h).erase j) ≤ esymmSub w r h := by
  have hsub : (Finset.range h).erase j ⊆ Finset.range h := Finset.erase_subset _ _
  have hmain : (Finset.powersetCard r ((Finset.range h).erase j)).sum (fun t => t.prod w)
      ≤ (Finset.powersetCard r (Finset.range h)).sum (fun t => t.prod w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (n := r) hsub)
      (fun t _ _ => Nat.zero_le _)
  simpa only [esymmFin, esymmSub] using hmain

end Von
