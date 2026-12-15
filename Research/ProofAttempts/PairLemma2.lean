import Von.GraphTheory.CodeLevel

/-!
# Lemma 4, ordered form — stated with `+ (-(2·…))` so subtraction is never split

    Σ_{a ∈ S} Σ_{e ∈ S.erase a} (w a − w e)²·mShape w ((S.erase a).erase e) i b
      = 2·(i+1)·(S.card − 1 − i − b)·mShape w S (i+1) b  +  −(2·(b+2)(b+1)·mShape w S i (b+2))

**`-000693` §2 recorded that the assembly failed because `rw [← Finset.mul_sum]` rewrites the FIRST sum too** — `Σ_e ((w a)²·m)` matches `Σ (a·f)` with
`a := (w a)²` — so the rewrite meant for `2·ΣC` also collapsed the first sum, and the following `sum_sub_distrib` had no `Σ − Σ` to fire on.

**Route 2 removes the ambiguity instead of addressing around it.** Two changes:

1. **State the right side with `+ (-(2·…))` rather than `− 2·…`**, so `sum_add_distrib` suffices twice and `sum_sub_distrib` is never invoked.
2. **Order the rewrites so the ambiguity cannot arise**: collapse the first two sums to their closed forms (`hs1`, `hs2`) BEFORE touching the third.
   After that, the third double sum is the only remaining sum in the goal, so `← mul_sum` has nothing else to match.

**The second point is the real one.** The fault in `-000693` was not `mul_sum`'s behaviour — that is fixed and correct — but applying it while the other sums
were still present. **A rewrite that is ambiguous in context becomes unambiguous once the competing occurrences have already been discharged**, which is a
sequencing fact, not a lemma-selection one.
-/

namespace Von

public theorem mShapeR_pair_lemma {R : Type*} [CommRing R]
    (w : ℕ → R) (S : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ S, ∑ e ∈ S.erase a, (w a - w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
      = 2 * (((i + 1 : ℕ) : R) * (((S.card - 1 - i - b : ℕ) : R)) * mShapeR w S (i + 1) b)
        + (-2) * ((((b + 2) * (b + 1) : ℕ) : R) * mShapeR w S i (b + 2)) := by
  -- expand each summand into three parts, all with `+`, so no subtraction split is needed
  have hinner : ∀ a ∈ S,
      (∑ e ∈ S.erase a, (w a - w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
        = (∑ e ∈ S.erase a, (w a) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
          + (∑ e ∈ S.erase a, (w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
          + (∑ e ∈ S.erase a, (-2) * ((w a) * (w e) * mShapeR w ((S.erase a).erase e) i b)) := by
    intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- collapse the first two sums first: after this the third is the ONLY sum left in the goal
  rw [mShapeR_pair_sq w S i b, mShapeR_pair_sq_swapped w S i b]
  -- now `← mul_sum` cannot misfire
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [mShapeR_pair_mul w S i b]
  ring

end Von
