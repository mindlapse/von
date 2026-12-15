import Von.GraphTheory.CodeLevel

/-!
# `#928` — `mShape` over a commutative ring, and lemma 1's port

The definition and `-000609` lemma 1 over an arbitrary `CommSemiring R`. This is the enabling step for lemma 4, whose `(w a − w c)²` cannot be
stated over `ℕ` at all.

**`CommSemiring` and not `CommRing`.** `mShape`, lemma 1 and lemma 3 are all subtraction-free, so a semiring suffices; only lemma 4's
`(w a − w c)²` needs a ring. Stating them at `CommSemiring` means `R = ℕ` remains an instance, so the existing `ℕ` theorems are recoverable
rather than orphaned.

**Lemma 2 will not port this way.** Its coefficient `s.card − i − b` is a subtraction of *cardinalities*, so it stays `ℕ`-valued and enters
the ring statement as `↑(s.card − i − b)`. That is a different shape and is left for its own task rather than forced here.
-/

namespace Von

/-- **The monomial symmetric function with `i` squares and `b` singles, over a commutative semiring.** -/
public noncomputable def mShapeR {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) : R :=
  ∑ A ∈ s.powersetCard i, (A.prod fun x => w x ^ 2) * (∑ B ∈ (s \ A).powersetCard b, B.prod w)

/-- **The `ℕ` definition is the `R = ℕ` instance** — not an independent definition. -/
public theorem mShape_eq_mShapeR (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) :
    mShape w s i b = mShapeR w s i b := rfl

/-- **`-000609` lemma 1 over a commutative semiring.** -/
public theorem mShapeR_sq_sum_erase {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ s, w a ^ 2 * mShapeR w (s.erase a) i b) = (i + 1) * mShapeR w s (i + 1) b := by
  have hL : ∀ a : ℕ, w a ^ 2 * mShapeR w (s.erase a) i b
      = ∑ A ∈ (s.erase a).powersetCard i, (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w := by
    intro a
    have hdef : mShapeR w (s.erase a) i b
        = ∑ A ∈ (s.erase a).powersetCard i,
            (A.prod (fun x => w x ^ 2)) * ∑ B ∈ ((s.erase a) \ A).powersetCard b, B.prod w := rfl
    rw [hdef, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [erase_sdiff_eq_sdiff_erase, sum_powersetCard_erase]
    ring
  have hR : mShapeR w s (i + 1) b
      = ∑ U ∈ s.powersetCard (i + 1),
          (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := rfl
  calc (∑ a ∈ s, w a ^ 2 * mShapeR w (s.erase a) i b)
      = ∑ a ∈ s, ∑ A ∈ (s.erase a).powersetCard i, (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact hL a
    _ = ∑ U ∈ s.powersetCard (i + 1), ∑ a ∈ U,
          ((U.erase a).prod (fun x => w x ^ 2)) * w a ^ 2
            * ∑ B ∈ (s \ (U.erase a)).powersetCard b, if a ∈ B then 0 else B.prod w :=
        sum_erase_reindex s i (fun a A => (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w)
    _ = ∑ U ∈ s.powersetCard (i + 1),
          (i + 1) * ((U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w) := by
        refine Finset.sum_congr rfl ?_
        intro U hU
        obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
        have hconst : ∀ a ∈ U, ((U.erase a).prod (fun x => w x ^ 2)) * w a ^ 2
            * ∑ B ∈ (s \ (U.erase a)).powersetCard b, (if a ∈ B then 0 else B.prod w)
            = (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := by
          intro a haU
          have hnotin : a ∉ s \ U := fun h => (Finset.mem_sdiff.mp h).2 haU
          rw [sdiff_erase_eq_insert_sdiff s U a hUsub haU,
              sum_powersetCard_insert_zero (s \ U) b a hnotin (fun B => B.prod w),
              prod_erase_sq_mul_gen w U a haU]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hUcard, nsmul_eq_mul]
        push_cast
        ring
    _ = (i + 1) * ∑ U ∈ s.powersetCard (i + 1),
          (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := by
        rw [Finset.mul_sum]
    _ = (i + 1) * mShapeR w s (i + 1) b := by
        rw [hR]

end Von
