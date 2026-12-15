import Von.GraphTheory.CodeLevel

/-!
# `#928` — `mShape` over a commutative ring: the product and counting lemmas

`-000623` recorded that `-000609` lemma 4's `(w a − w c)²` cannot be stated over `ℕ` at all, because subtraction truncates, and that the fix is
to generalise `mShape`. This file generalises the three lemmas that carry the actual content.

**A prediction that was wrong, in one compile.** I expected the `ℕ` proofs' `push_cast; ring` friction — needed after `nsmul_eq_mul`, because
`Finset.sum_const` produces `↑n * x` while the goal has `n * x` — to *disappear* over a general `CommSemiring R`, on the theory that `(b + 1)`
and `↑(b + 1)` would then be the same term.

**They are not.** The target's `(b + 1)` elaborates as `↑b + 1` while `nsmul_eq_mul` produces `↑(b + 1)`, so the coercion reappears in a
new form and `push_cast; ring` is still required. **The generalisation buys the ability to subtract; it does not buy shorter proofs.**
Recording that is the point: "stating it at its natural generality is also shorter" is a plausible-sounding claim that is false here, and it
cost one compile to find out.
-/

namespace Von

/-- **The squared-product identity over a commutative semiring.** -/
public theorem prod_erase_sq_mul_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    (A.erase a).prod (fun x => w x ^ 2) * w a ^ 2 = A.prod (fun x => w x ^ 2) := by
  conv_rhs => rw [← Finset.insert_erase ha]
  rw [Finset.prod_insert (by simp), mul_comm]

/-- **The single-product identity over a commutative semiring.** -/
public theorem mul_prod_erase_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    w a * (A.erase a).prod w = A.prod w := by
  conv_rhs => rw [← Finset.insert_erase ha]
  rw [Finset.prod_insert (by simp)]

/-- **`-000609` lemma 3's core over a commutative semiring** — the `ℕ` version is the instance `R = ℕ`. -/
public theorem sum_mul_esymm_erase_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (T : Finset ℕ) (b : ℕ) :
    (∑ a ∈ T, w a * ∑ B ∈ (T.erase a).powersetCard b, B.prod w)
      = (b + 1) * ∑ B' ∈ T.powersetCard (b + 1), B'.prod w := by
  have hinner : ∀ B' ∈ T.powersetCard (b + 1),
      (∑ a ∈ B', w a * (B'.erase a).prod w) = (b + 1) * B'.prod w := by
    intro B' hB'
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hB'
    have hpt : ∀ a ∈ B', w a * (B'.erase a).prod w = B'.prod w := fun a ha => mul_prod_erase_gen w B' a ha
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  calc (∑ a ∈ T, w a * ∑ B ∈ (T.erase a).powersetCard b, B.prod w)
      = ∑ a ∈ T, ∑ B ∈ (T.erase a).powersetCard b, w a * B.prod w := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Finset.mul_sum]
    _ = ∑ B' ∈ T.powersetCard (b + 1), ∑ a ∈ B', w a * (B'.erase a).prod w :=
        sum_erase_reindex T b (fun a B => w a * B.prod w)
    _ = ∑ B' ∈ T.powersetCard (b + 1), (b + 1) * B'.prod w :=
        Finset.sum_congr rfl hinner
    _ = (b + 1) * ∑ B' ∈ T.powersetCard (b + 1), B'.prod w := by
        rw [Finset.mul_sum]

end Von
