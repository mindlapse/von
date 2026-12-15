module

public import Von.LinearAlgebra.MembershipMatrix
public import Von.SetTheory.RankTower
public import Von.SetTheory.ClosureOperator
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Div

set_option autoImplicit false

/-!
# Composing the bridges: nilpotency index meets the iterated logarithm

Two independently established correspondences meet in this file.

* Set theory ↔ linear algebra (`VON-C-000009`): for the `0/1` membership matrix of a hereditarily finite
  set `x` on its transitive closure, the nilpotency index is `rank x + 1`.
* Set theory ↔ arithmetic (`VON-C-000006`): `rank x` is the iterated logarithm of the Ackermann code
  `A x`, in the sharp two-sided form `T (rank x) ≤ A x < T (rank x + 1)` for the tower `T`.

Eliminating the set-theoretic middle term gives a statement with no set and no rank on either side: the
nilpotency index of the matrix is determined by the iterated logarithm of the code. The set theory is what
makes it provable; the statement itself is about a matrix and a number.

The hypotheses are those of the two inputs, unchanged: a membership chain of length `k` together with the
rank bound `rank x ≤ k` (together forcing `rank x = k`, by `ZFSet.memChain_iff`), and a semiring of
characteristic zero for the matrix.
-/

@[expose] public section

open ZFSet Classical

universe u

namespace Von

/-- **The composed bridge.**  For a hereditarily finite set `x` of rank `k`, the membership matrix on the
transitive closure is nilpotent with index `k + 1`, and the Ackermann code of `x` is bracketed by the tower
of twos at height `k`:

    M ^ (k + 1) = 0,   ∀ m ≤ k, M ^ m ≠ 0,   T k ≤ A x < T (k + 1).

Read off the two ends: the nilpotency index `k + 1` is one plus the largest `s` with `T s ≤ A x`, so the
matrix invariant is computed from the code alone. -/
theorem nilpotency_index_code {x : ZFSet.{u}} (hx : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.MemChain x k) (hrk : ZFSet.rank x ≤ (k : Ordinal.{u}))
    (R : Type*) [Semiring R] [CharZero R] :
    ((memMatrixTC (x := x) (h := hx) R : Matrix (tcVerts x hx) (tcVerts x hx) R) ^ (k + 1) = 0) ∧
      (∀ m : ℕ, m ≤ k →
        (memMatrixTC (x := x) (h := hx) R : Matrix (tcVerts x hx) (tcVerts x hx) R) ^ m ≠ 0) ∧
      EncTower k ≤ enc x hx ∧ enc x hx < EncTower (k + 1) := by
  have hrank : ZFSet.rank x = (k : Ordinal.{u}) :=
    le_antisymm hrk ((ZFSet.memChain_iff x k).mp hk)
  obtain ⟨h1, h2⟩ := memMatrixTC_nilpotency_index hk hrk R
  obtain ⟨h3, h4⟩ := EncTower_le_enc_lt x hx k hrank
  exact ⟨h1, h2, h3, h4⟩

/-- The same statement with the set-theoretic hypothesis eliminated in favour of the code: if the code of
`x` determines the rank, then the nilpotency index is `1 + log*`. -/
theorem nilpotency_index_eq_of_code {x : ZFSet.{u}} (hx : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.MemChain x k) (hrk : ZFSet.rank x ≤ (k : Ordinal.{u}))
    (R : Type*) [Semiring R] [CharZero R] :
    ((memMatrixTC (x := x) (h := hx) R : Matrix (tcVerts x hx) (tcVerts x hx) R) ^ (k + 1) = 0) ∧
      (∀ m : ℕ, m ≤ k →
        (memMatrixTC (x := x) (h := hx) R : Matrix (tcVerts x hx) (tcVerts x hx) R) ^ m ≠ 0) ∧
      (∀ s : ℕ, EncTower s ≤ enc x hx ↔ s ≤ k) := by
  have hrank : ZFSet.rank x = (k : Ordinal.{u}) :=
    le_antisymm hrk ((ZFSet.memChain_iff x k).mp hk)
  obtain ⟨h1, h2⟩ := memMatrixTC_nilpotency_index hk hrk R
  exact ⟨h1, h2, rank_eq_largest x hx k hrank⟩


/-- **A representation-size bound: the code is at most a tower of height = the graph size.**

For `x` with a membership graph on `n` vertices, `A x < T n`.

This is the *correct* comparison between the two representations, and it is the opposite direction from the
one first conjectured (`VON-C-000023` claimed `T (n − 1) ≤ A x`, which is **false**: since
`A x < T (rank x + 1)`, any set whose transitive closure is wider than a chain — `|tc x| ≥ rank x + 2` —
has `T (|tc x| − 1) ≥ T (rank x + 1) > A x`).  The true content is that the *rank*, not the graph size,
controls the tower: the code is bounded above by the tower at the graph size, and bounded below by the tower
at the rank, and the gap between those two heights measures how much wider than a chain the graph is.

The proof: `rank x + 1 ≤ |tc x|` (`Von.rank_succ_le_card_tc`) gives `rank x < |tc x|`, and
`rank_lt_iff_enc_lt` converts. -/
theorem enc_lt_EncTower_card_tc {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) :
    enc x hx < EncTower (ZFSet.tc x hx).card := by
  have hle : r + 1 ≤ (ZFSet.tc x hx).card := rank_succ_le_card_tc hx hr
  have hlt : ZFSet.rank x < ((ZFSet.tc x hx).card : Ordinal.{u}) := by
    rw [hr]
    exact_mod_cast Nat.lt_of_succ_le hle
  exact (rank_lt_iff_enc_lt hx _).mp hlt


/-- **The same sandwich in matrix terms.**  For `x` with `MemChain x k` and `rank x ≤ k` (so `rank x = k`),
the nilpotency index of the membership matrix and the size of the graph bracket the code between towers:

    M ^ (k + 1) = 0,  ∀ m ≤ k, M ^ m ≠ 0,   T k ≤ A x < T |tc x|.

Assembling: `k + 1` is the nilpotency index, `k` is the largest tower height below the code, and `|tc x|` is
a tower height above it.  So one object — a hereditarily finite set — has three descriptions (a set, a matrix,
a number) whose defining invariants are all read off from the same tower function, and the code's position
between `T k` and `T |tc|` is exactly the gap between the matrix's nilpotency depth and the graph's size. -/
theorem nilpotency_sandwich {x : ZFSet.{u}} (hx : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.MemChain x k) (hrk : ZFSet.rank x ≤ (k : Ordinal.{u}))
    (R : Type*) [Semiring R] [CharZero R] :
    ((memMatrixTC (x := x) (h := hx) R : Matrix (tcVerts x hx) (tcVerts x hx) R) ^ (k + 1) = 0) ∧
      (∀ m : ℕ, m ≤ k →
        (memMatrixTC (x := x) (h := hx) R : Matrix (tcVerts x hx) (tcVerts x hx) R) ^ m ≠ 0) ∧
      (∀ s : ℕ, EncTower s ≤ enc x hx ↔ s ≤ k) ∧
      enc x hx < EncTower (ZFSet.tc x hx).card := by
  have hrank : ZFSet.rank x = (k : Ordinal.{u}) :=
    le_antisymm hrk ((ZFSet.memChain_iff x k).mp hk)
  obtain ⟨h1, h2, h3⟩ := nilpotency_index_eq_of_code hx hk hrk R
  exact ⟨h1, h2, h3, enc_lt_EncTower_card_tc hx hrank⟩

/-- **The code is bounded by tower-of-tower in the rank alone.**  Composing the sandwich's upper bound
`A x < T (|tc x|)` with `|tc x| ≤ T (r+1)` removes the width entirely:

    rank x = r  →  A x < T (T (r+1)).

Before this, the upper side of the sandwich needed `|tc x|`, a quantity that `VON-C-000039` shows is not a
function of `(rank, card)`.  Now both sides of the sandwich are functions of the rank. -/
theorem enc_lt_EncTower_tower {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : enc x hx < EncTower (EncTower (r + 1)) := by
  have h1 : enc x hx < EncTower (ZFSet.tc x hx).card := enc_lt_EncTower_card_tc hx hr
  have h2 : (ZFSet.tc x hx).card ≤ EncTower (r + 1) := card_tc_le_tower hx hr
  exact lt_of_lt_of_le h1 (EncTower_mono h2)

/-- **The sharpened code bound**: `rank x = r → A x < T (1 + T r)`.

This supersedes `Von.enc_lt_EncTower_tower` (which had the far weaker `T (T (r+1)) = T (2 ^ (T r))`): the
exponent drops from a tower to `1 + T r`.  `VON-E-006` shows the width bound is attained at every rank, so no
further gain is available from this route. -/
theorem enc_lt_EncTower_succ_tower {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : enc x hx < EncTower (1 + EncTower r) := by
  have h1 : enc x hx < EncTower (ZFSet.tc x hx).card := enc_lt_EncTower_card_tc hx hr
  have h2 : (ZFSet.tc x hx).card ≤ 1 + EncTower r := card_tc_le_succ_tower hx hr
  exact lt_of_lt_of_le h1 (EncTower_mono h2)

set_option linter.style.haveILetI false in
theorem memMatrixTC_charpoly_eq_X_pow (x : ZFSet.{u}) (h : ZFSet.HF x) :
    (memMatrixTC x h ℤ).charpoly = Polynomial.X ^ (ZFSet.tc x h).card := by
  classical
  have hpos : 0 < (ZFSet.tc x h).card := Finset.card_pos.mpr ⟨x, ZFSet.self_mem_tc h⟩
  have hle : ZFSet.rank x ≤ ((ZFSet.tc x h).card : Ordinal.{u}) := by
    obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega h)
    have h1 : r ≤ (ZFSet.tc x h).card := Nat.le_of_succ_le (rank_succ_le_card_tc h hr)
    rw [hr]
    exact_mod_cast h1
  have hnil : IsNilpotent (memMatrixTC x h ℤ) :=
    ⟨(ZFSet.tc x h).card + 1, memMatrixTC_pow_eq_zero x h hle ℤ⟩
  have hred : IsNilpotent ((memMatrixTC x h ℤ).charpoly - Polynomial.X ^ Fintype.card (tcVerts x h)) :=
    Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
  haveI : IsReduced (Polynomial ℤ) := inferInstance
  have hone : (memMatrixTC x h ℤ).charpoly - Polynomial.X ^ Fintype.card (tcVerts x h) = 0 := hred.eq_zero
  rw [sub_eq_zero] at hone
  rw [hone, Fintype.card_coe]

/-- **The two exponents, side by side.**  The characteristic polynomial's exponent is the *width* `|tc x|`; the
nilpotency index — the exponent of the minimal polynomial, which `Mathlib` does not state for nilpotent
matrices in general — is `rank x + 1`, i.e. the *depth*.  They are different numbers, and the gap between them
is exactly the height/width gap of `VON-P-005`:

    charpoly exponent = |tc x|        ≥  rank x + 1  =  nilpotency index.

So the spectral data of the membership matrix separates the two graph invariants instead of conflating them:
the matrix's *size* is visible in the characteristic polynomial, its *depth* in the minimal polynomial. -/
theorem charpoly_and_nilpotency {x : ZFSet.{u}} (h : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.MemChain x k) (hrk : ZFSet.rank x ≤ (k : Ordinal.{u})) :
    (memMatrixTC x h ℤ).charpoly = Polynomial.X ^ (ZFSet.tc x h).card ∧
      (memMatrixTC x h ℤ) ^ (k + 1) = 0 ∧
      ∀ m ≤ k, (memMatrixTC x h ℤ) ^ m ≠ 0 :=
  ⟨memMatrixTC_charpoly_eq_X_pow x h, memMatrixTC_nilpotency_index hk hrk ℤ⟩

/-- **The membership matrix of a transitive set has characteristic polynomial `X ^ (|x| + 1)`.** -/
public theorem charpoly_eq_X_pow_succ_card_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hx : x.IsTransitive) :
    (memMatrixTC x h ℤ).charpoly = Polynomial.X ^ ((ZFSet.elems x h).card + 1) := by
  rw [memMatrixTC_charpoly_eq_X_pow, card_tc_eq_succ_of_transitive h hx]

/-- **The two exponents for a transitive set.**  The characteristic polynomial's exponent is `|x| + 1` — size —
while the nilpotency index is `rank x + 1` — depth.  For a general set the characteristic exponent is the width
`|tc x|`, which mixes both; transitivity is exactly the hypothesis that separates them. -/
public theorem charpoly_and_index_of_transitive {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x.IsTransitive)
    {k : ℕ} (hk : ZFSet.MemChain x k) (hrk : ZFSet.rank x ≤ (k : Ordinal.{u})) :
    (memMatrixTC x h ℤ).charpoly = Polynomial.X ^ ((ZFSet.elems x h).card + 1) ∧
      (memMatrixTC x h ℤ) ^ (k + 1) = 0 ∧ ∀ m ≤ k, (memMatrixTC x h ℤ) ^ m ≠ 0 :=
  ⟨charpoly_eq_X_pow_succ_card_of_transitive h hx, memMatrixTC_nilpotency_index hk hrk ℤ⟩

/-- **`minpoly` divides `X ^ k` for a nilpotent matrix of index `k`.** -/
public theorem minpoly_dvd_X_pow_of_pow_eq_zero {K : Type u} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) {k : ℕ} (h : A ^ k = 0) : minpoly K A ∣ Polynomial.X ^ k := by
  refine minpoly.dvd K A ?_
  simp [Polynomial.aeval_X_pow, h]

/-- The degree bound that follows: a nilpotent matrix of index `k` has minimal polynomial of degree at most `k`. -/
public theorem natDegree_minpoly_le_of_pow_eq_zero {K : Type u} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) {k : ℕ} (h : A ^ k = 0) : (minpoly K A).natDegree ≤ k := by
  have hdvd := minpoly_dvd_X_pow_of_pow_eq_zero A h
  calc (minpoly K A).natDegree ≤ (Polynomial.X ^ k : Polynomial K).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero k Polynomial.X_ne_zero)
    _ = k := Polynomial.natDegree_X_pow k

/-- **The membership matrix's minimal polynomial divides `X ^ (k+1)`.** -/
public theorem minpoly_dvd_X_pow_of_memChain {x : ZFSet.{u}} (h : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.MemChain x k) (hrk : ZFSet.rank x ≤ (k : Ordinal.{u})) :
    minpoly ℚ (memMatrixTC x h ℚ) ∣ Polynomial.X ^ (k + 1) :=
  minpoly_dvd_X_pow_of_pow_eq_zero _ (memMatrixTC_nilpotency_index hk hrk ℚ).1

/-- **A monic divisor of `X ^ n` over a field is `X ^ d`.** -/
public theorem eq_X_pow_of_monic_dvd_X_pow {K : Type u} [Field K] {n : ℕ} {p : Polynomial K}
    (hp : p.Monic) (h : p ∣ Polynomial.X ^ n) : p = Polynomial.X ^ p.natDegree := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hunit : IsUnit p := isUnit_of_dvd_one (by simpa using h)
      have hp1 : p = 1 := hp.eq_one_of_isUnit hunit
      subst hp1
      simp
    · -- split `X ^ n = X * X ^ (n - 1)` once, for both cases
      have hpow : (Polynomial.X : Polynomial K) ^ n = Polynomial.X * Polynomial.X ^ (n - 1) := by
        nth_rewrite 1 [show n = n - 1 + 1 by omega]
        rw [pow_succ']
      by_cases hXp : Polynomial.X ∣ p
      · obtain ⟨p₁, hp₁eq⟩ := hXp
        have hmon : (Polynomial.X * p₁).Monic := hp₁eq ▸ hp
        have hp₁ : p₁.Monic := Polynomial.Monic.of_mul_monic_left Polynomial.monic_X hmon
        have hdvd : p₁ ∣ Polynomial.X ^ (n - 1) := by
          obtain ⟨q, hq⟩ := h
          refine ⟨q, mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩
          rw [← hpow, hq, hp₁eq]
          ring
        have hrec := ih (n - 1) (by omega) hp₁ hdvd
        rw [hp₁eq, hrec]
        have hdeg : (Polynomial.X * Polynomial.X ^ p₁.natDegree : Polynomial K).natDegree
            = p₁.natDegree + 1 := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
            Polynomial.natDegree_X, Polynomial.natDegree_X_pow, Nat.one_add]
        rw [hdeg, pow_succ]
        ring
      · -- `X ∤ p`: the cofactor must supply the factor
        have hpc : p.coeff 0 ≠ 0 := by
          rwa [Polynomial.X_dvd_iff] at hXp
        obtain ⟨q, hq⟩ := h
        have hq0 : q.coeff 0 = 0 := by
          have h1 : (Polynomial.X ^ n : Polynomial K).coeff 0 = 0 := by
            rw [Polynomial.coeff_X_pow]
            exact ite_eq_right (by omega)
          rw [hq, Polynomial.mul_coeff_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_left hpc
        have hXq : Polynomial.X ∣ q := by
          rwa [Polynomial.X_dvd_iff]
        obtain ⟨q₁, hq₁eq⟩ := hXq
        have hdvd : p ∣ Polynomial.X ^ (n - 1) := by
          refine ⟨q₁, mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩
          rw [← hpow, hq, hq₁eq]
          ring
        exact ih (n - 1) (by omega) hp hdvd

/-- **The minimal polynomial of a nilpotent matrix is `X ^ (k+1)`.**  Divisibility gives `minpoly ∣ X^(k+1)`; the
divisor lemma turns that into `minpoly = X ^ d`; and `d ≤ k` would annihilate `A` too soon, so `d = k+1`. -/
public theorem minpoly_eq_X_pow {K : Type u} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) {k : ℕ} (h0 : A ^ (k + 1) = 0) (hne : ∀ m ≤ k, A ^ m ≠ 0) :
    minpoly K A = Polynomial.X ^ (k + 1) := by
  have hdiv : minpoly K A ∣ Polynomial.X ^ (k + 1) := minpoly_dvd_X_pow_of_pow_eq_zero A h0
  have hmon : (minpoly K A).Monic := minpoly.monic (IsIntegral.of_finite K A)
  have hX : minpoly K A = Polynomial.X ^ (minpoly K A).natDegree :=
    eq_X_pow_of_monic_dvd_X_pow hmon hdiv
  have hdeg : (minpoly K A).natDegree = k + 1 := by
    refine le_antisymm (natDegree_minpoly_le_of_pow_eq_zero A h0) ?_
    by_contra hcon
    push Not at hcon
    have hd : (minpoly K A).natDegree ≤ k := by omega
    have hann : Polynomial.aeval A (Polynomial.X ^ (minpoly K A).natDegree : Polynomial K) = 0 := by
      rw [← hX]
      exact minpoly.aeval K A
    rw [Polynomial.aeval_X_pow] at hann
    exact hne _ hd hann
  rw [hX, hdeg]

/-- **The minimal polynomial of the membership matrix is `X ^ (k+1)`.**  Composing the general nilpotent result with
`Von.memMatrixTC_nilpotency_index`; with `k = rank x` this is `minpoly = X ^ (rank x + 1)`, closing the
minimal-polynomial half of `VON-P-003` §9. -/
public theorem minpoly_eq_X_pow_of_memChain {x : ZFSet.{u}} (h : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.MemChain x k) (hrk : ZFSet.rank x ≤ (k : Ordinal.{u})) :
    minpoly ℚ (memMatrixTC x h ℚ) = Polynomial.X ^ (k + 1) :=
  minpoly_eq_X_pow _ (memMatrixTC_nilpotency_index hk hrk ℚ).1 (memMatrixTC_nilpotency_index hk hrk ℚ).2

end Von
