module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Field.Rat

set_option autoImplicit false

/-!
# Casting commutes with matrix-vector multiplication

Mathlib relates `Matrix.map` to nothing of the sort: there is no `Matrix.mapMulVec`.  This file supplies the bridge in its general form — **any**
ring homomorphism `ℤ →+* ℚ` commutes with `mulVec` — and keeps the `ℤ → ℚ` cast as a one-line instance, which is what lets an integral dependence
of the membership matrix be read as a rational one (`VON-C-000219`, `-000220`).

The general form is a strict generalisation with no extra content: `ℤ` is initial among rings, so *every* `ℤ →+* ℚ` is the canonical cast, and
stating the theorem for an arbitrary `f` makes the proof say why it holds (a ring hom preserves sums and products) instead of naming the cast.
-/

open Matrix

namespace Von

/-- **A ring hom `ℤ →+* ℚ` commutes with `mulVec`**: `(M.map f) *ᵥ (f ∘ v) = f ∘ (M *ᵥ v)`.

The first `simp only` distributes `f` through the dot product's sum and product; the second closes the `Matrix.of`/`Matrix.row` gap, which is
definitional but not syntactic. -/
public theorem map_mulVec_ringHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℤ →+* ℚ) (M : Matrix ι ι ℤ) (v : ι → ℤ) :
    (M.map f) *ᵥ (fun i => f (v i)) = fun i => f ((M *ᵥ v) i) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.map, map_sum, map_mul]
  simp only [Matrix.of_apply, Matrix.row]

/-- **Casting a matrix and a vector commutes with `mulVec`**: `(M.map (↑·)) *ᵥ (↑· ∘ v) = ↑· ∘ (M *ᵥ v)` — the `ℤ → ℚ` cast case, as an
instance of `map_mulVec_ringHom`. -/
public theorem map_mulVec_intCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (v : ι → ℤ) :
    (M.map (fun x => (x : ℚ))) *ᵥ (fun i => ((v i : ℤ) : ℚ))
      = fun i => (((M *ᵥ v) i : ℤ) : ℚ) :=
  map_mulVec_ringHom (Int.castRingHom ℚ) M v

end Von
