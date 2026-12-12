import Von.LinearAlgebra.MatrixEdgeCount

/-! Probe for step 3a: the dimension of the vectors vanishing above level `r`, via projection and rank-nullity. -/

namespace Von

open Classical

variable {x : ZFSet.{u}}

/-- Vectors vanishing strictly above level `r`. -/
def vanishAbove (x : ZFSet.{u}) (h : ZFSet.HF x) (r : ℕ) : Submodule ℚ (tcVerts x h → ℚ) where
  carrier := {c | ∀ v : tcVerts x h, (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) → c v = 0}
  add_mem' := by
    intro a b ha hb v hv
    rw [Pi.add_apply, ha v hv, hb v hv, add_zero]
  zero_mem' := by
    intro v _
    rfl
  smul_mem' := by
    intro k a ha v hv
    rw [Pi.smul_apply, ha v hv, smul_zero]

/-- Restriction to the levels strictly above `r`. -/
noncomputable def projAbove (x : ZFSet.{u}) (h : ZFSet.HF x) (r : ℕ) :
    (tcVerts x h → ℚ) →ₗ[ℚ] ({v : tcVerts x h // (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u})} → ℚ) :=
  LinearMap.pi fun v => LinearMap.proj v.1

theorem ker_projAbove (h : ZFSet.HF x) (r : ℕ) :
    LinearMap.ker (projAbove x h r) = vanishAbove x h r := by
  refine Submodule.ext fun c => ?_
  constructor
  · intro hc v hv
    have := congrFun (LinearMap.mem_ker.mp hc) ⟨v, hv⟩
    simpa [projAbove] using this
  · intro hc
    rw [LinearMap.mem_ker]
    funext w
    simpa [projAbove] using hc w.1 w.2

theorem surjective_projAbove (h : ZFSet.HF x) (r : ℕ) : Function.Surjective (projAbove x h r) := by
  intro g
  refine ⟨fun v => if hv : (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) then g ⟨v, hv⟩ else 0, ?_⟩
  funext w
  simp only [projAbove, LinearMap.pi_apply, LinearMap.proj_apply]
  exact dif_pos w.2

/-- **Dimension of the vanishing submodule**: it is the space of functions on the levels `≤ r`. -/
theorem finrank_vanishAbove (h : ZFSet.HF x) (r : ℕ) :
    Module.finrank ℚ (vanishAbove x h r)
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} := by
  classical
  rw [← ker_projAbove h r]
  have hrn := LinearMap.finrank_range_add_finrank_ker (projAbove x h r)
  rw [show Module.finrank ℚ (tcVerts x h → ℚ) = Fintype.card (tcVerts x h) from
    Module.finrank_fintype_fun_eq_card ℚ] at hrn
  have hrange : Module.finrank ℚ (LinearMap.range (projAbove x h r))
      = Fintype.card {v : tcVerts x h // (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u})} := by
    rw [LinearMap.range_eq_top.mpr (surjective_projAbove h r), finrank_top,
      Module.finrank_fintype_fun_eq_card ℚ]
  rw [hrange] at hrn
  have hcomp : Fintype.card {v : tcVerts x h // ¬ ((r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}))}
      = Fintype.card (tcVerts x h)
        - Fintype.card {v : tcVerts x h // (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u})} :=
    Fintype.card_subtype_compl _
  have hcongr : Fintype.card {v : tcVerts x h // ¬ ((r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}))}
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun v => not_lt))
  omega

end Von
