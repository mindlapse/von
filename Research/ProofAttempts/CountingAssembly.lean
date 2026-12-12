import Von.LinearAlgebra.MatrixEdgeCount

namespace Von
open Classical
variable {x : ZFSet.{u}}

/-- The constraints at the levels below `r`. -/
noncomputable def Tlow (x : ZFSet.{u}) (h : ZFSet.HF x) (r : ℕ) :
    (tcVerts x h → ℚ) →ₗ[ℚ]
      ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ) :=
  LinearMap.pi fun a => (LinearMap.proj a.1).comp ((memMatrixTC x h ℚ).mulVecLin)

theorem ker_eq_inf (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w) :
    LinearMap.ker (memMatrixTC x h ℚ).mulVecLin
      = vanishAbove x h r ⊓ LinearMap.ker (Tlow x h r) := by
  refine Submodule.ext fun c => ?_
  constructor
  · intro hc
    have hc0 : (memMatrixTC x h ℚ).mulVec c = 0 := by
      have := LinearMap.mem_ker.mp hc; rwa [Matrix.mulVecLin_apply] at this
    refine ⟨ker_le_vanishAbove h r hrep hc0, ?_⟩
    refine LinearMap.mem_ker.mpr ?_
    funext a
    have h0 : (memMatrixTC x h ℚ).mulVecLin c = 0 := LinearMap.mem_ker.mp hc
    simpa [Tlow] using congrFun h0 a.1
  · rintro ⟨hcW, hcT⟩
    have hc0 : (memMatrixTC x h ℚ).mulVec c = 0 := by
      rw [mulVec_eq_zero_iff_truncated h r hrep]
      refine ⟨hcW, fun a ha => ?_⟩
      have := congrFun (LinearMap.mem_ker.mp hcT) ⟨a, ha⟩
      simpa [Tlow, Matrix.mulVecLin_apply] using this
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hc0

/-- **Counting bound**: with no repeated level above `r`, `|level r| ≤ nullity(A)`. -/
public theorem card_level_le_finrank_ker (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w) :
    Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}
      ≤ Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) := by
  classical
  set K := LinearMap.ker (Tlow x h r) with hK
  set T' : vanishAbove x h r →ₗ[ℚ]
      ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ) :=
    (Tlow x h r).comp (vanishAbove x h r).subtype with hT'
  have hkerT' : LinearMap.ker T' = Submodule.comap (vanishAbove x h r).subtype K := by
    rw [hT', LinearMap.ker_comp]
  have hrn := LinearMap.finrank_range_add_finrank_ker T'
  have hrle : Module.finrank ℚ (LinearMap.range T')
      ≤ Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} := by
    -- TARGET 3: `finrank (codomain) = card{rank < r}`, then `le_rfl`.  `rw` cannot see the pattern because the
    -- codomain is `↥(...) → ℚ` with the subtype as index; `exact le_of_eq (Module.finrank_fintype_fun_eq_card ℚ)` leaves a
    -- stuck instance, so this needs an explicit `rfl`-level restatement.
    sorry
  have hW : Module.finrank ℚ (vanishAbove x h r)
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} :=
    finrank_vanishAbove h r
  -- dimension of `ker A` equals dimension of `ker T'`
  -- TARGET 1: the two kernels are linearly equivalent, via `ker_eq_inf` and `ker T' = comap W.subtype K`.
  have hfib : Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin)
      = Module.finrank ℚ (LinearMap.ker T') := by
    sorry
  -- TARGET 2: the cardinality split `#(≤ r) = #(< r) + #(= r)`.
  have hsplit : Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})}
      = Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})}
        + Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} := by
    sorry
  rw [hfib]
  omega

end Von