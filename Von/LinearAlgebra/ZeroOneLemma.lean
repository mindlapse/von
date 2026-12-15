module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

/-!
# Zero-one vectors in a subspace: at most `2^r`

An `r`-dimensional subspace of `ℚ^ι` (ι finite) contains at most `2^r` vectors whose coordinates all lie in `{0,1}`.  The engine is the
**projection lemma**: a subspace with `finrank ≤ r` is injectively projected onto at most `r` coordinates, proved by the greedy
argument (while the subspace of vectors vanishing on the chosen coordinates is nonzero, add a coordinate nonzero on it; the finrank
strictly drops each step).

The bound is sharp: the coordinate-equality family `span{e_{2i} + e_{2i+1}} ⊆ ℚ^{2k}` has finrank `k` and exactly `2^k` zero-one
vectors (`VON-E-051`).

Application (`VON-P-013` §6.3): the rows of the membership matrix of a hereditarily finite set are *distinct* indicators of member
sets, so they are distinct zero-one vectors in a space of dimension `rank(A)`, giving `width ≤ 2^{rank(A)}` — a width-based lower
bound on `rank(A)`, complementary to the depth-based `rank x ≤ rank(A)`.
-/

open Module Classical

namespace Von

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate functional as a linear map on `Fin n → ℚ`. -/
@[expose] public noncomputable def coord (j : ι) : (ι → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj j

@[simp] public theorem coord_apply (j : ι) (v : ι → ℚ) : coord j v = v j := rfl

/-- **Projection lemma.** A subspace of `ℚ^ι`, `ι` finite, with `finrank ≤ r`, is injectively projected onto at most `r` coordinates. -/
public theorem exists_coord_inj :
    ∀ (r : ℕ) (W : Submodule ℚ (ι → ℚ)), Module.finrank ℚ W ≤ r →
      ∃ J : Finset ι, J.card ≤ r ∧ ∀ v ∈ W, (∀ j ∈ J, v j = 0) → v = 0 := by
  intro r
  induction r with
  | zero =>
    intro W hW
    refine ⟨∅, by simp, ?_⟩
    intro v hv _
    have : Module.finrank ℚ W = 0 := Nat.le_zero.mp hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp this
    rw [hbot] at hv
    simpa using hv
  | succ r ih =>
    intro W hW
    by_cases hbot : W = ⊥
    · refine ⟨∅, by simp, ?_⟩
      intro v hv _
      rw [hbot] at hv
      simpa using hv
    · -- find a vector of `W` with a nonzero coordinate
      have hne : ∃ v ∈ W, v ≠ 0 := by
        by_contra hcon
        apply hbot
        rw [eq_bot_iff]
        intro v hv
        by_contra hv0
        exact hcon ⟨v, hv, hv0⟩
      obtain ⟨v, hvW, hv0⟩ := hne
      have hcoord : ∃ j : ι, v j ≠ 0 := by
        by_contra hcon
        apply hv0
        funext j
        exact not_not.mp (by
          by_contra h
          exact hcon ⟨j, h⟩)
      obtain ⟨j, hj⟩ := hcoord
      -- the smaller subspace
      let W' : Submodule ℚ (ι → ℚ) := W ⊓ LinearMap.ker (coord j)
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hmem : v ∈ W' := by rw [heq]; exact hvW
        have hvj : v j = 0 := by
          have h' := hmem
          simp only [W', Submodule.mem_inf, LinearMap.mem_ker, coord_apply] at h'
          exact h'.2
        exact hj hvj
      have hfin : Module.finrank ℚ W' < Module.finrank ℚ W :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hle : Module.finrank ℚ W' ≤ r := by omega
      obtain ⟨J', hJ'card, hJ'⟩ := ih W' hle
      refine ⟨insert j J', ?_, ?_⟩
      · calc (insert j J').card ≤ J'.card + 1 := Finset.card_insert_le _ _
          _ ≤ r + 1 := by omega
      · intro w hwW hvan
        apply hJ' w ?_ ?_
        · refine ⟨hwW, ?_⟩
          show coord j w = 0
          rw [coord_apply]
          exact hvan j (Finset.mem_insert_self j J')
        · intro k hk
          exact hvan k (Finset.mem_insert_of_mem hk)

/-- **At most `2^r` zero-one vectors in a subspace of dimension `≤ r`.**  Sharp: the coordinate-equality family attains it. -/
public theorem card_zero_one_le (W : Submodule ℚ (ι → ℚ)) (r : ℕ) (hW : Module.finrank ℚ W ≤ r)
    (S : Finset (ι → ℚ)) (hS : ∀ v ∈ S, v ∈ W)
    (h01 : ∀ v ∈ S, ∀ i, v i = 0 ∨ v i = 1) : S.card ≤ 2 ^ r := by
  classical
  obtain ⟨J, hJcard, hJ⟩ := exists_coord_inj r W hW
  -- a zero-one vector is determined by the set of coordinates of `J` where it equals `1`
  have hinj : Function.Injective (fun v : {v // v ∈ S} => J.filter (fun j => v.1 j = 1)) := by
    intro u v huv
    have huw : u.1 - v.1 ∈ W := W.sub_mem (hS u.1 u.2) (hS v.1 v.2)
    have hvan : ∀ j ∈ J, (u.1 - v.1) j = 0 := by
      intro j hj
      have hmem : (j ∈ J.filter (fun j => u.1 j = 1)) = (j ∈ J.filter (fun j => v.1 j = 1)) :=
        congrArg (fun t : Finset ι => j ∈ t) huv
      simp only [Finset.mem_filter, hj, true_and] at hmem
      have hiff : u.1 j = 1 ↔ v.1 j = 1 := Iff.of_eq hmem
      show u.1 j - v.1 j = 0
      rcases h01 u.1 u.2 j with hu | hu <;> rcases h01 v.1 v.2 j with hv | hv
      · rw [hu, hv]; simp
      · rw [hu] at hiff; rw [hv] at hiff; simp at hiff
      · rw [hu] at hiff; rw [hv] at hiff; simp at hiff
      · rw [hu, hv]; simp
    have hzero : u.1 - v.1 = 0 := hJ _ huw hvan
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsub : ∀ v : {v // v ∈ S}, J.filter (fun j => v.1 j = 1) ∈ J.powerset := by
    intro v
    simp only [Finset.mem_powerset]
    exact Finset.filter_subset _ _
  have himg : (Finset.univ.image (fun v : {v // v ∈ S} => J.filter (fun j => v.1 j = 1))).card
      ≤ J.powerset.card := by
    apply Finset.card_le_card
    intro t ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨v, rfl⟩ := ht
    exact hsub v
  have hcard : Fintype.card {v // v ∈ S}
      = (Finset.univ.image (fun v : {v // v ∈ S} => J.filter (fun j => v.1 j = 1))).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  calc S.card = Fintype.card {v // v ∈ S} := (Fintype.card_coe S).symm
    _ = _ := hcard
    _ ≤ J.powerset.card := himg
    _ = 2 ^ J.card := Finset.card_powerset J
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hJcard

end Von
