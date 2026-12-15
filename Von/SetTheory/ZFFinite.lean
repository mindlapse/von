/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.HF
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

@[expose] public section

/-!
# Finiteness for material sets

Mathlib has no finiteness API for `ZFSet`: `ZFSet.card` is the cardinal `#(Shrink x)` and is not
bridged to `Set.Finite` of the carrier, and there is no finiteness lemma for `ZFSet.powerset`.  This
file supplies the minimum needed to identify the hereditarily finite sets with the finite levels of
`ZFSet.vonNeumann`.

The predicate is the honest one: `x` is finite when its class of elements is a finite set.

## Main definitions

* `ZFSet.IsFinite x` — the elements of `x` form a finite set.

## Main results

* `ZFSet.isFinite_ofFinset` — material sets built from a finset are finite.
* `ZFSet.HF.isFinite` — hereditarily finite sets are finite (immediate from the witness).
* `ZFSet.IsFinite.eq_ofFinset_filter` — a subset of a finite set is a material set built from a
  finset, which is what makes the powerset finite.
* `ZFSet.IsFinite.powerset` — the powerset of a finite set is finite.
-/

universe u

namespace ZFSet

open Classical

variable {x y : ZFSet.{u}}

/-- A material set is finite when its class of elements is a finite set. -/
public def IsFinite (x : ZFSet.{u}) : Prop := Set.Finite {y : ZFSet.{u} | y ∈ x}

/-- The elements of a hereditarily finite set form a finite set. -/
public theorem HF.isFinite (h : HF x) : x.IsFinite := by
  refine ((Classical.choose h).finite_toSet).subset ?_
  intro y hy
  exact HF.mem_choose (h := h) hy

/-- A material set built from a finset is finite. -/
public theorem isFinite_ofFinset (s : Finset ZFSet.{u}) : (ofFinset s).IsFinite := by
  have h : {y : ZFSet.{u} | y ∈ ofFinset s} = (↑s : Set ZFSet.{u}) := by
    ext y
    simp [mem_ofFinset]
  rw [IsFinite, h]
  exact s.finite_toSet

public theorem isFinite_empty : (∅ : ZFSet.{u}).IsFinite := by
  have h : {y : ZFSet.{u} | y ∈ (∅ : ZFSet.{u})} = (∅ : Set ZFSet.{u}) := by
    ext y
    simp
  rw [IsFinite, h]
  exact Set.finite_empty

/-- A finite material set is the material set of a finset. -/
public theorem IsFinite.exists_finset (h : x.IsFinite) :
    ∃ s : Finset ZFSet.{u}, ∀ y, y ∈ x ↔ y ∈ s :=
  ⟨h.toFinset, fun _ => (h.mem_toFinset).symm⟩

/-- **Subsets of a finite set are coded by finsets.**  This is the lemma that makes the powerset
finite: a subset `b ⊆ x` is exactly the material set of the elements of `x` that it contains. -/
public theorem IsFinite.eq_ofFinset_filter (h : x.IsFinite) {b : ZFSet.{u}} (hb : b ⊆ x) :
    b = ofFinset (h.toFinset.filter (fun z => z ∈ b)) := by
  classical
  apply ZFSet.ext
  intro z
  rw [mem_ofFinset, Finset.mem_filter, h.mem_toFinset]
  exact ⟨fun hz => ⟨hb hz, hz⟩, fun hz => hz.2⟩

/-- **The powerset of a finite set is finite.** -/
public theorem IsFinite.powerset (h : x.IsFinite) : x.powerset.IsFinite := by
  classical
  have key : {b : ZFSet.{u} | b ⊆ x}
      = Set.range (fun t : {t : Finset ZFSet.{u} // t ⊆ h.toFinset} => ofFinset t.1) := by
    ext b
    constructor
    · intro hb
      exact ⟨⟨h.toFinset.filter (fun z => z ∈ b), Finset.filter_subset _ _⟩,
        (h.eq_ofFinset_filter hb).symm⟩
    · rintro ⟨t, rfl⟩ z hz
      rw [mem_ofFinset] at hz
      exact h.mem_toFinset.mp (t.2 hz)
  rw [IsFinite]
  have hset : {y : ZFSet.{u} | y ∈ x.powerset} = {b : ZFSet.{u} | b ⊆ x} := by
    ext b
    simp [mem_powerset]
  rw [hset, key]
  refine (h.toFinset.powerset.finite_toSet.image ofFinset).subset ?_
  rintro _ ⟨t, rfl⟩
  exact Set.mem_image_of_mem _ (Finset.mem_powerset.mpr t.2)


/-! ### The finite von Neumann levels -/

/-- **`V_ n` is finite for `n : ℕ`.**  Induction, using `V_ (n+1) = 𝒫 (V_ n)` and finiteness of the
powerset — the lemma Mathlib does not have. -/
public theorem finite_vonNeumann_nat : ∀ n : ℕ, (vonNeumann (n : Ordinal.{u})).IsFinite
  | 0 => by
    have h : ((0 : ℕ) : Ordinal.{u}) = 0 := Nat.cast_zero
    rw [h, vonNeumann_zero]
    exact isFinite_empty
  | n + 1 => by
    have h : ((n + 1 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 1 := by
      rw [Nat.cast_succ]
    rw [h, vonNeumann_add_one]
    exact (finite_vonNeumann_nat n).powerset

/-- **A set of rank below `ω` is hereditarily finite.**  The witness is `V_ (n+1)` where `rank x = n`:
it is finite, transitive, and contains `x`. -/
public theorem HF.of_rank_lt_omega {x : ZFSet.{u}} (h : rank x < Ordinal.omega0.{u}) : HF x := by
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp h
  have hfin : (vonNeumann ((n + 1 : ℕ) : Ordinal.{u})).IsFinite := finite_vonNeumann_nat (n + 1)
  obtain ⟨s, hs⟩ := hfin.exists_finset
  refine ⟨s, ?_, ?_⟩
  · rw [← hs, mem_vonNeumann, hn]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
  · intro a ha b hb
    rw [← hs] at ha ⊢
    exact isTransitive_vonNeumann _ a ha hb

/-- **The hereditarily finite sets are exactly the sets of rank below `ω`.** -/
public theorem hf_iff_rank_lt_omega {x : ZFSet.{u}} : HF x ↔ rank x < Ordinal.omega0.{u} :=
  ⟨HF.rank_lt_omega, HF.of_rank_lt_omega⟩

/-- **The hereditarily finite sets are exactly the elements of some finite von Neumann level.** -/
public theorem hf_iff_exists_mem_vonNeumann {x : ZFSet.{u}} :
    HF x ↔ ∃ n : ℕ, x ∈ vonNeumann (n : Ordinal.{u}) := by
  rw [hf_iff_rank_lt_omega, Ordinal.lt_omega0]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, mem_vonNeumann.mpr (by rw [hn]; exact Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩
  · rintro ⟨n, hn⟩
    exact Ordinal.lt_omega0.mp (lt_trans (mem_vonNeumann.mp hn) (Ordinal.natCast_lt_omega0 n))

end ZFSet
