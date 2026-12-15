/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Mathlib.SetTheory.ZFC.Rank
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

@[expose] public section

/-!
# Hereditarily finite sets

Mathlib's `ZFSet` is a model of ZFC built from `PSet`.  This file introduces the class of
*hereditarily finite* sets: the material-set counterpart of "a finite set all of whose elements
are finite, whose elements are finite, ...".

The definition is deliberately not recursive.  A set is hereditarily finite when it belongs to a
finite set that is closed under taking elements.  This is exactly the right shape for the
representation bridges of the Von programme:

* the witnessing finite set is precisely a vertex set for the *membership graph* of the set, and
* closure under elements is precisely the condition that this vertex set is closed under
  incoming edges of the membership relation.

Because the definition is a plain existential statement about finsets, all closure properties
below are proved by explicit finset bookkeeping rather than by well-founded recursion.

## Main definitions

* `ZFSet.HF : ZFSet → Prop` — the class of hereditarily finite sets.
* `ZFSet.elems x h` — the finset of elements of a hereditarily finite set.
* `ZFSet.ofFinset s` — the material set whose elements are the members of a finset.
* `ZFSet.nat n` — the von Neumann numeral `n`.

## Main results

* `ZFSet.HF` is closed under `insert`, `union`, `sep`, `sUnion`, `ofFinset`.
* `ZFSet.nat_injective`, `ZFSet.nat_mem_nat_iff : nat m ∈ nat n ↔ m < n`.
* `ZFSet.rank_nat : rank (nat n) = n`.
* `ZFSet.HF.rank_lt_omega` — hereditarily finite sets have natural-number rank.
-/

universe u

namespace ZFSet

noncomputable section

open Classical

variable {x y z : ZFSet.{u}}

/-! ### The class of hereditarily finite sets -/

/-- A set is *hereditarily finite* if it belongs to a finite set that is closed under taking
elements.  Equivalently, its transitive closure is finite. -/
public def HF (x : ZFSet.{u}) : Prop :=
  ∃ V : Finset ZFSet.{u}, x ∈ V ∧ ∀ a ∈ V, ∀ b ∈ a, b ∈ V

public theorem hf_iff : HF x ↔ ∃ V : Finset ZFSet.{u}, x ∈ V ∧ ∀ a ∈ V, ∀ b ∈ a, b ∈ V := Iff.rfl

@[simp]
public theorem hf_empty : HF (∅ : ZFSet.{u}) := by
  refine ⟨{∅}, by simp, ?_⟩
  intro a ha b hb
  rw [Finset.mem_singleton] at ha
  subst ha
  exact absurd hb (notMem_empty b)

public theorem HF.mem (h : HF x) {y : ZFSet.{u}} (hy : y ∈ x) : HF y := by
  obtain ⟨V, hxV, hcl⟩ := h
  exact ⟨V, hcl x hxV y hy, hcl⟩

public theorem HF.insert (hx : HF x) (hy : HF y) : HF (Insert.insert x y) := by
  obtain ⟨Vx, hxVx, hclx⟩ := hx
  obtain ⟨Vy, hyVy, hcly⟩ := hy
  refine ⟨Insert.insert (Insert.insert x y) (Vx ∪ Vy), by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rcases ZFSet.mem_insert_iff.mp hb with rfl | hb
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxVx)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hcly y hyVy b hb))
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hclx a ha b hb))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hcly a ha b hb))

@[simp]
public theorem hf_singleton (x : ZFSet.{u}) (h : HF x) : HF ({x} : ZFSet.{u}) := by
  have h' := h.insert hf_empty
  simpa using h'

public theorem HF.pair (hx : HF x) (hy : HF y) : HF ({x, y} : ZFSet.{u}) := by
  have h1 : ({x, y} : ZFSet.{u}) = Insert.insert x ({y} : ZFSet.{u}) := rfl
  rw [h1]
  exact hx.insert (hf_singleton y hy)

public theorem HF.union (hx : HF x) (hy : HF y) : HF (x ∪ y) := by
  obtain ⟨Vx, hxVx, hclx⟩ := hx
  obtain ⟨Vy, hyVy, hcly⟩ := hy
  refine ⟨Insert.insert (x ∪ y) (Vx ∪ Vy), by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rcases ZFSet.mem_union.mp hb with hb | hb
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hclx x hxVx b hb))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hcly y hyVy b hb))
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hclx a ha b hb))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hcly a ha b hb))

public theorem HF.sUnion {x : ZFSet.{u}} (h : HF x) : HF (ZFSet.sUnion x) := by
  obtain ⟨V, hxV, hcl⟩ := h
  refine ⟨Insert.insert (ZFSet.sUnion x) V, by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · obtain ⟨c, hcx, hbc⟩ := ZFSet.mem_sUnion.mp hb
    exact Finset.mem_insert_of_mem (hcl c (hcl x hxV c hcx) b hbc)
  · exact Finset.mem_insert_of_mem (hcl a ha b hb)

public theorem HF.sep (h : HF x) (p : ZFSet.{u} → Prop) : HF (x.sep p) := by
  obtain ⟨V, hxV, hcl⟩ := h
  refine ⟨Insert.insert (x.sep p) V, by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Finset.mem_insert_of_mem (hcl x hxV b (ZFSet.mem_sep.mp hb).1)
  · exact Finset.mem_insert_of_mem (hcl a ha b hb)

/-- Every element of a hereditarily finite set lies in every witness of its finiteness. -/
public theorem HF.mem_choose {h : HF x} {y : ZFSet.{u}} (hy : y ∈ x) : y ∈ Classical.choose h :=
  (Classical.choose_spec h).2 x (Classical.choose_spec h).1 y hy

/-- The finset of elements of a hereditarily finite set. -/
public def elems (x : ZFSet.{u}) (h : HF x) : Finset ZFSet.{u} :=
  (Classical.choose h).filter (fun y => y ∈ x)

public theorem mem_elems {h : HF x} {y : ZFSet.{u}} : y ∈ ZFSet.elems x h ↔ y ∈ x := by
  have hc := Classical.choose_spec h
  simp only [elems, Finset.mem_filter]
  exact ⟨fun hy => hy.2, fun hy => ⟨hc.2 x hc.1 y hy, hy⟩⟩

@[simp]
public theorem elems_empty : ZFSet.elems (∅ : ZFSet.{u}) hf_empty = ∅ := by
  ext y
  simp [mem_elems]

public theorem elems_proof_irrel {h : HF x} {h' : HF x} : ZFSet.elems x h = ZFSet.elems x h' := by
  ext y
  simp only [mem_elems]

public theorem elems_subset {h : HF x} {h' : HF y} (hxy : x ⊆ y) :
    ZFSet.elems x h ⊆ ZFSet.elems y h' := by
  intro z hz
  rw [mem_elems] at hz ⊢
  exact hxy hz

/-! ### Material sets from list and finsets -/

/-- The material set whose elements are the members of a list. -/
public def ofList : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | x :: xs => Insert.insert x (ofList xs)

@[simp]
public theorem ofList_nil : ofList ([] : List ZFSet.{u}) = ∅ := rfl

@[simp]
public theorem ofList_cons (x : ZFSet.{u}) (xs : List ZFSet.{u}) :
    ofList (x :: xs) = Insert.insert x (ofList xs) := rfl

public theorem mem_ofList {l : List ZFSet.{u}} {y : ZFSet.{u}} : y ∈ ofList l ↔ y ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ZFSet.mem_insert_iff, ih]

/-- The material set whose elements are the members of a finset. -/
public def ofFinset (s : Finset ZFSet.{u}) : ZFSet.{u} :=
  ofList s.toList

public theorem mem_ofFinset {s : Finset ZFSet.{u}} {y : ZFSet.{u}} : y ∈ ofFinset s ↔ y ∈ s := by
  rw [ofFinset, mem_ofList, Finset.mem_toList]

public theorem HF.ofFinset {s : Finset ZFSet.{u}} (hs : ∀ y ∈ s, HF y) : HF (ZFSet.ofFinset s) := by
  classical
  have H : ∀ y : ZFSet.{u}, ∃ W : Finset ZFSet.{u},
      y ∈ s → (y ∈ W ∧ ∀ a ∈ W, ∀ b ∈ a, b ∈ W) := by
    intro y
    by_cases hy : y ∈ s
    · obtain ⟨W, hyW, hcl⟩ := hs y hy
      exact ⟨W, fun _ => ⟨hyW, hcl⟩⟩
    · exact ⟨∅, fun hc => absurd hc hy⟩
  choose W hW using H
  have hWmem : ∀ y (hy : y ∈ s), y ∈ W y := fun y hy => (hW y hy).1
  have hWcl : ∀ y (hy : y ∈ s), ∀ a ∈ W y, ∀ b ∈ a, b ∈ W y := fun y hy => (hW y hy).2
  refine ⟨Insert.insert (ZFSet.ofFinset s) (s ∪ s.biUnion W), by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rw [ZFSet.mem_ofFinset] at hb
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hWcl a ha a (hWmem a ha) b hb⟩))
    · obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hWcl c hc a hac b hb⟩))

public theorem ofFinset_injective : Function.Injective (fun s : Finset ZFSet.{u} => ofFinset s) := by
  intro s t hst
  change ofFinset s = ofFinset t at hst
  ext y
  rw [← mem_ofFinset, hst, mem_ofFinset]

/-! ### Powerset -/

/-- A subset of `x` is the material set of the elements of `x` that it contains. -/
public theorem eq_ofFinset_filter {h : HF x} {b : ZFSet.{u}} (hb : b ⊆ x) :
    b = ofFinset ((elems x h).filter (fun y => y ∈ b)) := by
  apply ZFSet.ext
  intro y
  rw [mem_ofFinset, Finset.mem_filter, mem_elems]
  exact ⟨fun hy => ⟨hb hy, hy⟩, fun hy => hy.2⟩

/-- The finset of all subsets of `x`, as material sets. -/
public def subsets (x : ZFSet.{u}) (h : HF x) : Finset ZFSet.{u} :=
  (elems x h).powerset.image ofFinset

public theorem mem_subsets {h : HF x} {b : ZFSet.{u}} : b ∈ subsets x h ↔ b ⊆ x := by
  constructor
  · intro hb
    rw [subsets, Finset.mem_image] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    intro y hy
    rw [mem_ofFinset] at hy
    exact mem_elems.mp (Finset.mem_powerset.mp hs hy)
  · intro hb
    refine Finset.mem_image.mpr ⟨(elems x h).filter (fun y => y ∈ b), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      exact Finset.filter_subset _ _
    · exact (eq_ofFinset_filter hb).symm

/-- Elements of subsets of `x` are elements of `x`. -/
public theorem mem_of_mem_subsets {h : HF x} {a b : ZFSet.{u}} (ha : a ∈ subsets x h) (hb : b ∈ a) :
    b ∈ x := by
  rw [subsets, Finset.mem_image] at ha
  obtain ⟨s, hs, hsa⟩ := ha
  rw [← hsa, mem_ofFinset] at hb
  have hbe : b ∈ elems x h := Finset.mem_powerset.mp hs hb
  exact mem_elems.mp hbe

/-- **The power set of a hereditarily finite set is hereditarily finite.**  The witness is the old
witness together with the power set itself and the set of all subsets of `x`. -/
public theorem HF.powerset (h : HF x) : HF x.powerset := by
  have hxV : x ∈ Classical.choose h := (Classical.choose_spec h).1
  have hcl : ∀ a ∈ Classical.choose h, ∀ b ∈ a, b ∈ Classical.choose h :=
    (Classical.choose_spec h).2
  refine ⟨Insert.insert x.powerset (Classical.choose h ∪ subsets x h), by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (mem_subsets.mpr (ZFSet.mem_powerset.mp hb)))
  · rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hcl a ha b hb))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (hcl x hxV b (mem_of_mem_subsets ha hb)))

/-- The finset of elements of the power set is the finset of subsets, so its cardinality is `2 ^ n`. -/
public theorem card_elems_powerset (h : HF x) :
    (elems x.powerset h.powerset).card = 2 ^ (elems x h).card := by
  have heq : elems x.powerset h.powerset = subsets x h := by
    ext b
    rw [mem_elems, mem_subsets, ZFSet.mem_powerset]
  rw [heq, subsets, Finset.card_image_of_injective _ ofFinset_injective, Finset.card_powerset]

/-! ### von Neumann numerals -/

/-- The von Neumann numeral of a natural number, as a material set:
`nat 0 = ∅` and `nat (n+1) = nat n ∪ {nat n}`. -/
public def nat : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => Insert.insert (nat n) (nat n)

@[simp]
public theorem nat_zero : nat 0 = (∅ : ZFSet.{u}) := rfl

@[simp]
public theorem nat_succ (n : ℕ) : nat (n + 1) = Insert.insert (nat n) (nat n) := rfl

@[simp]
public theorem rank_nat (n : ℕ) : rank (nat n) = (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nat_succ, ZFSet.rank_insert, ih, Nat.cast_add_one]
    exact max_eq_left (Order.le_succ _)

public theorem nat_injective : Function.Injective (fun n : ℕ => (nat n : ZFSet.{u})) := by
  intro m n h
  have hr : rank (nat m) = rank (nat n) := congrArg rank h
  simp only [rank_nat] at hr
  exact Nat.cast_injective hr

public theorem nat_eq_nat_iff {m n : ℕ} : (nat m : ZFSet.{u}) = nat n ↔ m = n :=
  ⟨fun h => nat_injective h, fun h => by rw [h]⟩

/-- Every element of a numeral is a numeral. -/
public theorem exists_eq_nat_of_mem_nat {y : ZFSet.{u}} {n : ℕ} (hy : y ∈ nat n) : ∃ m, y = nat m := by
  induction n with
  | zero => exact absurd hy (notMem_empty y)
  | succ n ih =>
    rw [nat_succ] at hy
    rcases ZFSet.mem_insert_iff.mp hy with h | h
    · exact ⟨n, h⟩
    · exact ih h

public theorem nat_mem_nat_iff (m n : ℕ) : nat m ∈ nat n ↔ m < n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nat_succ, ZFSet.mem_insert_iff, ih, nat_eq_nat_iff]
    omega

public theorem nat_isTransitive (n : ℕ) : (nat n).IsTransitive := by
  intro y hy z hz
  obtain ⟨k, rfl⟩ := exists_eq_nat_of_mem_nat hy
  obtain ⟨j, rfl⟩ := exists_eq_nat_of_mem_nat hz
  rw [nat_mem_nat_iff] at *
  omega

public theorem nat_subset_of_le {m n : ℕ} (h : m ≤ n) : nat m ⊆ nat n := by
  intro z hz
  obtain ⟨j, rfl⟩ := exists_eq_nat_of_mem_nat hz
  rw [nat_mem_nat_iff] at *
  omega

@[simp]
public theorem hf_nat (n : ℕ) : HF (nat n) := by
  refine ⟨(Finset.range (n + 1)).image nat, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
  · intro a ha b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hk
    obtain ⟨j, rfl⟩ := exists_eq_nat_of_mem_nat hb
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by
      rw [nat_mem_nat_iff] at hb; omega), rfl⟩

/-! ### Rank of hereditarily finite sets -/

/-- Hereditarily finite sets have rank at most a natural number. -/
public theorem HF.exists_rank_le_nat (h : HF x) : ∃ n : ℕ, rank x ≤ (n : Ordinal.{u}) := by
  revert h
  refine ZFSet.inductionOn x ?_
  intro x ih h
  have H : ∀ y : ZFSet.{u}, ∃ n : ℕ, y ∈ x → rank y ≤ (n : Ordinal.{u}) := by
    intro y
    by_cases hy : y ∈ x
    · obtain ⟨n, hn⟩ := ih y hy (h.mem hy)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hc => absurd hc hy⟩
  choose f hf using H
  refine ⟨(ZFSet.elems x h).sup f + 1, ?_⟩
  rw [rank_le_iff]
  intro y hy
  have hys : y ∈ ZFSet.elems x h := (mem_elems (x := x) (h := h)).mpr hy
  refine (hf y hy).trans_lt ?_
  exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := f) hys)

public theorem HF.rank_lt_omega (h : HF x) : rank x < Ordinal.omega0.{u} := by
  obtain ⟨n, hn⟩ := h.exists_rank_le_nat
  exact hn.trans_lt (Ordinal.natCast_lt_omega0 n)

/-! ### Rank as the length of the longest membership chain -/

/-- `MemChain x n` holds when there is a membership chain `x ∋ x₁ ∋ ⋯ ∋ xₙ` of length `n`
starting at `x`.  This is the set-theoretic counterpart of "there is a path of length `n` from the
root" in the membership graph of `x`. -/
public def MemChain (x : ZFSet.{u}) : ℕ → Prop
  | 0 => True
  | n + 1 => ∃ y ∈ x, MemChain y n

@[simp]
public theorem memChain_zero (x : ZFSet.{u}) : MemChain x 0 := trivial

public theorem memChain_succ {x : ZFSet.{u}} {n : ℕ} :
    MemChain x (n + 1) ↔ ∃ y ∈ x, MemChain y n := Iff.rfl

/-- Membership chains truncate: a chain of length `k` contains one of every shorter length. -/
public theorem MemChain.mono {x : ZFSet.{u}} : ∀ {k m : ℕ}, MemChain x k → m ≤ k → MemChain x m
  | 0, m, _, hm => by
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    trivial
  | k + 1, m, hc, hm => by
    obtain ⟨y, hy, hyk⟩ := hc
    cases m with
    | zero => trivial
    | succ m' => exact ⟨y, hy, MemChain.mono hyk (by omega)⟩

/-- **Rank is the length of the longest membership chain.**  A set admits a membership chain of
length `n` exactly when `n` is at most its rank. -/
public theorem memChain_iff (x : ZFSet.{u}) (n : ℕ) : MemChain x n ↔ (n : Ordinal.{u}) ≤ rank x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    constructor
    · rintro ⟨y, hy, hychain⟩
      have h1 : (n : Ordinal.{u}) ≤ rank y := (ih y).mp hychain
      have h2 : rank y < rank x := rank_lt_of_mem hy
      have h3 : (n : Ordinal.{u}) < rank x := h1.trans_lt h2
      have h4 : Order.succ (n : Ordinal.{u}) ≤ rank x := Order.succ_le_iff.mpr h3
      rw [Nat.cast_add_one, ← Order.succ_eq_add_one]
      exact h4
    · intro hle
      have h2 : Order.succ (n : Ordinal.{u}) ≤ rank x := by
        rw [Nat.cast_add_one, ← Order.succ_eq_add_one] at hle
        exact hle
      have hlt : (n : Ordinal.{u}) < rank x := Order.succ_le_iff.mp h2
      obtain ⟨y, hy, hny⟩ := lt_rank_iff.mp hlt
      exact ⟨y, hy, (ih y).mpr hny⟩

end


/-- Hereditarily finite sets are closed under the Kuratowski ordered pair. -/
public theorem HF.pairKura {x y : ZFSet} (hx : HF x) (hy : HF y) : HF (ZFSet.pair x y) :=
  HF.pair (hf_singleton x hx) (HF.pair hx hy)

/-- Hereditarily finite sets are closed under the Cartesian product. -/
public theorem HF.prod {S T : ZFSet} (hS : HF S) (hT : HF T) : HF (ZFSet.prod S T) :=
  HF.sep (HF.powerset (HF.powerset (HF.union hS hT)))
    (fun z => ∃ a ∈ S, ∃ b ∈ T, z = ZFSet.pair a b ∧ True)


/-- Hereditarily finite sets are closed under the function space. -/
public theorem HF.funs {S T : ZFSet} (hS : HF S) (hT : HF T) : HF (ZFSet.funs S T) :=
  HF.sep (HF.powerset (HF.prod hS hT)) _

end ZFSet
