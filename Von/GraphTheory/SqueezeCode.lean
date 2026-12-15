/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.EdgeCountTransport

set_option autoImplicit false

/-!
# The squeeze, in the code layer — and what the transport buys

`VON-P-010`'s upper bound `2·E ≤ width·(width−1)` needed four attempts on the set side (`VON-C-000102`, `-000103`, `§F26`), all of
which died on *dependent* `Finset` plumbing — `Subtype`/`attach` coercions over `{v // v ∈ tc x}` — and the fix was to totalise the
cardinality (`setCard`).  This module proves the same bound in the code layer, where there are no dependent types at all: the closure
is a `Finset ℕ`, children are `Finset ℕ`, and the only set-theoretic input is `kid_lt` (a child's code is smaller).

It is also the honest test of whether the transport pays for itself (task `F152a`).  The answer, recorded rather than claimed:
the *argument* is the same three-way count, but its formalisation is shorter here because the object is a `Finset ℕ` — the set-side
difficulty was representational, not mathematical, exactly as `§F17` concluded.
-/

@[expose] public section

namespace Von

/-- **The sharp upper bound in the code layer**: `2·edgeSum t ≤ n·(n−1)` where `n = |closure t|`.

Three pairwise-disjoint subsets of `closure t × closure t`: the membership pairs, their transposes, and the diagonal.  Disjointness is
`kid_lt` (`u ∈ kids v → u < v`), which is also why no rank argument is needed. -/
public theorem two_mul_edgeSum_le (t : ℕ) :
    2 * edgeSum t ≤ (closure t).card * ((closure t).card - 1) := by
  classical
  set A := closure t with hA
  -- the edge count is the cardinality of the membership-pair set
  have hAcl : ∀ v ∈ A, kids v ⊆ A := by
    intro v hv
    rw [hA] at hv ⊢
    exact kids_subset_closure hv
  have hPcard : ((A.product A).filter (fun p => p.2 ∈ kids p.1)).card = edgeSum t := by
    rw [edgeSum, hA, ← Finset.sum_card_filter_eq_card_filter_product (s := A) (r := fun v u => u ∈ kids v)]
    refine Finset.sum_congr rfl ?_
    intro v hv
    rw [Finset.filter_congr_decidable]
    congr 1
    exact Finset.ext fun u => ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hAcl v hv h, h⟩⟩
  set P : Finset (ℕ × ℕ) := (A.product A).filter (fun p => p.2 ∈ kids p.1) with hP
  set T : Finset (ℕ × ℕ) := P.image Prod.swap with hT
  set D : Finset (ℕ × ℕ) := A.image (fun a => (a, a)) with hD
  have hTcard : T.card = P.card := Finset.card_image_of_injOn (fun a _ b _ hab => by
    have := congrArg Prod.swap hab
    simpa [Prod.swap_swap] using this)
  have hDcard : D.card = A.card :=
    Finset.card_image_of_injOn (fun a _ b _ hab => by simpa using congrArg Prod.fst hab)
  have hPsub : P ⊆ A.product A := Finset.filter_subset _ _
  have hTsub : T ⊆ A.product A := by
    intro p hp
    rw [hT, Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hPsub hq)
    exact Finset.mem_product.mpr ⟨h2, h1⟩
  have hDsub : D ⊆ A.product A := by
    intro p hp
    rw [hD, Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨ha, ha⟩
  -- disjointness, all three by `kid_lt`
  have hPD : Disjoint P D := by
    rw [Finset.disjoint_left]
    intro p hp hpd
    obtain ⟨a, -, hpa⟩ := Finset.mem_image.mp (hD ▸ hpd)
    have h1 : p.2 ∈ kids p.1 := (Finset.mem_filter.mp hp).2
    have h1' : a ∈ kids a := by rw [← hpa] at h1; exact h1
    exact absurd (kid_lt h1') (lt_irrefl _)
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro p hp hpt
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hT ▸ hpt)
    have h1 : p.2 ∈ kids p.1 := (Finset.mem_filter.mp hp).2
    have h2 : q.2 ∈ kids q.1 := (Finset.mem_filter.mp hq).2
    have h1' : q.1 ∈ kids q.2 := by rw [hqp.symm] at h1; exact h1
    exact absurd (kid_lt h1') (not_lt.mpr (le_of_lt (kid_lt h2)))
  have hTD : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro p hp hpd
    obtain ⟨a, -, hpa⟩ := Finset.mem_image.mp (hD ▸ hpd)
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hT ▸ hp)
    have h2 : q.2 ∈ kids q.1 := (Finset.mem_filter.mp hq).2
    have hs : (a, a) = Prod.swap q := hpa.trans hqp.symm
    have hfst : a = q.2 := congrArg Prod.fst hs
    have hsnd : a = q.1 := congrArg Prod.snd hs
    have heq : q.2 = q.1 := hfst.symm.trans hsnd
    rw [heq] at h2
    exact absurd (kid_lt h2) (lt_irrefl _)
  -- the count
  have hdisj1 : Disjoint (P ∪ T) D := Finset.disjoint_union_left.mpr ⟨hPD, hTD⟩
  have hunion_sub : (P ∪ T) ∪ D ⊆ A.product A :=
    Finset.union_subset (Finset.union_subset hPsub hTsub) hDsub
  have hcardunion : ((P ∪ T) ∪ D).card = P.card + T.card + D.card := by
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hPT]
  have hbound : P.card + T.card + D.card ≤ A.card * A.card := by
    have hprod : (A.product A).card = A.card * A.card := Finset.card_product _ _
    rw [← hprod, ← hcardunion]
    exact Finset.card_le_card hunion_sub
  rw [hPcard, hTcard, hDcard] at hbound
  have hV : 1 ≤ A.card := by
    rw [hA]
    exact Finset.card_pos.mpr ⟨t, mem_closure_iff.mpr (Subtree.self t)⟩
  have h2 : 2 * edgeSum t + A.card ≤ A.card * A.card := by omega
  have h3 : 2 * edgeSum t ≤ A.card * A.card - A.card := Nat.le_sub_of_add_le h2
  have h4 : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [h4]
  exact h3

/-- The lower bound in the code layer, for completeness of the squeeze: `|closure t| − 1 ≤ edgeSum t`.  This one *already existed*
(`Von.edge_ge_card_sub_one`) — the transport did not have to produce it. -/
public theorem card_sub_one_le_edgeSum (t : ℕ) : (closure t).card - 1 ≤ edgeSum t :=
  edge_ge_card_sub_one t

end Von
