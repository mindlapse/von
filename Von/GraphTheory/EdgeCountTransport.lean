/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.CodeSetBridge

set_option autoImplicit false

/-!
# The quantitative transport: `edgeSum` of a code is the edge count of its set

`VON-C-000374` proved that the children of a code are the codes of the members (`kids_enc`).  This module transports the *count*,
which is the composition `Documentation/Bridges.md` listed as missing: the subtree closure of `enc x` is the image of the transitive
closure of `x`, so

    edgeSum (enc x hx) = ZFSet.edgeCount x hx

— the code layer's edge count and the set layer's edge count are the same function read through the encoding.  With `VON-C-000370`
and `-000371` this makes the counting programme (`§F147`–`§F150`) a statement about one object in two representations, and it turns
`VON-P-010`'s ladder into a theorem about `ZFSet`, not a parallel development.

The proof strategy avoids dependent induction: strong recursion on the *number* `enc x`, using `subtree_cases`, so every recursive
step is at a strictly smaller code (`kid_lt`).  The dependent `HF` argument is confined to `closure_enc_eq_image`; after that the
statement is a `Finset` identity.
-/

@[expose] public section

namespace Von

universe u
variable {x : ZFSet.{u}}

/-- **Auxiliary form of `exists_enc_of_subtree`, by strong recursion on the code.** -/
public theorem exists_enc_of_subtree_aux : ∀ (t : ℕ) (x : ZFSet.{u}) (hx : ZFSet.HF x),
    enc x hx = t → ∀ a : ℕ, Subtree a t →
      ∃ (y : ZFSet.{u}) (hy : ZFSet.HF y), enc y hy = a ∧ y ∈ ZFSet.tc x hx := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
      intro x hx hxt a hsub
      rcases subtree_cases hsub with rfl | ⟨c, hc, hsubc⟩
      · exact ⟨x, hx, hxt, ZFSet.self_mem_tc hx⟩
      · have hc' : c ∈ kids (enc x hx) := by rw [hxt]; exact hc
        have hclt : c < t := by rw [← hxt]; exact kid_lt hc'
        rw [kids_enc hx] at hc'
        obtain ⟨z, hz, hzz, hzc⟩ := mem_codes.mp hc'
        obtain ⟨y, hy, hye, hytc⟩ := ih c hclt z hzz hzc a hsubc
        exact ⟨y, hy, hye, ZFSet.mem_tc.mpr
          (ZFSet.Reach.trans (ZFSet.Reach.of_mem hz) (ZFSet.mem_tc.mp hytc))⟩

/-- **Every subtree of `enc x` is the code of a set reachable from `x`.** -/
public theorem exists_enc_of_subtree {a : ℕ} {x : ZFSet.{u}} (hx : ZFSet.HF x)
    (h : Subtree a (enc x hx)) :
    ∃ (y : ZFSet.{u}) (hy : ZFSet.HF y), enc y hy = a ∧ y ∈ ZFSet.tc x hx :=
  exists_enc_of_subtree_aux (enc x hx) x hx rfl a h

/-- **The transitive closure of `x` is the subtree closure of `enc x`**: `Subtree (enc y) (enc x) ↔ Reach x y`. -/
public theorem subtree_enc_iff {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y) :
    Subtree (enc y hy) (enc x hx) ↔ ZFSet.Reach x y := by
  constructor
  · intro h
    obtain ⟨y', hy', hy'e, hy'tc⟩ := exists_enc_of_subtree hx h
    have hyy' : y = y' := enc_injective hy hy' hy'e.symm
    rw [hyy']
    exact ZFSet.mem_tc.mp hy'tc
  · intro h
    revert hy
    induction h with
    | refl => intro hy; exact Subtree.self _
    | step hxy hz ih =>
        intro hy
        have ha := ZFSet.HF.of_mem_tc hx (ZFSet.mem_tc.mpr hxy)
        refine subtree_trans ?_ (ih ha)
        refine Subtree.kid ?_ (Subtree.self _)
        rw [kids_enc ha]
        exact mem_codes.mpr ⟨_, hz, hy, rfl⟩

/-- **The subtree closure of a code is the image of the transitive closure of its set.** -/
public theorem closure_enc_eq_image (hx : ZFSet.HF x) :
    closure (enc x hx)
      = (ZFSet.tc x hx).attach.image (fun v => enc v.1 (ZFSet.HF.of_mem_tc hx v.2)) := by
  ext c
  constructor
  · intro hc
    obtain ⟨y, hy, hye, hytc⟩ := exists_enc_of_subtree hx (mem_closure_iff.mp hc)
    exact Finset.mem_image.mpr ⟨⟨y, hytc⟩, Finset.mem_attach _ _,
      (enc_proof_irrel hy (ZFSet.HF.of_mem_tc hx hytc)).trans hye⟩
  · intro hc
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hc
    rw [← hv]
    exact mem_closure_iff.mpr ((subtree_enc_iff hx (ZFSet.HF.of_mem_tc hx v.2)).2
      (ZFSet.mem_tc.mp v.2))

/-- The codes of the members have the same cardinality as the members. -/
public theorem card_codes {x : ZFSet.{u}} (hx : ZFSet.HF x) :
    (codes hx).card = (ZFSet.elems x hx).card := by
  rw [codes, Finset.card_image_of_injOn]
  · rw [Finset.card_attach]
  · intro p _ q _ hpq
    have h1 : enc p.1 (hx.mem (ZFSet.mem_elems.mp p.2)) = enc q.1 (hx.mem (ZFSet.mem_elems.mp q.2)) := hpq
    have h2 : p.1 = q.1 := enc_injective _ _ h1
    exact Subtype.ext h2

/-- **The quantitative transport**: the code layer's edge count is the set layer's edge count read through the encoding. -/
public theorem edgeSum_enc (x : ZFSet.{u}) (hx : ZFSet.HF x) :
    edgeSum (enc x hx) = ZFSet.edgeCount x hx := by
  rw [ZFSet.edgeCount_eq_sum_setCard, edgeSum, closure_enc_eq_image hx]
  have hinj : ∀ p ∈ (ZFSet.tc x hx).attach, ∀ q ∈ (ZFSet.tc x hx).attach,
      enc p.1 (ZFSet.HF.of_mem_tc hx p.2) = enc q.1 (ZFSet.HF.of_mem_tc hx q.2) → p = q := by
    intro p _ q _ hpq
    exact Subtype.ext (enc_injective (ZFSet.HF.of_mem_tc hx p.2) (ZFSet.HF.of_mem_tc hx q.2) hpq)
  rw [Finset.sum_image hinj, ← Finset.sum_attach (f := ZFSet.setCard)]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [kids_enc, card_codes, ZFSet.setCard_eq (ZFSet.HF.of_mem_tc hx v.2)]

end Von
