/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license or agreed to in writing, software
distributed under the Apache License, Version 2.0.
Authors: neumann
-/
module

public import Von.SetTheory.TransitiveClosure
public import Von.GraphTheory.Digraph

set_option autoImplicit false

@[expose] public section

/-!
# The canonical membership graph

The witness of `ZFSet.HF x` is not canonical, so a graph built on it has witness-dependent
invariants: with the witness `{∅, {∅}, {{∅}}}` of `HF ∅`, the membership graph is a chain of length
two, although `∅` is the empty set.  This file builds the membership graph on the *transitive
closure* `ZFSet.tc x h`, which is canonical (`ZFSet.tc_congr`).

## Main definitions

* `Von.tcVerts x h` — the vertex type `{v // v ∈ tc x h}`.
* `Von.tcGraph x h` — membership restricted to the transitive closure.
* `Von.tcRoot x h` — the vertex `x`.

## Main results

* `Von.memChain_height` — the height of a vertex is realised by an actual membership chain.
* `Von.height_le_rank : (height v : Ordinal) ≤ rank v` — the graph height is bounded by set rank.
* `Von.tcGraph_sup_height_le` — consequently `max height ≤ k` whenever `rank x ≤ k`.
-/

universe u

namespace Von

open Classical

variable (x : ZFSet.{u}) (h : ZFSet.HF x)

/-- The vertex set of the canonical membership graph: the transitive closure of `x`. -/
abbrev tcVerts : Type (u + 1) := {v : ZFSet.{u} // v ∈ ZFSet.tc x h}

noncomputable instance : Fintype (tcVerts x h) := Finset.Subtype.fintype (ZFSet.tc x h)

/-- The membership graph on the transitive closure of `x`. -/
def tcGraph : tcVerts x h → tcVerts x h → Prop := fun a b => (a : ZFSet.{u}) ∈ (b : ZFSet.{u})

theorem tcGraph_wf : WellFounded (tcGraph x h) := ZFSet.mem_wf.onFun (f := Subtype.val)

/-- **Sums over `tcVerts` are sums over the closure.**  A sum indexed by the subtype of vertices equals the corresponding sum
over the finset `tc x h`. (This needs the Fintype instance on `tcVerts` to be `Finset.Subtype.fintype`; with a different
instance the two `Finset.univ`s are not syntactically equal and no rewriting lines up — see `VON-C-000140`.) -/
public theorem sum_tcVerts {M : Type*} [AddCommMonoid M] (f : ZFSet.{u} → M) :
    ∑ a : tcVerts x h, f (a : ZFSet.{u}) = ∑ v ∈ ZFSet.tc x h, f v := by
  rw [← Finset.sum_attach (s := ZFSet.tc x h)]
  rfl

/-- The root of the canonical membership graph. -/
def tcRoot : tcVerts x h := ⟨x, ZFSet.self_mem_tc h⟩

variable {x h}

/-- The height of a vertex is realised by an actual membership chain: height is a supremum over a
finite set of predecessors, hence attained (or zero at a leaf). -/
theorem memChain_height (v : tcVerts x h) :
    ZFSet.MemChain (v : ZFSet.{u}) (height (tcGraph_wf x h) v) := by
  induction v using WellFounded.induction (tcGraph_wf x h) with
  | h v ih =>
    rw [height_eq]
    by_cases hs : (preds (tcGraph x h) v).attach = ∅
    · rw [hs, Finset.sup_empty]
      exact ZFSet.memChain_zero _
    · obtain ⟨c, hc, hsup⟩ :=
        Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hs)
          (fun c : {c // c ∈ preds (tcGraph x h) v} => height (tcGraph_wf x h) c.1 + 1)
      rw [hsup]
      have hcv : tcGraph x h c.1 v := mem_preds.mp c.2
      exact ⟨c.1, hcv, ih c hcv⟩

/-- **The graph height is bounded by the set rank.** -/
theorem height_le_rank (v : tcVerts x h) :
    (height (tcGraph_wf x h) v : Ordinal.{u}) ≤ ZFSet.rank (v : ZFSet.{u}) :=
  (ZFSet.memChain_iff _ _).mp (memChain_height v)

/-- **`rank` is bounded by graph height** — the converse of `height_le_rank`, so rank and height agree exactly.
By well-founded induction along membership: every `y ∈ v` is a predecessor of `v`, so `height y < height v`,
and the induction hypothesis puts `rank y` below `height y`. -/
theorem rank_le_height (v : tcVerts x h) :
    ZFSet.rank (v : ZFSet.{u}) ≤ (height (tcGraph_wf x h) v : Ordinal.{u}) := by
  induction v using WellFounded.induction (tcGraph_wf x h) with
  | h v ih =>
    rw [ZFSet.rank_le_iff]
    intro y hy
    have hyv : y ∈ ZFSet.tc x h :=
      ZFSet.mem_tc.mpr ((ZFSet.mem_tc.mp v.2).trans (ZFSet.Reach.of_mem hy))
    have hpred : tcGraph x h ⟨y, hyv⟩ v := hy
    have h1 : ZFSet.rank y ≤ (height (tcGraph_wf x h) ⟨y, hyv⟩ : Ordinal.{u}) := ih ⟨y, hyv⟩ hpred
    have h2 : height (tcGraph_wf x h) ⟨y, hyv⟩ < height (tcGraph_wf x h) v := height_lt hpred
    exact lt_of_le_of_lt h1 (by exact_mod_cast h2)

/-- **Graph height equals set rank**, vertex by vertex: the Mostowski collapse transports rank *exactly* to
height, not merely as a bound. -/
theorem height_eq_rank (v : tcVerts x h) :
    (height (tcGraph_wf x h) v : Ordinal.{u}) = ZFSet.rank (v : ZFSet.{u}) :=
  le_antisymm (height_le_rank v) (rank_le_height v)

/-- **The root's height is the set's rank.** -/
theorem height_tcRoot (h : ZFSet.HF x) :
    (height (tcGraph_wf x h) (tcRoot (x := x) (h := h)) : Ordinal.{u}) = ZFSet.rank x :=
  height_eq_rank _

/-- The root's height, as a natural number: `rank x = k` forces the canonical graph's height to be `k`. -/
theorem height_tcRoot_eq {k : ℕ} (h : ZFSet.HF x) (hk : ZFSet.rank x = (k : Ordinal.{u})) :
    height (tcGraph_wf x h) (tcRoot (x := x) (h := h)) = k := by
  have h1 := height_tcRoot h
  rw [hk] at h1
  exact Nat.cast_injective h1

/-- **The maximum height of the canonical membership graph is at most `k`** whenever `rank x ≤ k`. -/
theorem sup_height_le {k : ℕ} (hk : ZFSet.rank x ≤ (k : Ordinal.{u})) :
    Finset.univ.sup (height (tcGraph_wf x h)) ≤ k := by
  refine Finset.sup_le fun v _ => ?_
  have h1 : (height (tcGraph_wf x h) v : Ordinal.{u}) ≤ ZFSet.rank (v : ZFSet.{u}) :=
    height_le_rank v
  have h2 : ZFSet.rank (v : ZFSet.{u}) ≤ ZFSet.rank x := ZFSet.rank_le_of_mem_tc h v.2
  exact Nat.cast_le.mp (h1.trans (h2.trans hk))

/-- **The graph's height is the set's rank**, graph-wide: the maximum vertex height over the canonical
membership graph of `x` is attained at the root and equals `rank x`.  This upgrades `sup_height_le` from a
bound to an equality and is the link that lets the counting theorem `|{rank < r}| = T r` speak about graphs
without quotienting by rooted isomorphism. -/
theorem sup_height_eq_tcRoot (h : ZFSet.HF x) :
    Finset.univ.sup (height (tcGraph_wf x h)) =
      height (tcGraph_wf x h) (tcRoot (x := x) (h := h)) := by
  refine le_antisymm ?_ (Finset.le_sup (f := height (tcGraph_wf x h)) (Finset.mem_univ _))
  refine Finset.sup_le fun v _ => ?_
  have h1 : (height (tcGraph_wf x h) v : Ordinal.{u}) = ZFSet.rank (v : ZFSet.{u}) := height_eq_rank v
  have h2 : ZFSet.rank (v : ZFSet.{u}) ≤ ZFSet.rank x := ZFSet.rank_le_of_mem_tc h v.2
  have h3 : (height (tcGraph_wf x h) (tcRoot (x := x) (h := h)) : Ordinal.{u}) = ZFSet.rank x :=
    height_tcRoot h
  exact Nat.cast_le.mp (by rw [h1, h3]; exact h2)

end Von
