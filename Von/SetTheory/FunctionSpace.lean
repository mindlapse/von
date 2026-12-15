module

public import Mathlib.Tactic
public import Von.SetTheory.Ackermann

set_option autoImplicit false

/-!
# The exponential row: `|T ^ S| = |T| ^ |S|`

`ZFSet.funs S T` (Mathlib) is the set of function graphs — subsets of `S × T` relating each `a ∈ S` to a
unique `b ∈ T` (`ZFSet.IsFunc`).  This file counts them, which gives the exponential law for cardinality:

    |elems (funs S T)| = |elems T| ^ |elems S|

and, with `Von.card_eq_bitIndices_length` identifying cardinality with the number of set bits of the code,

    popcount (A (funs S T)) = popcount (A T) ^ popcount (A S).

Together with `VON-C-000029` (product ↦ multiplication) this completes the correspondence between the
arithmetic operations `+`, `·`, `^` and the set-theoretic operations disjoint union, Cartesian product and
function space.  Note *which* invariant carries which: the Ackermann code is the additive one (exact on
disjoint union), cardinality the multiplicative and exponential one.

The substance is the equivalence `funsEquivFun` between function graphs and functions on the element sets:
a graph determines and is determined by the function it encodes, via `∃!`-extraction (`graphEval`) and
graph construction (`graphOf`), with the two round trips `graphOf_graphEval`, `graphEval_graphOf`.
-/

@[expose] public section

open ZFSet Classical

universe u

namespace Von

/-- The value a function graph assigns to an element. -/
noncomputable def graphEval {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (a : ↥(ZFSet.elems S hS)) : ↥(ZFSet.elems T hT) :=
  ⟨Classical.choose (hf.2 a.1 (ZFSet.mem_elems.mp a.2)),
    (by
      have hmem : ZFSet.pair a.1 (Classical.choose (hf.2 a.1 (ZFSet.mem_elems.mp a.2))) ∈ f :=
        (Classical.choose_spec (hf.2 a.1 (ZFSet.mem_elems.mp a.2))).1
      have hprod : ZFSet.pair a.1 (Classical.choose (hf.2 a.1 (ZFSet.mem_elems.mp a.2))) ∈
          ZFSet.prod S T := hf.1 hmem
      obtain ⟨a', -, b, hb, hab⟩ := ZFSet.mem_prod.mp hprod
      have h2 := (ZFSet.pair_inj.mp hab).2
      rw [h2]
      exact ZFSet.mem_elems.mpr hb)⟩

theorem graphEval_mem {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (a : ↥(ZFSet.elems S hS)) :
    ZFSet.pair a.1 (graphEval hS hT hf a).1 ∈ f :=
  (Classical.choose_spec (hf.2 a.1 (ZFSet.mem_elems.mp a.2))).1

theorem graphEval_unique {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) (a : ↥(ZFSet.elems S hS)) {w : ZFSet.{u}}
    (hw : ZFSet.pair a.1 w ∈ f) : w = (graphEval hS hT hf a).1 :=
  (Classical.choose_spec (hf.2 a.1 (ZFSet.mem_elems.mp a.2))).2 w hw

/-- The graph of a function, as a set of Kuratowski pairs. -/
noncomputable def graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) : ZFSet.{u} :=
  ZFSet.ofFinset ((ZFSet.elems S hS).attach.image (fun a => ZFSet.pair a.1 (g a).1))

theorem mem_graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) {z : ZFSet.{u}} :
    z ∈ graphOf hS hT g ↔ ∃ a : ↥(ZFSet.elems S hS), z = ZFSet.pair a.1 (g a).1 := by
  rw [graphOf, ZFSet.mem_ofFinset, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, Finset.mem_attach _ _, rfl⟩

theorem isFunc_graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) : ZFSet.IsFunc S T (graphOf hS hT g) := by
  constructor
  · intro z hz
    obtain ⟨a, rfl⟩ := (mem_graphOf hS hT g).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_elems.mp a.2, ZFSet.mem_elems.mp (g a).2⟩
  · intro z hz
    refine ⟨(g ⟨z, ZFSet.mem_elems.mpr hz⟩).1, ?_, ?_⟩
    · exact (mem_graphOf hS hT g).mpr ⟨⟨z, ZFSet.mem_elems.mpr hz⟩, rfl⟩
    · intro w hw
      obtain ⟨a, ha⟩ := (mem_graphOf hS hT g).mp hw
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp ha.symm
      have hae : a = ⟨z, ZFSet.mem_elems.mpr hz⟩ := Subtype.ext h1
      rw [hae] at h2
      exact h2.symm


theorem graphOf_graphEval {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc S T f) :
    graphOf hS hT (fun a => graphEval hS hT hf a) = f := by
  apply ZFSet.ext
  intro z
  rw [mem_graphOf]
  constructor
  · rintro ⟨a, rfl⟩
    exact graphEval_mem hS hT hf a
  · intro hz
    obtain ⟨a', ha', b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hz)
    refine ⟨⟨a', ZFSet.mem_elems.mpr ha'⟩, ?_⟩
    have hb_eq : b = (graphEval hS hT hf ⟨a', ZFSet.mem_elems.mpr ha'⟩).1 :=
      graphEval_unique hS hT hf ⟨a', ZFSet.mem_elems.mpr ha'⟩ hz
    rw [hb_eq]

theorem graphEval_graphOf {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (g : ↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) :
    (fun a => graphEval hS hT (isFunc_graphOf hS hT g) a) = g := by
  funext a
  apply Subtype.ext
  exact (graphEval_unique hS hT (isFunc_graphOf hS hT g) a
    ((mem_graphOf hS hT g).mpr ⟨a, rfl⟩)).symm

/-- **Function graphs are functions**: the elements of `funs S T` are in bijection with the functions
`elems S → elems T`. -/
noncomputable def funsEquivFun {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    ↥(ZFSet.elems (ZFSet.funs S T) (ZFSet.HF.funs hS hT)) ≃
      (↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) where
  toFun f := fun a => graphEval hS hT ((ZFSet.mem_funs).mp (ZFSet.mem_elems.mp f.2)) a
  invFun g := ⟨graphOf hS hT g,
    ZFSet.mem_elems.mpr ((ZFSet.mem_funs).mpr (isFunc_graphOf hS hT g))⟩
  left_inv f := by
    apply Subtype.ext
    exact graphOf_graphEval hS hT ((ZFSet.mem_funs).mp (ZFSet.mem_elems.mp f.2))
  right_inv g := graphEval_graphOf hS hT g

/-- **The exponential row**: `|T ^ S| = |T| ^ |S|`, and with `popcount` as cardinality,
`popcount (A (funs S T)) = popcount (A T) ^ popcount (A S)`. -/
theorem card_elems_funs {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    (ZFSet.elems (ZFSet.funs S T) (ZFSet.HF.funs hS hT)).card =
      (ZFSet.elems T hT).card ^ (ZFSet.elems S hS).card := by
  have hcoe : ∀ s : Finset ZFSet.{u}, Nat.card ↥s = s.card := by
    intro s
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have heq : Nat.card ↥(ZFSet.elems (ZFSet.funs S T) (ZFSet.HF.funs hS hT)) =
      Nat.card (↥(ZFSet.elems S hS) → ↥(ZFSet.elems T hT)) :=
    Nat.card_congr (funsEquivFun hS hT)
  rw [← hcoe, heq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_coe]

/-- **The exponential row, in the code's own currency**: `popcount (A (funs S T)) =
popcount (A T) ^ popcount (A S)`. -/
theorem bitIndices_length_funs {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    (enc (ZFSet.funs S T) (ZFSet.HF.funs hS hT)).bitIndices.length =
      (enc T hT).bitIndices.length ^ (enc S hS).bitIndices.length := by
  rw [← card_eq_bitIndices_length (ZFSet.HF.funs hS hT), card_elems_funs hS hT,
    card_eq_bitIndices_length hT, card_eq_bitIndices_length hS]


/-- **Currying: two different sets, the same cardinality.**

`funs (S × T) U` and `funs S (funs T U)` are genuinely different sets — their elements are graphs over
`(S × T) × U` and over `S × (T ^ U)` respectively — yet they have the same number of elements, because
`|U| ^ (|S| · |T|) = (|U| ^ |T|) ^ |S|`.

So cardinality is a *coarse* invariant: it identifies sets that the Ackermann code distinguishes.  This is
the precise form of the observation that the code is the fine invariant (injective, so `S = T ↔ A S = A T`)
while `popcount` collapses everything of the same size. -/
theorem currying_card {S T U : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hU : ZFSet.HF U) :
    (ZFSet.elems (ZFSet.funs (ZFSet.prod S T) U)
        (ZFSet.HF.funs (ZFSet.HF.prod hS hT) hU)).card =
      (ZFSet.elems (ZFSet.funs S (ZFSet.funs T U))
        (ZFSet.HF.funs hS (ZFSet.HF.funs hT hU))).card := by
  rw [card_elems_funs (ZFSet.HF.prod hS hT) hU, card_elems_funs hS (ZFSet.HF.funs hT hU),
    card_elems_funs hT hU, card_elems_prod hS hT, ← pow_mul,
    Nat.mul_comm (ZFSet.elems T hT).card (ZFSet.elems S hS).card]

/-- The type of **invertible function graphs** on `S`. -/
def Aut {S : ZFSet.{u}} (hS : ZFSet.HF S) :=
  {f : ↥(ZFSet.elems (ZFSet.funs S S) (ZFSet.HF.funs hS hS)) //
    Function.Bijective ((funsEquivFun hS hS) f)}

/-- **Invertible graphs on `S` are permutations of `elems S`.**  The restriction of `funsEquivFun` to the
bijections, packaging a bijection as a permutation with `Equiv.ofBijective`. -/
noncomputable def funsEquivPerm {S : ZFSet.{u}} (hS : ZFSet.HF S) :
    Aut hS ≃ Equiv.Perm ↥(ZFSet.elems S hS) where
  toFun f := Equiv.ofBijective _ f.2
  invFun σ := ⟨(funsEquivFun hS hS).symm σ, by
    rw [Equiv.apply_symm_apply]
    exact σ.bijective⟩
  left_inv f := by
    apply Subtype.ext
    exact (funsEquivFun hS hS).symm_apply_apply f.1
  right_inv σ := by
    apply Equiv.ext
    intro a
    exact congrFun ((funsEquivFun hS hS).apply_symm_apply σ) a

/-- **`|Aut S| = |S|!`** — the number of invertible function graphs on `S` is the factorial of its
cardinality. -/
theorem card_aut {S : ZFSet.{u}} (hS : ZFSet.HF S) :
    Nat.card (Aut hS) = Nat.factorial (ZFSet.elems S hS).card := by
  rw [Nat.card_congr (funsEquivPerm hS), Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- `n! ≤ n ^ n`.  Each factor `i+1` of the factorial is at most `n`, so the products compare. -/
theorem factorial_le_pow_self (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-- **`|Aut S| ≤ |funs S S|`** — the invertible graphs are no more numerous than all graphs.  This is the
correct quantitative relation between the symmetry count and the exponential row: an *inclusion*, not a
divisibility (`n! ∣ n^n` fails at `n = 3`, where `6 ∤ 27`). -/
theorem card_aut_le_funs {S : ZFSet.{u}} (hS : ZFSet.HF S) :
    Nat.card (Aut hS) ≤
      (ZFSet.elems (ZFSet.funs S S) (ZFSet.HF.funs hS hS)).card := by
  rw [card_aut hS, card_elems_funs hS hS]
  exact factorial_le_pow_self _

end Von
