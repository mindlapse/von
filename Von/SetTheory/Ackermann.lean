/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.SetTheory.HF
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# The Ackermann encoding of hereditarily finite sets

The Ackermann encoding assigns to a finite set `S` the number

  `A(S) = ∑_{x ∈ S} 2 ^ A(x)`,

so that `A(∅) = 0`, `A({∅}) = 1`, `A({{∅}}) = 2`, `A({∅, {∅}}) = 3`, and so on.  This is a
bijection between the hereditarily finite sets and `ℕ`.

The recursion is well founded (`∈` on sets) but *not* structurally recursive, because `ZFSet.HF` is
a predicate rather than an inductive type.  `enc` is therefore built with `WellFounded.fix` on
`ZFSet.mem_wf`.

The flat binary representation is **not** reproved here: Mathlib already has
`Nat.equivBitIndices : ℕ ≃ Finset ℕ`, whose two inverse laws are
`Finset.sum_toFinset_bitIndices_two_pow` and `Finset.toFinset_bitIndices_sum_two_pow`.  Injectivity
of the recursive encoding reduces to injectivity of *that* equivalence, applied to the set of
exponents `{A(x) | x ∈ S}`.

## Main definitions

* `Von.enc x h` — the Ackermann code of a hereditarily finite set `x`.

## Main results

* `Von.enc_eq` — the defining recursion.
* `Von.enc_proof_irrel` — the code does not depend on the finiteness witness.
-/

universe u

namespace Von

open Classical

variable {x y : ZFSet.{u}}

/-- **The Ackermann encoding.**  `enc x = ∑_{y ∈ x} 2 ^ enc y`.  Built by well-founded recursion on
membership; the finiteness witness is needed to enumerate the elements. -/
noncomputable def enc : (x : ZFSet.{u}) → ZFSet.HF x → ℕ :=
  ZFSet.mem_wf.fix fun x rec hx =>
    (ZFSet.elems x hx).attach.sum fun p => 2 ^ rec p.1 (ZFSet.mem_elems.mp p.2) (hx.mem (ZFSet.mem_elems.mp p.2))

/-- The defining recursion for `enc`. -/
theorem enc_eq (hx : ZFSet.HF x) :
    enc x hx = (ZFSet.elems x hx).attach.sum fun p => 2 ^ enc p.1 (hx.mem (ZFSet.mem_elems.mp p.2)) := by
  rw [enc, WellFounded.fix_eq]

/-- The empty set has code zero. -/
theorem enc_empty : enc (∅ : ZFSet.{u}) hf_empty = 0 := by
  rw [enc_eq]
  refine Finset.sum_eq_zero fun p _ => ?_
  exact absurd (ZFSet.mem_elems.mp p.2) (by simp)

/-- **The code does not depend on the finiteness witness.** -/
theorem enc_proof_irrel (h h' : ZFSet.HF x) : enc x h = enc x h' := by
  induction x using WellFounded.induction ZFSet.mem_wf with
  | h x ih =>
    conv_lhs => rw [enc_eq h]
    conv_rhs => rw [enc_eq h']


/-- The finset of codes of the elements of `x`. -/
noncomputable def codes (hx : ZFSet.HF x) : Finset ℕ :=
  (ZFSet.elems x hx).attach.image fun p => enc p.1 (hx.mem (ZFSet.mem_elems.mp p.2))

/-- **Membership strictly decreases the code.**  This is the engine of the whole encoding: it lets
`enc` be treated by induction on the natural number rather than on set rank, and it is what makes the
recursive definition well behaved. -/
theorem enc_lt_enc_of_mem {y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : y ∈ x) :
    enc y (hx.mem hy) < enc x hx := by
  rw [enc_eq hx]
  have hmem : (⟨y, ZFSet.mem_elems.mpr hy⟩ : {z // z ∈ ZFSet.elems x hx}) ∈
      (ZFSet.elems x hx).attach := Finset.mem_attach _ _
  have hle : 2 ^ enc y (hx.mem hy) ≤
      (ZFSet.elems x hx).attach.sum
        (fun p => 2 ^ enc p.1 (hx.mem (ZFSet.mem_elems.mp p.2))) :=
    Finset.single_le_sum (f := fun p => 2 ^ enc p.1 (hx.mem (ZFSet.mem_elems.mp p.2)))
      (fun i _ => Nat.zero_le _) hmem
  exact lt_of_lt_of_le (Nat.lt_two_pow_self) hle

/-- Every code is at most the code of a set containing it, in the strong form needed for induction. -/
theorem lt_two_pow_enc (hx : ZFSet.HF x) : enc x hx < 2 ^ enc x hx :=
  Nat.lt_two_pow_self


/-- **Injectivity, by strong induction on the code.**  The code bound `≤ k` lets the two sides be
compared without a rank: every element of `x` has code strictly below `k` (`enc_lt_enc_of_mem`), so
the induction hypothesis is available on both sides simultaneously. -/
theorem enc_injective_strong : ∀ (k : ℕ) (x : ZFSet.{u}) (hx : ZFSet.HF x) (y : ZFSet.{u})
    (hy : ZFSet.HF y), enc x hx = enc y hy → enc x hx ≤ k → x = y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx y hy heq hle
    by_cases hlt : enc x hx < k
    · exact ih (enc x hx) hlt x hx y hy heq le_rfl
    · have hk : enc x hx = k := by omega
      have hxlt : ∀ (c : ZFSet.{u}) (hc : c ∈ x), enc c (hx.mem hc) < k := by
        intro c hc
        rw [← hk]
        exact enc_lt_enc_of_mem hx hc
      have hylt : ∀ (c : ZFSet.{u}) (hc : c ∈ y), enc c (hy.mem hc) < k := by
        intro c hc
        rw [← hk, heq]
        exact enc_lt_enc_of_mem hy hc
      have hdist_x : ∀ (c : ZFSet.{u}) (hc : c ∈ x) (d : ZFSet.{u}) (hd : d ∈ x),
          enc c (hx.mem hc) = enc d (hx.mem hd) → c = d := by
        intro c hc d hd hcd
        exact ih (enc c (hx.mem hc)) (hxlt c hc) c (hx.mem hc) d (hx.mem hd) hcd le_rfl
      have hdist_y : ∀ (c : ZFSet.{u}) (hc : c ∈ y) (d : ZFSet.{u}) (hd : d ∈ y),
          enc c (hy.mem hc) = enc d (hy.mem hd) → c = d := by
        intro c hc d hd hcd
        exact ih (enc c (hy.mem hc)) (hylt c hc) c (hy.mem hc) d (hy.mem hd) hcd le_rfl
      have hsum_x : enc x hx = ∑ i ∈ codes hx, 2 ^ i := by
        rw [enc_eq hx]
        refine Eq.symm (Finset.sum_image ?_)
        rintro ⟨c, hc⟩ - ⟨d, hd⟩ - hcd
        have hc' : c ∈ x := ZFSet.mem_elems.mp hc
        have hd' : d ∈ x := ZFSet.mem_elems.mp hd
        have h : c = d := hdist_x c hc' d hd' hcd
        subst h
        rfl
      have hsum_y : enc y hy = ∑ i ∈ codes hy, 2 ^ i := by
        rw [enc_eq hy]
        refine Eq.symm (Finset.sum_image ?_)
        rintro ⟨c, hc⟩ - ⟨d, hd⟩ - hcd
        have hc' : c ∈ y := ZFSet.mem_elems.mp hc
        have hd' : d ∈ y := ZFSet.mem_elems.mp hd
        have h : c = d := hdist_y c hc' d hd' hcd
        subst h
        rfl
      have hcodes : codes hx = codes hy := by
        have h := congrArg (fun n : ℕ => n.bitIndices.toFinset) heq
        rw [hsum_x, hsum_y, Finset.toFinset_bitIndices_sum_two_pow,
          Finset.toFinset_bitIndices_sum_two_pow] at h
        exact h
      refine ZFSet.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
      · have hmem : enc c (hx.mem hc) ∈ codes hx :=
          Finset.mem_image.mpr ⟨⟨c, ZFSet.mem_elems.mpr hc⟩, Finset.mem_attach _ _, rfl⟩
        rw [hcodes] at hmem
        obtain ⟨⟨d, hd⟩, -, hcd⟩ := Finset.mem_image.mp hmem
        have hd' : d ∈ y := ZFSet.mem_elems.mp hd
        have h : c = d := ih (enc c (hx.mem hc)) (hxlt c hc) c (hx.mem hc) d (hy.mem hd')
          hcd.symm le_rfl
        rw [h]
        exact hd'
      · have hmem : enc c (hy.mem hc) ∈ codes hy :=
          Finset.mem_image.mpr ⟨⟨c, ZFSet.mem_elems.mpr hc⟩, Finset.mem_attach _ _, rfl⟩
        rw [← hcodes] at hmem
        obtain ⟨⟨d, hd⟩, -, hcd⟩ := Finset.mem_image.mp hmem
        have hd' : d ∈ x := ZFSet.mem_elems.mp hd
        have h : c = d := ih (enc c (hy.mem hc)) (hylt c hc) c (hy.mem hc) d (hx.mem hd')
          hcd.symm le_rfl
        rw [h]
        exact hd'

/-- **The Ackermann encoding is injective.** -/
theorem enc_injective {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y)
    (heq : enc x hx = enc y hy) : x = y :=
  enc_injective_strong (enc x hx) x hx y hy heq le_rfl


/-! ### The inverse -/

/-- The bit indices of `n` are smaller than `n`. -/
theorem lt_of_mem_bitIndices {i n : ℕ} (h : i ∈ n.bitIndices) : i < n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices h)

/-- The elements of a material set are exactly the finset it was built from. -/
theorem elems_ofFinset (s : Finset ZFSet.{u}) (h : ZFSet.HF (ZFSet.ofFinset s)) :
    ZFSet.elems (ZFSet.ofFinset s) h = s := by
  ext y
  rw [ZFSet.mem_elems, ZFSet.mem_ofFinset]

/-- **The inverse of the Ackermann encoding**, as a bundled hereditarily finite set.  Strong recursion
on `n` over the bit indices: `dec n = {dec i | i ∈ n.bitIndices}`.  The `HF` witness has to be
produced by the same recursion, which is why the definition is bundled. -/
noncomputable def decAux (n : ℕ) : {x : ZFSet.{u} // ZFSet.HF x} :=
  WellFounded.fix Nat.lt_wfRel.wf (C := fun _ => {x : ZFSet.{u} // ZFSet.HF x})
    (fun n rec =>
      ⟨ZFSet.ofFinset ((n.bitIndices.toFinset).attach.image
          (fun i => (rec i.1 (lt_of_mem_bitIndices (List.mem_toFinset.mp i.2))).1)),
       ZFSet.HF.ofFinset (fun y hy => by
         obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
         exact (rec i.1 (lt_of_mem_bitIndices (List.mem_toFinset.mp i.2))).2)⟩) n

/-- The defining recursion for `decAux`. -/
theorem decAux_eq (n : ℕ) :
    (decAux n).1 = ZFSet.ofFinset ((n.bitIndices.toFinset).attach.image
      (fun i => (decAux i.1).1)) := by
  rw [decAux, WellFounded.fix_eq]
  exact congrArg ZFSet.ofFinset (Finset.image_congr fun i _ => rfl)


/-! ### Surjectivity -/

/-- The code is invariant under replacing the set by an equal one (transporting the witness). -/
theorem enc_congr {x y : ZFSet.{u}} (hx : ZFSet.HF x) (h : x = y) :
    enc x hx = enc y (h ▸ hx) := by
  cases h
  exact enc_proof_irrel _ _

/-- The code of an element, as a *function* of the element.  This is what makes the summands of `enc`
reindexable: `enc` itself carries a membership proof for each summand, which blocks `Finset.sum_attach`
and `Finset.sum_image`; `encOf` moves the proof inside a `dite` so that every reindexing lemma applies
to a plain function. -/
noncomputable def encOf {x : ZFSet.{u}} (hx : ZFSet.HF x) (y : ZFSet.{u}) : ℕ :=
  if hy : y ∈ x then enc y (hx.mem hy) else 0

theorem encOf_of_mem {y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : y ∈ x) :
    encOf hx y = enc y (hx.mem hy) :=
  dite_eq_left hy

theorem encOf_of_not_mem {y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : y ∉ x) : encOf hx y = 0 :=
  dite_eq_right hy

/-- The encoding as a plain sum of powers. -/
theorem enc_eq_sum (hx : ZFSet.HF x) :
    enc x hx = (ZFSet.elems x hx).sum (fun y => 2 ^ encOf hx y) := by
  rw [enc_eq hx, ← Finset.sum_attach (ZFSet.elems x hx) (fun y => 2 ^ encOf hx y)]
  exact Finset.sum_congr rfl fun p _ => by
    rw [encOf_of_mem hx (ZFSet.mem_elems.mp p.2)]

/-- The code of a material set is the sum of the codes of the finset's elements. -/
theorem enc_ofFinset (s : Finset ZFSet.{u}) (h : ZFSet.HF (ZFSet.ofFinset s)) :
    enc (ZFSet.ofFinset s) h = s.sum (fun y => 2 ^ encOf h y) := by
  rw [enc_eq_sum, elems_ofFinset]

/-- **The encoding is a left inverse of the decoding.** -/
theorem enc_decAux (n : ℕ) : enc (decAux n).1 (decAux n).2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hset : (decAux n).1 = ZFSet.ofFinset
        ((n.bitIndices.toFinset).attach.image (fun i => (decAux i.1).1)) := by
      rw [decAux_eq]
    have hcode : ∀ i : {j // j ∈ n.bitIndices.toFinset},
        encOf (hset ▸ (decAux n).2) ((decAux i.1).1) = i.1 := by
      intro i
      have hilt : i.1 < n := lt_of_mem_bitIndices (List.mem_toFinset.mp i.2)
      have hmem : (decAux i.1).1 ∈ ZFSet.ofFinset
          ((n.bitIndices.toFinset).attach.image (fun j => (decAux j.1).1)) :=
        ZFSet.mem_ofFinset.mpr
          (Finset.mem_image_of_mem (fun j => (decAux j.1).1) (Finset.mem_attach _ i))
      rw [encOf_of_mem _ (hset.symm ▸ hmem)]
      exact ih i.1 hilt
    calc enc (decAux n).1 (decAux n).2
        = enc (ZFSet.ofFinset ((n.bitIndices.toFinset).attach.image (fun i => (decAux i.1).1)))
            (hset ▸ (decAux n).2) := enc_congr (decAux n).2 hset
      _ = ((n.bitIndices.toFinset).attach.image (fun i => (decAux i.1).1)).sum
            (fun y => 2 ^ encOf (hset ▸ (decAux n).2) y) := enc_ofFinset _ _
      _ = (n.bitIndices.toFinset).attach.sum
            (fun i => 2 ^ encOf (hset ▸ (decAux n).2) ((decAux i.1).1)) := by
          refine Finset.sum_image ?_
          intro i _ j _ hij
          have hcode' : enc (decAux i.1).1 (decAux i.1).2 = enc (decAux j.1).1 (decAux j.1).2 :=
            enc_congr (decAux i.1).2 hij
          rw [ih i.1 (lt_of_mem_bitIndices (List.mem_toFinset.mp i.2)),
            ih j.1 (lt_of_mem_bitIndices (List.mem_toFinset.mp j.2))] at hcode'
          exact Subtype.ext hcode'
      _ = (n.bitIndices.toFinset).attach.sum (fun i => 2 ^ i.1) :=
          Finset.sum_congr rfl fun i _ => by rw [hcode i]
      _ = n := by
          rw [Finset.sum_attach]
          exact Finset.sum_toFinset_bitIndices_two_pow n


/-- **Surjectivity of the encoding.** -/
theorem enc_surjective (n : ℕ) : ∃ (x : ZFSet.{u}) (hx : ZFSet.HF x), enc x hx = n :=
  ⟨_, _, enc_decAux n⟩

/-- **The Ackermann equivalence**: the hereditarily finite sets are exactly the natural numbers, with
membership read as a bit test. -/
noncomputable def ackermannEquiv : ℕ ≃ {x : ZFSet.{u} // ZFSet.HF x} where
  toFun := decAux
  invFun x := enc x.1 x.2
  left_inv n := enc_decAux n
  right_inv x := Subtype.ext (enc_injective (decAux (enc x.1 x.2)).2 x.2 (by rw [enc_decAux]))

/-- The equivalence is the encoding, read backwards. -/
@[simp]
theorem ackermannEquiv_symm_apply (x : {x : ZFSet.{u} // ZFSet.HF x}) :
    ackermannEquiv.symm x = enc x.1 x.2 := rfl

/-- The encoding of the decoded number is that number. -/
@[simp]
theorem enc_decAux_apply (n : ℕ) : enc (decAux n).1 (decAux n).2 = n := enc_decAux n


/-- Sanity check on the inverse: the code `0` decodes to the empty set. -/
theorem decAux_zero : (decAux 0).1 = (∅ : ZFSet.{u}) := by
  rw [decAux_eq]
  have h : (0 : ℕ).bitIndices.toFinset = ∅ := by simp
  rw [h]
  ext y
  simp [ZFSet.mem_ofFinset]


/-! ### The von Neumann numerals under the encoding

Horizon II asks for the interaction of the two embeddings: `A(V(n))` where `V` is the von Neumann
numeral.  With the bijection available this is a short computation, and it produces the sequence

  `F 0 = 0`,  `F (n+1) = F n + 2 ^ F n`,   i.e.  `0, 1, 3, 11, 2059, …`

which grows like a tower of `2`s — the arithmetic shadow of the fact that each numeral contains the
previous one as a single new element. -/

/-- The elements of `V (n+1)` are `V n` together with the elements of `V n`. -/
theorem elems_nat_succ (n : ℕ) (h : ZFSet.HF (ZFSet.nat.{u} (n + 1))) :
    ZFSet.elems (ZFSet.nat.{u} (n + 1)) h
      = insert (ZFSet.nat.{u} n) (ZFSet.elems (ZFSet.nat.{u} n) (ZFSet.hf_nat n)) := by
  ext y
  rw [ZFSet.mem_elems, Finset.mem_insert, ZFSet.mem_elems, ZFSet.nat_succ]
  exact ZFSet.mem_insert_iff

/-- **`V n` is not an element of itself.** -/
theorem nat_not_mem_self (n : ℕ) : (ZFSet.nat.{u} n : ZFSet.{u}) ∉ ZFSet.nat.{u} n := by
  rw [ZFSet.nat_mem_nat_iff]
  exact Nat.lt_irrefl n

/-- **The key recurrence of Horizon II**: `A(V(n+1)) = A(V(n)) + 2 ^ A(V(n))`. -/
theorem enc_nat_succ (n : ℕ) (h : ZFSet.HF (ZFSet.nat.{u} (n + 1))) :
    enc (ZFSet.nat.{u} (n + 1)) h
      = enc (ZFSet.nat.{u} n) (ZFSet.hf_nat n) + 2 ^ enc (ZFSet.nat.{u} n) (ZFSet.hf_nat n) := by
  rw [enc_eq_sum, elems_nat_succ,
    Finset.sum_insert (by rw [ZFSet.mem_elems]; exact nat_not_mem_self n)]
  have hsum : (ZFSet.elems (ZFSet.nat.{u} n) (ZFSet.hf_nat n)).sum (fun y => 2 ^ encOf h y)
      = enc (ZFSet.nat.{u} n) (ZFSet.hf_nat n) := by
    rw [enc_eq_sum (ZFSet.hf_nat n)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [encOf_of_mem h (ZFSet.nat_subset_of_le (Nat.le_succ n) (ZFSet.mem_elems.mp hy)),
      encOf_of_mem (ZFSet.hf_nat n) (ZFSet.mem_elems.mp hy)]
  rw [hsum, encOf_of_mem h ((ZFSet.nat_mem_nat_iff n (n + 1)).mpr (Nat.lt_succ_self n))]
  ac_rfl

/-- `A(V(0)) = 0`. -/
theorem enc_nat_zero : enc (ZFSet.nat.{u} 0) (ZFSet.hf_nat 0) = 0 := enc_empty

/-- **`F` is strictly increasing**, hence injective. -/
theorem enc_nat_strictMono :
    StrictMono (fun n : ℕ => enc (ZFSet.nat.{u} n) (ZFSet.hf_nat n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [enc_nat_succ n (ZFSet.hf_nat (n + 1))]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

/-- **`F` is injective**: the von Neumann numerals never collide under the encoding. -/
theorem enc_nat_injective :
    Function.Injective (fun n : ℕ => enc (ZFSet.nat.{u} n) (ZFSet.hf_nat n)) :=
  enc_nat_strictMono.injective


/-- The first values of `A(V(n))`: `0, 1, 3, 11, 2059`.  These agree with the independent computable
implementation tabulated in `Research/Experiments/Ackermann.lean` (`vn_values`), which is the
cross-validation between the verified encoding and the executable experiment. -/
theorem enc_nat_one : enc (ZFSet.nat.{u} 1) (ZFSet.hf_nat 1) = 1 := by
  rw [enc_nat_succ 0, enc_nat_zero]
  decide

theorem enc_nat_two : enc (ZFSet.nat.{u} 2) (ZFSet.hf_nat 2) = 3 := by
  rw [enc_nat_succ 1, enc_nat_one]
  decide

theorem enc_nat_three : enc (ZFSet.nat.{u} 3) (ZFSet.hf_nat 3) = 11 := by
  rw [enc_nat_succ 2, enc_nat_two]
  decide

theorem enc_nat_four : enc (ZFSet.nat.{u} 4) (ZFSet.hf_nat 4) = 2059 := by
  rw [enc_nat_succ 3, enc_nat_three]
  decide


/-! ### Compositionality: adding one element

The general law behind `VON-C-000010`: adding a *new* element to a hereditarily finite set adds exactly
the single bit `2 ^ A x` to the code.  This makes `enc` compositional, which is what turns it from a
bijection into a usable encoding. -/

/-- The elements of `S ∪ {x}` are `x` together with the elements of `S`, when `x ∉ S`. -/
theorem elems_union_singleton (hS : ZFSet.HF S) (hx : ZFSet.HF x) (hxS : x ∉ S) :
    ZFSet.elems (S ∪ {x}) (hS.union (ZFSet.hf_singleton x hx))
      = insert x (ZFSet.elems S hS) := by
  ext y
  rw [ZFSet.mem_elems, Finset.mem_insert, ZFSet.mem_elems, ZFSet.mem_union, ZFSet.mem_singleton]
  constructor
  · rintro (hy | rfl)
    · exact Or.inr hy
    · exact Or.inl rfl
  · rintro (rfl | hy)
    · exact Or.inr rfl
    · exact Or.inl hy

/-- **Adding a fresh element adds one bit**: `A (S ∪ {x}) = A S + 2 ^ A x` for `x ∉ S`. -/
theorem enc_union_singleton (hS : ZFSet.HF S) (hx : ZFSet.HF x) (hxS : x ∉ S) :
    enc (S ∪ {x}) (hS.union (ZFSet.hf_singleton x hx)) = enc S hS + 2 ^ enc x hx := by
  have hnew : (S ∪ {x}) = Insert.insert x S := by
    ext y
    rw [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff]
    tauto
  set hU : ZFSet.HF (S ∪ {x}) := hS.union (ZFSet.hf_singleton x hx) with hUdef
  have hxU : x ∈ S ∪ {x} := ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  rw [enc_eq_sum, elems_union_singleton hS hx hxS,
    Finset.sum_insert (by rw [ZFSet.mem_elems]; exact hxS)]
  have hsum : (ZFSet.elems S hS).sum (fun y => 2 ^ encOf hU y) = enc S hS := by
    rw [enc_eq_sum hS]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [encOf_of_mem hU (ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_elems.mp hy))),
      encOf_of_mem hS (ZFSet.mem_elems.mp hy)]
  rw [hsum, encOf_of_mem hU hxU]
  ac_rfl


/-- The elements of a union are the union of the element finsets. -/
theorem elems_union (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    ZFSet.elems (S ∪ T) (hS.union hT) = ZFSet.elems S hS ∪ ZFSet.elems T hT := by
  ext y
  rw [ZFSet.mem_elems, Finset.mem_union, ZFSet.mem_elems, ZFSet.mem_elems, ZFSet.mem_union]

/-- **The code is additive over disjoint unions.**  This is the property that makes `enc` a usable
encoding rather than merely a bijection: it is a monoid homomorphism from hereditarily finite sets
under disjoint union to `ℕ` under addition. -/
theorem enc_union (hS : ZFSet.HF S) (hT : ZFSet.HF T) (hdisj : ∀ y, y ∈ S → y ∉ T) :
    enc (S ∪ T) (hS.union hT) = enc S hS + enc T hT := by
  set hU : ZFSet.HF (S ∪ T) := hS.union hT with hUdef
  rw [enc_eq_sum, elems_union hS hT, Finset.sum_union]
  · congr 1
    · rw [enc_eq_sum hS]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [encOf_of_mem hU (ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_elems.mp hy))),
        encOf_of_mem hS (ZFSet.mem_elems.mp hy)]
    · rw [enc_eq_sum hT]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [encOf_of_mem hU (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_elems.mp hy))),
        encOf_of_mem hT (ZFSet.mem_elems.mp hy)]
  · rw [Finset.disjoint_left]
    intro y hyS hyT
    exact hdisj y (ZFSet.mem_elems.mp hyS) (ZFSet.mem_elems.mp hyT)


/-! ### Set operations are bit operations

Horizon II asks whether the encoding turns set operations into arithmetical ones.  For intersection it
does, exactly: the code of `S ∩ T` is the *bitwise and* of the codes of `S` and `T`.  The proof needs
that the codes of the elements of a set are the binary digits of its code, which is
`enc_eq_sum_codes` — available now that injectivity is proved. -/

/-- The elements of `x` intersect `T` when they lie in both. -/
theorem HF.inter {S T : ZFSet.{u}} (hS : ZFSet.HF S) (_hT : ZFSet.HF T) : ZFSet.HF (S ∩ T) := by
  refine ⟨Insert.insert (S ∩ T) (Classical.choose hS), by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Finset.mem_insert_of_mem (ZFSet.HF.mem_choose (h := hS) (ZFSet.mem_inter.mp hb).1)
  · exact Finset.mem_insert_of_mem ((Classical.choose_spec hS).2 a ha b hb)

/-- **The code is the binary number whose digits are the codes of the elements.** -/
theorem enc_eq_sum_codes (hx : ZFSet.HF x) : enc x hx = ∑ i ∈ codes hx, 2 ^ i := by
  rw [enc_eq hx]
  refine Eq.symm (Finset.sum_image ?_)
  rintro ⟨a, ha⟩ - ⟨b, hb⟩ - hab
  have ha' : a ∈ x := ZFSet.mem_elems.mp ha
  have hb' : b ∈ x := ZFSet.mem_elems.mp hb
  have h : a = b := enc_injective (hx.mem ha') (hx.mem hb') hab
  subst h
  rfl

/-- The binary digits of a code are the codes of the elements. -/
theorem bitIndices_enc (hx : ZFSet.HF x) : (enc x hx).bitIndices.toFinset = codes hx := by
  rw [enc_eq_sum_codes, Finset.toFinset_bitIndices_sum_two_pow]

/-- Membership in `codes`, in a form usable for rewriting. -/
theorem mem_codes {hx : ZFSet.HF x} {k : ℕ} :
    k ∈ codes hx ↔ ∃ (y : ZFSet.{u}) (_ : y ∈ x) (hy : ZFSet.HF y), enc y hy = k := by
  constructor
  · intro hk
    obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨y, ZFSet.mem_elems.mp hy, _, rfl⟩
  · rintro ⟨y, hy, hy', rfl⟩
    exact Finset.mem_image.mpr ⟨⟨y, ZFSet.mem_elems.mpr hy⟩, Finset.mem_attach _ _, rfl⟩

/-- **A bit of the code is set exactly when some element has that code.** -/
theorem testBit_enc {hx : ZFSet.HF x} {k : ℕ} :
    (enc x hx).testBit k = true ↔ ∃ (y : ZFSet.{u}) (_ : y ∈ x) (hy : ZFSet.HF y), enc y hy = k := by
  rw [← mem_codes, ← bitIndices_enc, List.mem_toFinset, Nat.mem_bitIndices]

/-- **Intersection is bitwise and**: `A (S ∩ T) = A S &&& A T`. -/
theorem enc_inter {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    enc (S ∩ T) (Von.HF.inter hS hT) = enc S hS &&& enc T hT := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_land, Bool.eq_iff_iff, Bool.and_eq_true, testBit_enc, testBit_enc, testBit_enc]
  constructor
  · rintro ⟨y, hy, hy', hk⟩
    obtain ⟨hyS, hyT⟩ := ZFSet.mem_inter.mp hy
    exact ⟨⟨y, hyS, hy', hk⟩, ⟨y, hyT, hy', hk⟩⟩
  · rintro ⟨⟨y, hyS, hy', hk⟩, ⟨z, hzT, hz', hk'⟩⟩
    have : y = z := enc_injective hy' hz' (hk.trans hk'.symm)
    subst this
    exact ⟨y, ZFSet.mem_inter.mpr ⟨hyS, hzT⟩, hy', hk⟩


/-- `HF` is closed under difference, with the same witness as the left argument. -/
theorem HF.diff {S T : ZFSet.{u}} (hS : ZFSet.HF S) (_hT : ZFSet.HF T) : ZFSet.HF (S \ T) := by
  refine ⟨Insert.insert (S \ T) (Classical.choose hS), by simp, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Finset.mem_insert_of_mem
      (ZFSet.HF.mem_choose (h := hS) (ZFSet.mem_sdiff.mp hb).1)
  · exact Finset.mem_insert_of_mem ((Classical.choose_spec hS).2 a ha b hb)

/-- **The difference law**: `A (S \ T) = A S - A (S ∩ T)`.

Equivalently, since intersection is bitwise and, `A (S \ T)` is obtained from `A S` by clearing the bits
that `A T` also has.  The proof splits `S` as the disjoint union of `S \ T` and `S ∩ T` and uses
additivity. -/
theorem enc_diff {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    enc (S \ T) (Von.HF.diff hS hT) = enc S hS - enc (S ∩ T) (Von.HF.inter hS hT) := by
  have hdisj : ∀ y, y ∈ (S \ T) → y ∉ (S ∩ T) := by
    intro y hy
    rw [ZFSet.mem_sdiff] at hy
    rw [ZFSet.mem_inter]
    rintro ⟨-, hyT⟩
    exact hy.2 hyT
  have hunion : (S \ T) ∪ (S ∩ T) = S := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_union, ZFSet.mem_sdiff, ZFSet.mem_inter]
    constructor
    · rintro (⟨hzS, -⟩ | ⟨hzS, -⟩)
      · exact hzS
      · exact hzS
    · intro hzS
      by_cases hzT : z ∈ T
      · exact Or.inr ⟨hzS, hzT⟩
      · exact Or.inl ⟨hzS, hzT⟩
  have hsplit : enc S hS = enc (S \ T) (Von.HF.diff hS hT) + enc (S ∩ T) (Von.HF.inter hS hT) :=
    (enc_congr hS hunion.symm).trans
      (enc_union (Von.HF.diff hS hT) (Von.HF.inter hS hT) hdisj)
  omega


/-- `HF` is closed under symmetric difference. -/
theorem HF.symmDiff {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    ZFSet.HF ((S \ T) ∪ (T \ S)) :=
  (Von.HF.diff hS hT).union (Von.HF.diff hT hS)

/-- Membership in the symmetric difference is exclusive membership. -/
theorem mem_symmDiff {y S T : ZFSet.{u}} :
    y ∈ (S \ T) ∪ (T \ S) ↔ (y ∈ S ∧ y ∉ T) ∨ (y ∈ T ∧ y ∉ S) := by
  rw [ZFSet.mem_union, ZFSet.mem_sdiff, ZFSet.mem_sdiff]


/-- A bit of a code is set exactly when a witness exists — the `= true` half, in rewriting form. -/
theorem testBit_enc_eq_true {hx : ZFSet.HF x} {k : ℕ}
    (h : ∃ (y : ZFSet.{u}) (_ : y ∈ x) (hy : ZFSet.HF y), enc y hy = k) :
    (enc x hx).testBit k = true :=
  (testBit_enc (hx := hx)).mpr h

/-- ... and the `= false` half.  Stated separately because `cases` on a `testBit` term substitutes the
term everywhere, destroying the shape that `testBit_enc` needs. -/
theorem testBit_enc_eq_false {hx : ZFSet.HF x} {k : ℕ}
    (h : ¬ ∃ (y : ZFSet.{u}) (_ : y ∈ x) (hy : ZFSet.HF y), enc y hy = k) :
    (enc x hx).testBit k = false := by
  cases hb : (enc x hx).testBit k
  · rfl
  · exact absurd ((testBit_enc (hx := hx)).mp hb) h

/-- **Symmetric difference is bitwise xor**: `A (S △ T) = A S ^^^ A T`, where `S △ T = (S \ T) ∪ (T \ S)`.

With `enc_inter` and `enc_diff` this completes the arithmetic image of the Boolean algebra of finite sets:
disjoint union is `+`, intersection is `&&&`, difference is `-`, symmetric difference is `^^^`. -/
theorem enc_symmDiff {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    enc ((S \ T) ∪ (T \ S)) (Von.HF.symmDiff hS hT) = enc S hS ^^^ enc T hT := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hp : ∃ (y : ZFSet.{u}) (_ : y ∈ S) (hy : ZFSet.HF y), enc y hy = k
  · by_cases hq : ∃ (y : ZFSet.{u}) (_ : y ∈ T) (hy : ZFSet.HF y), enc y hy = k
    · -- both: no element of the symmetric difference has this code
      have hU : ¬ ∃ (y : ZFSet.{u}) (_ : y ∈ (S \ T) ∪ (T \ S)) (hy : ZFSet.HF y),
          enc y hy = k := by
        rintro ⟨y, hyU, hy', hk⟩
        rw [mem_symmDiff] at hyU
        rcases hyU with ⟨hyS, hyT⟩ | ⟨hyT, hyS⟩
        · obtain ⟨z, hzT, hz', hzk⟩ := hq
          have hzy : y = z := enc_injective hy' hz' (hk.trans hzk.symm)
          exact hyT (hzy ▸ hzT)
        · obtain ⟨z, hzS, hz', hzk⟩ := hp
          have hzy : y = z := enc_injective hy' hz' (hk.trans hzk.symm)
          exact hyS (hzy ▸ hzS)
      rw [testBit_enc_eq_true (hx := hS) hp, testBit_enc_eq_true (hx := hT) hq, Bool.xor_self,
        testBit_enc_eq_false (hx := Von.HF.symmDiff hS hT) hU]
    · -- in `S` only: the witness lies in `S \ T`
      have hStrue := testBit_enc_eq_true (hx := hS) hp
      have hTfalse := testBit_enc_eq_false (hx := hT) hq
      obtain ⟨y, hyS, hy', hk⟩ := hp
      have hU : ∃ (y : ZFSet.{u}) (_ : y ∈ (S \ T) ∪ (T \ S)) (hy : ZFSet.HF y), enc y hy = k :=
        ⟨y, mem_symmDiff.mpr (Or.inl ⟨hyS, fun hyT => hq ⟨y, hyT, hy', hk⟩⟩), hy', hk⟩
      rw [hStrue, hTfalse, Bool.xor_false,
        testBit_enc_eq_true (hx := Von.HF.symmDiff hS hT) hU]
  · by_cases hq : ∃ (y : ZFSet.{u}) (_ : y ∈ T) (hy : ZFSet.HF y), enc y hy = k
    · -- in `T` only
      have hSfalse := testBit_enc_eq_false (hx := hS) hp
      have hTtrue := testBit_enc_eq_true (hx := hT) hq
      obtain ⟨y, hyT, hy', hk⟩ := hq
      have hU : ∃ (y : ZFSet.{u}) (_ : y ∈ (S \ T) ∪ (T \ S)) (hy : ZFSet.HF y), enc y hy = k :=
        ⟨y, mem_symmDiff.mpr (Or.inr ⟨hyT, fun hyS => hp ⟨y, hyS, hy', hk⟩⟩), hy', hk⟩
      rw [hSfalse, hTtrue, Bool.false_xor,
        testBit_enc_eq_true (hx := Von.HF.symmDiff hS hT) hU]
    · -- neither
      have hU : ¬ ∃ (y : ZFSet.{u}) (_ : y ∈ (S \ T) ∪ (T \ S)) (hy : ZFSet.HF y),
          enc y hy = k := by
        rintro ⟨y, hyU, hy', hk⟩
        rw [mem_symmDiff] at hyU
        rcases hyU with ⟨hyS, -⟩ | ⟨hyT, -⟩
        · exact hp ⟨y, hyS, hy', hk⟩
        · exact hq ⟨y, hyT, hy', hk⟩
      rw [testBit_enc_eq_false (hx := hS) hp, testBit_enc_eq_false (hx := hT) hq, Bool.xor_self,
        testBit_enc_eq_false (hx := Von.HF.symmDiff hS hT) hU]


/-- The code of a singleton is `2 ^ code`. -/
theorem enc_singleton {x : ZFSet.{u}} (hx : ZFSet.HF x) :
    enc ({x} : ZFSet.{u}) (ZFSet.hf_singleton x hx) = 2 ^ enc x hx := by
  have he : ((∅ : ZFSet.{u}) ∪ {x}) = {x} := by ext y; simp
  have h1 := enc_union_singleton (S := (∅ : ZFSet.{u})) (x := x) ZFSet.hf_empty hx (by simp)
  rw [enc_empty, Nat.zero_add] at h1
  have h2 : enc ({x} : ZFSet.{u}) (ZFSet.hf_singleton x hx) =
      enc ((∅ : ZFSet.{u}) ∪ {x}) (he.symm ▸ ZFSet.hf_singleton x hx) :=
    enc_congr (ZFSet.hf_singleton x hx) he.symm
  rw [h2, h1]

/-- **The Ackermann code is monotone for inclusion.**  `S ⊆ T → A S ≤ A T`.

This is the order-theoretic counterpart of `enc_union`'s monoid law: the code turns the subset order
into the numeric order, because `A T` is a sum of positive powers over a superset of the summands of
`A S`.  The converse is **false** and the failure is structural — see the note below. -/
theorem enc_mono {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) (h : S ⊆ T) :
    enc S hS ≤ enc T hT := by
  rw [enc_eq_sum hS, enc_eq_sum hT]
  -- on `S`'s own elements the two summands agree
  have hcongr : ∀ y ∈ ZFSet.elems S hS, 2 ^ encOf hS y = 2 ^ encOf hT y := by
    intro y hy
    have hyS : y ∈ S := ZFSet.mem_elems.mp hy
    rw [encOf_of_mem hS hyS, encOf_of_mem hT (h hyS)]
  rw [Finset.sum_congr rfl hcongr]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro y hy
    exact ZFSet.mem_elems.mpr (h (ZFSet.mem_elems.mp hy))
  · intro y _ _; exact Nat.zero_le _

/-- **Strict monotonicity**: a proper inclusion strictly increases the code. -/
theorem enc_lt_enc_of_ssubset {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (h : S ⊂ T) : enc S hS < enc T hT := by
  rcases lt_or_eq_of_le (enc_mono hS hT h.1) with hlt | heq
  · exact hlt
  · exact absurd (enc_injective hS hT heq) h.ne

/-- **The monotonicity does not reflect**: a smaller code does not mean a smaller set.
`A {∅} = 1 ≤ 2 = A {{∅}}`, yet `{∅} ⊄ {{∅}}`. -/
theorem enc_mono_not_reflect : ∃ (S T : ZFSet.{u}) (hS : ZFSet.HF S) (hT : ZFSet.HF T),
    enc S hS ≤ enc T hT ∧ ¬ S ⊆ T := by
  refine ⟨{∅}, {{∅}}, ?_, ?_, ?_, ?_⟩
  · exact ZFSet.hf_singleton _ ZFSet.hf_empty
  · exact ZFSet.hf_singleton _ (ZFSet.hf_singleton _ ZFSet.hf_empty)
  · have e1 : enc ({∅} : ZFSet.{u}) (ZFSet.hf_singleton _ ZFSet.hf_empty) = 1 := by
      rw [enc_singleton (ZFSet.hf_empty), enc_empty]; rfl
    have e2 : enc ({{∅}} : ZFSet.{u})
        (ZFSet.hf_singleton _ (ZFSet.hf_singleton _ ZFSet.hf_empty)) = 2 := by
      rw [enc_singleton (ZFSet.hf_singleton _ ZFSet.hf_empty), e1]; rfl
    rw [e1, e2]
    decide
  · intro hsub
    have h1 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    have h2 : (∅ : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := hsub h1
    rw [ZFSet.mem_singleton] at h2
    have h5 : ((∅ : ZFSet.{u}) ∈ (∅ : ZFSet.{u})) =
        ((∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u})) := congrArg (fun z => (∅ : ZFSet.{u}) ∈ z) h2
    rw [ZFSet.mem_singleton] at h5
    simp at h5


/-- **Inclusion *is* bitwise containment of the codes.**

`S ⊆ T ↔ A S &&& A T = A S`.  This is the right answer to the question "what does the code order
preserve": inclusion is not the numeric order `≤` (`VON-C-000016` shows `≤` does not reflect it), it is
the *bitwise* order `&&&`.  Numeric `≤` fails to see inclusion — `A {∅} = 1 ≤ 2 = A {{∅}}` with
`{∅} ⊄ {{∅}}` — because `1 &&& 2 = 0`, not `1`.

The proof is two lines of bookkeeping: `enc_inter` says the code of the intersection is the bitwise `and`,
and `enc` is injective. -/
theorem subset_iff_land_eq {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    S ⊆ T ↔ enc S hS &&& enc T hT = enc S hS := by
  constructor
  · intro h
    have hST : S ∩ T = S := by
      ext y
      constructor
      · intro hy; exact (ZFSet.mem_inter.mp hy).1
      · intro hy; exact ZFSet.mem_inter.mpr ⟨hy, h hy⟩
    rw [← enc_inter hS hT]
    exact (enc_congr (HF.inter hS hT) hST).trans (enc_proof_irrel _ _)
  · intro h
    have h1 : enc (S ∩ T) (HF.inter hS hT) = enc S hS := by rw [enc_inter hS hT, h]
    have h2 : S ∩ T = S := enc_injective (HF.inter hS hT) hS h1
    intro y hy
    have hy' : y ∈ S ∩ T := by rw [h2]; exact hy
    exact (ZFSet.mem_inter.mp hy').2


/-- The von Neumann numerals are ordinals. -/
theorem isOrdinal_nat (n : ℕ) : ZFSet.IsOrdinal (ZFSet.nat n) := by
  induction n with
  | zero => exact ZFSet.isOrdinal_empty
  | succ n ih =>
    rw [ZFSet.nat_succ]
    exact ZFSet.isOrdinal_succ ih

/-- The numeral of `n` is the material ordinal `n`. -/
theorem nat_eq_ordinal_toZFSet (n : ℕ) : (ZFSet.nat n : ZFSet.{u}) = ((n : Ordinal.{u})).toZFSet := by
  have h := ZFSet.IsOrdinal.toZFSet_rank_eq (isOrdinal_nat n)
  rw [ZFSet.rank_nat] at h
  exact h.symm

/-- **Every hereditarily finite ordinal is a von Neumann numeral.**  This is the step identified as the
only gap: for an ordinal, `rank x` *is* `x` (`ZFSet.IsOrdinal.toZFSet_rank_eq`), and hereditariness makes
that rank a natural number. -/
theorem exists_eq_nat_of_isOrdinal {S : ZFSet.{u}} (hS : ZFSet.IsOrdinal S) (hHS : ZFSet.HF S) :
    ∃ n : ℕ, S = ZFSet.nat n := by
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega hHS)
  refine ⟨n, ?_⟩
  rw [← ZFSet.IsOrdinal.toZFSet_rank_eq hS, hn, ← nat_eq_ordinal_toZFSet]

/-- **On ordinals the code order reflects inclusion**: `S ⊆ T ↔ A S ≤ A T` for hereditarily finite
ordinals.  The numeric order is meaningless on general finite sets (`VON-C-000016`) and on merely
transitive ones (`VON-C-000018`, refuted exhaustively by `VON-E-002`); on the ordinal subfamily it is an
exact reflection, because a finite ordinal is a von Neumann numeral, where both `⊆` and `≤` of codes
reduce to `≤` of the index. -/
theorem ordinal_subset_iff_code_le {S T : ZFSet.{u}} (hS : ZFSet.IsOrdinal S)
    (hT : ZFSet.IsOrdinal T) (hHS : ZFSet.HF S) (hHT : ZFSet.HF T) :
    S ⊆ T ↔ enc S hHS ≤ enc T hHT := by
  obtain ⟨n, rfl⟩ := exists_eq_nat_of_isOrdinal hS hHS
  obtain ⟨m, rfl⟩ := exists_eq_nat_of_isOrdinal hT hHT
  have hsub : ZFSet.nat n ⊆ ZFSet.nat m ↔ n ≤ m := by
    rw [← ZFSet.IsOrdinal.rank_le_iff_subset (isOrdinal_nat n) (isOrdinal_nat m), ZFSet.rank_nat,
      ZFSet.rank_nat, Nat.cast_le]
  have hcode : enc (ZFSet.nat n) hHS ≤ enc (ZFSet.nat m) hHT ↔ n ≤ m := by
    rw [enc_proof_irrel hHS (ZFSet.hf_nat n), enc_proof_irrel hHT (ZFSet.hf_nat m)]
    exact enc_nat_strictMono.le_iff_le
  rw [hsub, hcode]


/-- **A subfamily reflects the code order against itself exactly when it is a chain.**

`ordinal_subset_iff_code_le` is the special case of the ordinals, which happen to be totally ordered by `⊆`;
`reflects_iff_eq_empty` shows the property fails for a single nonempty set.  This is the characterisation in between:
for a family `F`, pairwise agreement of `⊆` and `≤` holds **iff** `F` is totally ordered by inclusion.  Chain-ness is
therefore both sufficient and necessary, and no structural hypothesis stronger than chain-ness (ordinality,
transitivity) is doing work.

Both directions are short.  A chain: inclusion gives the bitwise order (`subset_iff_land_eq`) hence the numeric one, and
the converse uses that a chain orders its elements, with the two numeric inequalities collapsing to equality and
`enc_injective` turning that into set equality.  Not a chain: two incomparable elements are ordered one way numerically,
and that ordered pair is a disagreement.

Measured exhaustively before proving — all `6,868` subfamilies of the `16` sets with code below `16` satisfy the
equivalence or fail it exactly as the theorem says (`VON-E-199`); the first version of that test checked each unordered
pair only, missed the direction in which numeric order holds, and reported `107` spurious counterexamples — my bug, not
a fact about the family. -/
theorem subset_iff_enc_le_iff_chain {ι : Type*} (F : ι → ZFSet.{u}) (hF : ∀ i, ZFSet.HF (F i)) :
    (∀ i j, F i ⊆ F j ↔ enc (F i) (hF i) ≤ enc (F j) (hF j)) ↔ ∀ i j, F i ⊆ F j ∨ F j ⊆ F i := by
  constructor
  · intro h i j
    rcases le_total (enc (F i) (hF i)) (enc (F j) (hF j)) with hle | hle
    · exact Or.inl ((h i j).mpr hle)
    · exact Or.inr ((h j i).mpr hle)
  · intro hc i j
    constructor
    · intro hsub
      have h1 : enc (F i) (hF i) &&& enc (F j) (hF j) = enc (F i) (hF i) :=
        (subset_iff_land_eq (hF i) (hF j)).mp hsub
      calc enc (F i) (hF i) = enc (F i) (hF i) &&& enc (F j) (hF j) := h1.symm
        _ ≤ enc (F j) (hF j) := Nat.and_le_right
    · intro hle
      rcases hc i j with h | h
      · exact h
      · have h2 : enc (F j) (hF j) ≤ enc (F i) (hF i) := by
          have h3 : enc (F j) (hF j) &&& enc (F i) (hF i) = enc (F j) (hF j) :=
            (subset_iff_land_eq (hF j) (hF i)).mp h
          calc enc (F j) (hF j) = enc (F j) (hF j) &&& enc (F i) (hF i) := h3.symm
            _ ≤ enc (F i) (hF i) := Nat.and_le_right
        have heq : enc (F i) (hF i) = enc (F j) (hF j) := le_antisymm hle h2
        rw [enc_injective (hF i) (hF j) heq]


/-- **A set reflects the code order against every set iff it is empty.**

`VON-C-000019` proves `S ⊆ T ↔ A S ≤ A T` for *ordinals* `S`, `T` — a symmetric hypothesis on the pair.
This is the one-sided version, and it collapses: for any nonempty `S`, the singleton `T = {S}` has
`A S < 2 ^ (A S) = A {S}`, yet `S ⊄ {S}` (that would force `S ∈ S`).  So no nonempty set passes the test.

This is what makes the symmetric ordinal hypothesis do real work: the reflection is a property of the
*subfamily*, not of an individual set.

Note for readers of `VON-E-003`: a bounded enumeration reports apparent counterexamples to this theorem.
Those are artifacts — the witnessing `T = {S}` has code `2 ^ (A S)`, which lies outside any bound below it.
`Von.reflects_iff_eq_empty` is the arbiter. -/
theorem reflects_iff_eq_empty {S : ZFSet.{u}} (hS : ZFSet.HF S) :
    (∀ (T : ZFSet.{u}) (hT : ZFSet.HF T), (S ⊆ T ↔ enc S hS ≤ enc T hT)) ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    -- a nonempty `S` has an element, and `S ⊆ {S}` would force it to equal `S`
    have hne' : ∃ y, y ∈ S := by
      by_contra h0
      apply hne
      refine ZFSet.ext fun y => ⟨?_, ?_⟩
      · intro hy; exact absurd ⟨y, hy⟩ h0
      · intro h; exact absurd h (by simp)
    obtain ⟨y, hy⟩ := hne'
    have hcode : enc S hS < enc ({S} : ZFSet.{u}) (ZFSet.hf_singleton S hS) := by
      rw [enc_singleton hS]
      exact Nat.lt_two_pow_self
    have hsub : S ⊆ ({S} : ZFSet.{u}) :=
      (h {S} (ZFSet.hf_singleton S hS)).mpr (le_of_lt hcode)
    have hyS : y ∈ ({S} : ZFSet.{u}) := hsub hy
    rw [ZFSet.mem_singleton] at hyS
    have hSS : S ∈ S := hyS ▸ hy
    exact (ZFSet.mem_wf.asymm).asymm S S hSS hSS
  · intro h
    subst h
    intro T hT
    constructor
    · intro _; rw [enc_empty]; exact Nat.zero_le _
    · intro _
      intro y hy
      exact absurd hy (by simp)


/-- **Cardinality is popcount.**  The number of elements of a hereditarily finite set is the number of set
bits of its Ackermann code:

    card (elems x) = (A x).bitIndices.length.

This is the quantitative counterpart of the operational dictionary: `enc` records *which* codes occur, and
the number of occurrences is the count of set bits.  It converts a set-theoretic counting question into a
bit-counting question and back. -/
theorem card_eq_bitIndices_length {x : ZFSet.{u}} (hx : ZFSet.HF x) :
    (ZFSet.elems x hx).card = (enc x hx).bitIndices.length := by
  have h1 : (enc x hx).bitIndices.toFinset = codes hx := bitIndices_enc hx
  have h2 : ((enc x hx).bitIndices.toFinset).card = (enc x hx).bitIndices.length :=
    List.toFinset_card_of_nodup (l := (enc x hx).bitIndices) (Nat.bitIndices_nodup)
  have h3 : (codes hx).card = (ZFSet.elems x hx).card := by
    have hinj : Function.Injective fun p : ↥(ZFSet.elems x hx) =>
        enc (p : ZFSet.{u}) (hx.mem (ZFSet.mem_elems.mp p.2)) := by
      intro a b hab
      exact Subtype.ext (enc_injective (hx.mem (ZFSet.mem_elems.mp a.2))
        (hx.mem (ZFSet.mem_elems.mp b.2)) hab)
    have himg : (codes hx) = (ZFSet.elems x hx).attach.image
        (fun p : ↥(ZFSet.elems x hx) => enc (p : ZFSet.{u}) (hx.mem (ZFSet.mem_elems.mp p.2))) := rfl
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  rw [← h2, h1, h3]


/-! ### The general union law, via a weighted-set identity

`enc_union` is stated for *disjoint* sets.  The general identity

    A (S ∪ T) = A S + A T − A (S ∩ T)

follows from inclusion–exclusion for an arbitrary weight `w : ZFSet → ℕ`, which is the weighted-finite-set
infrastructure that `enc` is one instance of: `enc` is the weight `y ↦ 2 ^ A y`.  Proved here so that the
identity is a theorem rather than a remark (it was recorded as unformalized in `VON-P-002`). -/

/-- **Inclusion–exclusion for finsets**, in additive form, over any additive commutative monoid.

The additive (rather than subtractive) statement needs no subtraction, so it holds at this generality —
which is what makes it a statement about measures rather than about natural numbers. -/
theorem sum_union_add_sum_inter {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s t : Finset α) (f : α → M) :
    (s ∪ t).sum f + (s ∩ t).sum f = s.sum f + t.sum f := by
  have hU : s ∪ (t \ s) = s ∪ t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h1 : (s ∪ t).sum f = s.sum f + (t \ s).sum f := by
    rw [← hU, Finset.sum_union Finset.disjoint_sdiff]
  have hd : Disjoint (t \ s) (t ∩ s) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').2
  have h2 : t.sum f = (t \ s).sum f + (t ∩ s).sum f := by
    conv_lhs => rw [← Finset.sdiff_union_inter t s]
    rw [Finset.sum_union hd]
  have h3 : (s ∩ t).sum f = (t ∩ s).sum f := by rw [Finset.inter_comm]
  rw [h1, h2, h3, add_assoc]

/-- The elements of an intersection are the intersection of the element sets. -/
theorem elems_inter (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    ZFSet.elems (S ∩ T) (Von.HF.inter hS hT) = ZFSet.elems S hS ∩ ZFSet.elems T hT := by
  ext y
  rw [ZFSet.mem_elems, Finset.mem_inter, ZFSet.mem_elems, ZFSet.mem_elems, ZFSet.mem_inter]

/-- **Inclusion–exclusion for a general weight on a hereditarily finite set**: for any `w : ZFSet → ℕ`,

    Σ_{y ∈ S ∪ T} w y  +  Σ_{y ∈ S ∩ T} w y  =  Σ_{y ∈ S} w y  +  Σ_{y ∈ T} w y.

This is the weighted-finite-set form of the measure identity; `enc` is the instance `w y = 2 ^ A y`. -/
theorem sum_elems_union_add_inter {M : Type*} [AddCommMonoid M]
    (hS : ZFSet.HF S) (hT : ZFSet.HF T) (w : ZFSet.{u} → M) :
    (ZFSet.elems (S ∪ T) (hS.union hT)).sum w + (ZFSet.elems (S ∩ T) (Von.HF.inter hS hT)).sum w =
      (ZFSet.elems S hS).sum w + (ZFSet.elems T hT).sum w := by
  rw [elems_union, elems_inter]
  exact sum_union_add_sum_inter _ _ w


/-- **The general union law for the code**, in additive form:

    A (S ∪ T) + A (S ∩ T) = A S + A T.

This is the inclusion–exclusion statement instantiated at the weight `w y = 2 ^ A y`, and it replaces the
disjointness hypothesis of `enc_union` by an intersection term.  `VON-P-002` recorded the subtracted form
`A (S ∪ T) = A S + A T − A (S ∩ T)` as following but unformalized; this is the formalized version. -/
theorem enc_union_add_inter (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    enc (S ∪ T) (hS.union hT) + enc (S ∩ T) (Von.HF.inter hS hT) = enc S hS + enc T hT := by
  have hw := sum_elems_union_add_inter hS hT (w := fun y => 2 ^ encOf (hS.union hT) y)
  have e1 : (ZFSet.elems (S ∪ T) (hS.union hT)).sum (fun y => 2 ^ encOf (hS.union hT) y)
      = enc (S ∪ T) (hS.union hT) := by rw [enc_eq_sum (hS.union hT)]
  have eS : (ZFSet.elems S hS).sum (fun y => 2 ^ encOf (hS.union hT) y) = enc S hS := by
    rw [enc_eq_sum hS]
    exact Finset.sum_congr rfl fun y hy => by
      rw [encOf_of_mem hS (ZFSet.mem_elems.mp hy),
        encOf_of_mem (hS.union hT) (ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_elems.mp hy)))]
  have eT : (ZFSet.elems T hT).sum (fun y => 2 ^ encOf (hS.union hT) y) = enc T hT := by
    rw [enc_eq_sum hT]
    exact Finset.sum_congr rfl fun y hy => by
      rw [encOf_of_mem hT (ZFSet.mem_elems.mp hy),
        encOf_of_mem (hS.union hT) (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_elems.mp hy)))]
  have eI : (ZFSet.elems (S ∩ T) (Von.HF.inter hS hT)).sum (fun y => 2 ^ encOf (hS.union hT) y)
      = enc (S ∩ T) (Von.HF.inter hS hT) := by
    rw [enc_eq_sum (Von.HF.inter hS hT)]
    exact Finset.sum_congr rfl fun y hy => by
      have hyS : y ∈ S := (ZFSet.mem_inter.mp (ZFSet.mem_elems.mp hy)).1
      rw [encOf_of_mem (Von.HF.inter hS hT) (ZFSet.mem_elems.mp hy),
        encOf_of_mem (hS.union hT) (ZFSet.mem_union.mpr (Or.inl hyS))]
  rw [e1, eI, eS, eT] at hw
  exact hw


/-- **Inclusion–exclusion, solved for the intersection.**  Over a ring, where subtraction is available, the
identity determines the intersection term from the other three:

    Σ_{S ∩ T} w = Σ_S w + Σ_T w − Σ_{S ∪ T} w.

This is the general form the dictionary's `∩` row is an instance of: over `ℕ` the same equation cannot be
*solved* (natural subtraction truncates), which is why inclusion–exclusion must be stated additively there and
becomes a computation only over a ring. -/
theorem sum_inter_eq {α R : Type*} [DecidableEq α] [Ring R] (s t : Finset α) (f : α → R) :
    (s ∩ t).sum f = s.sum f + t.sum f - (s ∪ t).sum f := by
  have h := sum_union_add_sum_inter s t f
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

/-- **Inclusion–exclusion for set cardinality.**  Taking the weight `w ≡ 1` in
`Von.sum_elems_union_add_inter` counts elements:

    |S ∪ T| + |S ∩ T| = |S| + |T|.

This is the classical formula, and it is independent of the Ackermann code — it is the general weighted
identity read at the counting measure, which is the point of having proved the identity at that generality. -/
theorem card_union_add_card_inter (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    (ZFSet.elems (S ∪ T) (hS.union hT)).card + (ZFSet.elems (S ∩ T) (Von.HF.inter hS hT)).card =
      (ZFSet.elems S hS).card + (ZFSet.elems T hT).card := by
  have h := sum_elems_union_add_inter (M := ℕ) hS hT (fun _ => 1)
  simpa [Finset.sum_const, smul_eq_mul] using h


/-! ### The product row: cardinality is multiplicative

The dictionary of `VON-P-002` has every set operation except the Cartesian product.  The product is where the
additive/multiplicative duality shows: the code is additive over *disjoint union*, and cardinality is
multiplicative over the *product*.  With `card_eq_bitIndices_length` identifying cardinality with `popcount`,
the multiplicative law becomes a statement about bit counts. -/

/-- The elements of a product are the Kuratowski pairs of the elements. -/
theorem elems_prod (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    ZFSet.elems (ZFSet.prod S T) (ZFSet.HF.prod hS hT) =
      ((ZFSet.elems S hS).product (ZFSet.elems T hT)).image (fun p => ZFSet.pair p.1 p.2) := by
  ext z
  rw [ZFSet.mem_elems, ZFSet.mem_prod]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨ZFSet.mem_elems.mpr ha, ZFSet.mem_elems.mpr hb⟩, rfl⟩
  · intro hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨a, ZFSet.mem_elems.mp ha, b, ZFSet.mem_elems.mp hb, rfl⟩

/-- **Cardinality is multiplicative**: `|S × T| = |S| · |T|`. -/
theorem card_elems_prod (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    (ZFSet.elems (ZFSet.prod S T) (ZFSet.HF.prod hS hT)).card =
      (ZFSet.elems S hS).card * (ZFSet.elems T hT).card := by
  rw [elems_prod hS hT]
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    have h := ZFSet.pair_inj.mp hab
    exact Prod.ext h.1 h.2)]
  exact Finset.card_product _ _

/-- **The product row of the dictionary**: `popcount (A (S × T)) = popcount (A S) · popcount (A T)`. -/
theorem bitIndices_length_prod (hS : ZFSet.HF S) (hT : ZFSet.HF T) :
    (enc (ZFSet.prod S T) (ZFSet.HF.prod hS hT)).bitIndices.length =
      (enc S hS).bitIndices.length * (enc T hT).bitIndices.length := by
  rw [← card_eq_bitIndices_length (ZFSet.HF.prod hS hT), card_elems_prod hS hT,
    card_eq_bitIndices_length hS, card_eq_bitIndices_length hT]

end Von