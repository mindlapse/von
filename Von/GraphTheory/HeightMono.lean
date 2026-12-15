/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.InternedTree
public import Von.SetTheory.RankTower

set_option autoImplicit false

/-!
# The numeric order of codes bounds their height

`VON-C-000413` measured, on 20,001 codes, that the interned height `H = locallyFiniteHeight kids` is monotone in the code order and never exceeds the code. Both
are encoding-level statements of the kind this programme looks for: a structural fact about trees that becomes an inequality about numbers. This module proves
them.

The mechanism is the **top child**. `maxKid t` is the highest bit of `t` (the largest element of `kids t`), and:

* `maxKid_lt_two_pow` — `t < 2 ^ (maxKid t + 1)`, because `t` is the sum of `2 ^ i` over its children and every child bit is at most the top one;
* `le_maxKid` / `maxKid_mem` — the top child is a child, and every child is below it;
* `maxKid_mono` — `a ≤ b → maxKid a ≤ maxKid b`. This is the only place where the order of the *numbers* enters, and it enters through
  `2 ^ (maxKid b + 1) > b ≥ a ≥ 2 ^ (maxKid a)`: a bigger number cannot have a strictly smaller top bit.
* `height_eq_maxKid_add_one` — the height is `H` of the top child plus one, once `H` is known to be monotone on that child set;
* `height_mono_code`, `height_le_self` — the two claims, by strong induction.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The largest child of a code: its highest bit.  Written with `max'` rather than `sup` so that membership in the child set is immediate in both directions. -/
public noncomputable def maxKid (t : ℕ) : ℕ :=
  if h : (kids t).Nonempty then (kids t).max' h else 0

/-- A code is the sum of `2 ^ i` over its children — the binary expansion, read on `kids`. -/
public theorem kids_sum_two_pow (t : ℕ) : (kids t).sum (fun i => 2 ^ i) = t := by
  rw [kids]
  exact Finset.sum_toFinset_bitIndices_two_pow t

/-- A non-zero code has a child. -/
public theorem kids_nonempty_of_ne_zero {t : ℕ} (ht : t ≠ 0) : (kids t).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  apply ht
  rw [← kids_sum_two_pow t, h]
  simp

/-- The top child is above every child. -/
public theorem le_maxKid {i t : ℕ} (h : i ∈ kids t) : i ≤ maxKid t := by
  rw [maxKid]
  split_ifs with hne
  · exact Finset.le_max' _ i h
  · exact absurd ⟨i, h⟩ hne

/-- The top child is a child. -/
public theorem maxKid_mem {t : ℕ} (ht : t ≠ 0) : maxKid t ∈ kids t := by
  rw [maxKid]
  split_ifs with hne
  · exact Finset.max'_mem _ hne
  · exact absurd (kids_nonempty_of_ne_zero ht) hne

/-- **A code is below `2 ^ (top child + 1)`**: every child bit is at most the top one, so the binary sum cannot reach the next power of two. -/
public theorem maxKid_lt_two_pow (t : ℕ) : t < 2 ^ (maxKid t + 1) := by
  have hmain : (kids t).sum (fun i => 2 ^ i) < 2 ^ (maxKid t + 1) := by
    have hsub : kids t ⊆ Finset.range (maxKid t + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_maxKid hi))
    have h1 : (kids t).sum (fun i => 2 ^ i) ≤ ∑ i ∈ Finset.range (maxKid t + 1), 2 ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
    have h2 : ∑ i ∈ Finset.range (maxKid t + 1), 2 ^ i = 2 ^ (maxKid t + 1) - 1 := by
      have h3 := Nat.geomSum_eq (m := 2) (by norm_num) (maxKid t + 1)
      simpa using h3
    have h4 : 1 ≤ 2 ^ (maxKid t + 1) := Nat.one_le_two_pow
    omega
  rwa [kids_sum_two_pow] at hmain

/-- **The top child is monotone in the code.** A larger number cannot have a strictly smaller highest bit. -/
public theorem maxKid_mono {a b : ℕ} (h : a ≤ b) : maxKid a ≤ maxKid b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [maxKid, kids]
    simp
  by_contra hcon
  have h1 : maxKid b + 1 ≤ maxKid a := by omega
  have h2 : 2 ^ (maxKid b + 1) ≤ 2 ^ maxKid a := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : 2 ^ maxKid a ≤ a := Nat.two_pow_le_of_mem_bitIndices (by simpa [kids] using maxKid_mem ha)
  have h4 : b < 2 ^ (maxKid b + 1) := maxKid_lt_two_pow b
  omega

/-- **The height is the top child's height plus one**, given monotonicity on the child set. -/
public theorem height_eq_maxKid_add_one {t : ℕ} (ht : t ≠ 0)
    (hkids : ∀ c ∈ kids t, H c ≤ H (maxKid t)) : H t = H (maxKid t) + 1 := by
  have hstep : (kids t).sup (fun c => H c + 1) = H t := sup_kids t
  rw [← hstep]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun c hc => ?_
    have := hkids c hc
    omega
  · have hmem : maxKid t ∈ kids t := maxKid_mem ht
    have := Finset.le_sup (f := fun c => H c + 1) hmem
    simpa using this

/-- **The interned height is monotone in the code.** If `a ≤ b` then `H a ≤ H b` — numeric comparison of Ackermann codes bounds the height of the sets they code.

`VON-C-000413` measured this with zero failures on 20,001 codes; this is the proof. The induction needs the top child of the *larger* code, which is below `b`
(`kid_lt`), so the induction hypothesis applies to both top children. -/
public theorem height_mono_code : ∀ b a : ℕ, a ≤ b → H a ≤ H b := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro a hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    rcases eq_or_ne a 0 with rfl | ha
    · have h0 : H 0 = 0 := by
        rw [codeHeight_eq_zero_iff]
        simp [kids]
      rw [h0]
      exact Nat.zero_le _
    rcases eq_or_ne b 0 with rfl | hb
    · omega
    have hbk : maxKid b < b := kid_lt (maxKid_mem hb)
    have hka : maxKid a < b := lt_of_le_of_lt (maxKid_mono (le_of_lt hlt)) hbk
    have hk_a : ∀ c ∈ kids a, H c ≤ H (maxKid a) := by
      intro c hc
      exact ih (maxKid a) hka c (le_maxKid hc)
    have hk_b : ∀ c ∈ kids b, H c ≤ H (maxKid b) := by
      intro c hc
      exact ih (maxKid b) hbk c (le_maxKid hc)
    have e_a := height_eq_maxKid_add_one ha hk_a
    have e_b := height_eq_maxKid_add_one hb hk_b
    have hm : H (maxKid a) ≤ H (maxKid b) := ih (maxKid b) hbk (maxKid a) (maxKid_mono (le_of_lt hlt))
    omega

/-- **A code bounds its own height.** -/
public theorem height_le_self : ∀ t : ℕ, H t ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · have h0 : H 0 = 0 := by
        rw [codeHeight_eq_zero_iff]
        simp [kids]
      rw [h0]
    have hstep : (kids t).sup (fun c => H c + 1) = H t := sup_kids t
    rw [← hstep]
    refine Finset.sup_le fun c hc => ?_
    have h1 : H c ≤ c := ih c (kid_lt hc)
    have h2 : c + 1 ≤ t := by
      have := kid_lt hc
      omega
    omega


/-! ## The level classes are already in the library

A first draft of this file proved, from scratch, that `H t ≤ k ↔ t < EncTower (k + 1)` and the interval form `H t = k ↔ EncTower k ≤ t < EncTower (k + 1)`, and
introduced a second copy of the tower under the name `tower`. Both were mistakes, found by reading `Von/SetTheory/RankTower.lean` afterwards:

* `Von.EncTower` **is** the tower, and that module already proves `EncTower_le_enc`, `enc_lt_EncTower_succ_aux`, `EncTower_le_enc_lt` and `EncTower_rank_tight`
  (`VON-C-000006`);
* `Von.rank_decAux_lt_iff` already states the level-class criterion in full — "`n` is the code of a set of rank below `r` exactly when `n < EncTower r`" — which,
  composed with `height_enc_of_rank`, is the `H`-form above. Its own docstring even draws the counting corollary ("exactly `EncTower r` hereditarily finite sets of
  rank below `r`").

Nothing of that is retained: the duplicate definition and the duplicate theorems have been removed rather than left beside the originals. What this module contributes
is the **independent route** — the top child `maxKid` and the monotonicity it yields — which is new infrastructure (`maxKid` is the encoding's highest bit, and
`maxKid_mono` is the only step where arithmetic on codes enters) and an independent check on `VON-C-000006`. It is a check, not a discovery.

The lesson is the one `AGENTS.md` states and this session ignored: search `SetTheory/` as well as `GraphTheory/` before proving. `TheoremIndex.py find` would have
shown both. -/

end Von
