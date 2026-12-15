/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.EdgeCountTransport
public import Von.SetTheory.RankTower


universe u
set_option autoImplicit false

/-!
# The height of a code is the rank of its set

`VON-P-003` proves that the height of the membership graph equals the rank (`height = rank`); `VON-C-000323` uses ranks to count
cross-level pairs on the set side, and the code layer uses heights to count them (`ProfileSlack`).  The two counts are the same count
only if `H (enc x) = rank x`, and that equality was missing from the library — it is the lemma that blocks transporting the defect
identity (`VON-C-000379`) to sets.

The proof is induction on the numeral value of the rank: the height of a code is the sup of its children's heights plus one
(`sup_kids`), children of `enc x` are the codes of `x`'s members (`kids_enc`, `mem_codes`), and a member's rank is smaller than `x`'s
(`rank_lt_of_mem`).  The extraction of a natural rank from "rank < ω" is the library's existing idiom `Ordinal.lt_omega0.mp`.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- **The height of the Ackermann code is the rank of the set.**  Stated in the library's rank-as-natural form, since `HF` gives
`rank x < ω` and every use in this programme has a numeral in hand. -/
public theorem height_enc_of_rank {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : H (enc x hx) = r := by
  revert x
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro x hx hr
      have hsup : H (enc x hx) = (codes hx).sup (fun c => H c + 1) := by
        rw [← kids_enc, sup_kids]
      -- every member's rank is a smaller natural
      have hstep : ∀ (y : ZFSet.{u}) (hy : y ∈ x),
          ∃ r', r' < r ∧ H (enc y (hx.mem hy)) = r' ∧ ZFSet.rank y = (r' : Ordinal.{u}) := by
        intro y hy
        obtain ⟨r', hr'⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega (hx.mem hy))
        have hlt : r' < r := by
          have h1 : (r' : Ordinal.{u}) < (r : Ordinal.{u}) := by
            rw [← hr', ← hr]
            exact ZFSet.rank_lt_of_mem hy
          exact_mod_cast h1
        exact ⟨r', hlt, ih r' hlt (x := y) (hx.mem hy) hr', hr'⟩
      refine le_antisymm ?_ ?_
      · rw [hsup]
        refine Finset.sup_le (fun c hc => ?_)
        obtain ⟨y, hy, hyf, hcy⟩ := mem_codes.mp hc
        obtain ⟨r', hlt, hH, -⟩ := hstep y hy
        have hH' : H (enc y hyf) = r' := by
          rw [enc_proof_irrel hyf (hx.mem hy)]
          exact hH
        rw [← hcy, hH']
        omega
      · have hrank : ZFSet.rank x ≤ (H (enc x hx) : Ordinal.{u}) := by
          refine ZFSet.rank_le_iff.mpr (fun y hy => ?_)
          obtain ⟨r', hlt, hH, hry⟩ := hstep y hy
          have hkid : enc y (hx.mem hy) ∈ kids (enc x hx) := by
            rw [kids_enc]
            exact mem_codes.mpr ⟨y, hy, hx.mem hy, rfl⟩
          have hltH : H (enc y (hx.mem hy)) < H (enc x hx) :=
            locallyFiniteHeight_lt (hwf := kids_wf) hkid
          rw [hry, ← hH]
          exact_mod_cast hltH
        rw [hr] at hrank
        exact_mod_cast hrank

end Von
