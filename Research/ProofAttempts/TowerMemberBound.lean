TOMBSTONE — superseded. This file re-derived `RankTower.card_le_tower_of_rank_le` under the name
`card_mem_le_EncTower`; the library already had the theorem. Promoted (as the contrapositive only)
to `Von/SetTheory/TowerMember.lean`. Kept as evidence of the duplication; see VON-C-000362.

import Von.SetTheory.RankTower
import Von.SetTheory.HF

/-! : a hereditarily finite set has at most `EncTower r` members, all of rank below `r`. -/

namespace Von

theorem card_mem_le_EncTower {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x ≤ (r : Ordinal.{u})) :
    Nat.card {y : ZFSet.{u} // y ∈ x} ≤ EncTower r := by
  haveI : Finite {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (r : Ordinal.{u})} :=
    Finite.of_equiv _ (hfRankLtEquivFin r).symm
  have hinj : Function.Injective
      (fun p : {y : ZFSet.{u} // y ∈ x} =>
        (⟨p.1, hx.mem p.2, lt_of_lt_of_le (ZFSet.rank_lt_of_mem p.2) hr⟩ :
          {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (r : Ordinal.{u})})) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun p => p.1) hab)
  have h1 : Nat.card {y : ZFSet.{u} // y ∈ x}
      ≤ Nat.card {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (r : Ordinal.{u})} :=
    Nat.card_le_card_of_injective _ hinj
  rwa [card_hfRankLt] at h1

end Von