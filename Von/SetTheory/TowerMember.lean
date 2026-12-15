module

public import Von.SetTheory.RankTower
public import Von.SetTheory.HF


universe u
set_option autoImplicit false

/-!
# How many members a set can have, by rank

. The counting theorem itself is **`RankTower.card_le_tower_of_rank_le`** (rank `≤ k` gives at most `EncTower k` members, attained by the
full power set of the lower stratum).  This module adds only its contrapositive, which is the form depth questions use: a set with more than
`EncTower r` members has rank strictly above `r`.

An earlier version of this module **re-derived** `card_le_tower_of_rank_le` under the name `card_mem_le_EncTower`, with the same injection and the same
`hfRankLtEquivFin` instance, because a grep for `EncTower` filtered on declaration keywords missed the existing theorem's multi-line signature.  That
duplicate was removed: the library already had the result.
-/

namespace Von

/-- **Members force rank.**  A set with more than `EncTower r` members has rank strictly above `r`.

Contrapositive of `RankTower.card_le_tower_of_rank_le`, in the shape depth questions take: a count is known and a depth is wanted.  Reading the tower
`1, 2, 4, 16, 65536` off: more than 4 members forces rank ≥ 4, more than 16 forces rank ≥ 5. -/
public theorem lt_rank_of_EncTower_lt_card {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (h : EncTower r < (ZFSet.elems x hx).card) : (r : Ordinal.{u}) < ZFSet.rank x := by
  by_contra hle
  push_neg at hle
  exact absurd h (not_lt.2 (card_le_tower_of_rank_le hx hle))

end Von
