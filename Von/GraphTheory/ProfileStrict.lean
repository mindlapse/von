/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ProfileSlack

set_option autoImplicit false

/-!
# The profile bound is unreachable off the chain profiles

`VON-C-000378` proved that the profile bound is attained exactly by the von Neumann numerals, and `VON-C-000379` that the gap is the
cross-level non-edge count. Both have an immediate consequence for fibres with a repeated level: a numeral's profile is `1, 1, …, 1`, so
no tree with two nodes at some level can attain the bound, and its defect is *strictly* positive. Hence the bound bounds a fibre
strictly, and the quantity worth measuring on such a fibre is no longer "is the bound attained" (it is not) but "how far below it the
fibre's maximum lies" — a function of the profile alone.

That is the honest answer to the question `F154b` asked: the bound cannot be the maximum off the chain profiles, and the defect measures
the distance.
-/

@[expose] public section

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The numeral's profile is `0/1` at every level. -/
public theorem profile_numCode_le_one (n h : ℕ) : profile (numCode n) h ≤ 1 := by
  have hprof : profile (numCode n) h = if h ≤ n then 1 else 0 :=
    profile_of_mem_chainLevel (numCode_mem_chainLevel n) h
  rw [hprof]
  split <;> omega

/-- **The bound is strict off the chain profiles**: two nodes at one level rule out attainment. -/
public theorem edgeSum_lt_profileBound_of_profile_two {t h : ℕ} (hh : 2 ≤ profile t h) :
    edgeSum t < profileBound t := by
  have hle : edgeSum t ≤ profileBound t := by
    rw [profileBound_eq]
    exact edgeSum_le_profile_bound t
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hex : ∃ n, t = numCode n := by
      refine (edgeSum_eq_profile_bound_iff t).mp ?_
      rw [profileBound_eq] at heq
      exact heq
    obtain ⟨n, rfl⟩ := hex
    have h1 := profile_numCode_le_one n h
    omega

/-- Consequently the defect is strictly positive off the chain profiles: on such a fibre the bound cannot be reached, and the
non-edge count is the exact distance from the fibre's members to it. -/
public theorem codeNonEdges_pos_of_profile_two {t h : ℕ} (hh : 2 ≤ profile t h) : 0 < codeNonEdges t := by
  have hstrict := edgeSum_lt_profileBound_of_profile_two hh
  have h := codeNonEdges_add_edgeSum t
  omega

end Von
