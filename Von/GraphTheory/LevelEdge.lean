/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.LevelFull

set_option autoImplicit false

/-!
# Adding one edge, and what it strictly buys

`VON-C-000399`'s hard direction and `VON-C-000401`'s obstruction both turn on the same operation: take a family and add the single missing edge `j → h`.
This module makes that operation explicit (`addEdge`) and computes its effect on the ladder exactly:

    chainCount (addEdge F h j) (k+1) h = chainCount F (k+1) h + chainCount F k j,

so **adding an edge strictly raises the count at `h` exactly when `j` already carries a chain below it** — i.e. exactly when the new edge is *live* in the
sense of `VON-C-000401`. That is the "live omission costs something" half of the maximality argument, stated for arbitrary families with no profile, no level
function and no maximality hypothesis.

The companion lemma `chainCount_addEdge_of_lt` is what makes the computation work: below the modified node `h`, nothing changes.
-/

@[expose] public section

namespace Von

namespace LevelFamily

variable (F : LevelFamily)

/-- **Add the single edge `j → h`.** Requires `j < h`, so the result is still a `LevelFamily`. -/
public def addEdge (h j : ℕ) (hjlt : j < h) : LevelFamily where
  kids v := if v = h then insert j (F.kids v) else F.kids v
  kids_lt := by
    intro v u hu
    by_cases hv : v = h
    · rw [if_pos hv] at hu
      rcases Finset.mem_insert.mp hu with heq | hu'
      · rw [heq, hv]
        exact hjlt
      · exact F.kids_lt v u hu'
    · rw [if_neg hv] at hu
      exact F.kids_lt v u hu

@[simp] public theorem addEdge_kids (h j : ℕ) (hjlt : j < h) (v : ℕ) :
    (addEdge F h j hjlt).kids v = if v = h then insert j (F.kids v) else F.kids v := rfl

@[simp] public theorem addEdge_kids_self (h j : ℕ) (hjlt : j < h) :
    (addEdge F h j hjlt).kids h = insert j (F.kids h) := by
  rw [addEdge_kids, if_pos rfl]

public theorem addEdge_kids_of_ne {h j v : ℕ} (hjlt : j < h) (hv : v ≠ h) :
    (addEdge F h j hjlt).kids v = F.kids v := by
  rw [addEdge_kids, if_neg hv]

/-- **Below the modified node nothing changes.** For `v < h`, the ladder up to `v` is untouched by adding `j → h`. -/
public theorem chainCount_addEdge_of_lt {h j : ℕ} (hjlt : j < h) (k : ℕ) :
    ∀ {v : ℕ}, v < h → (addEdge F h j hjlt).chainCount k v = F.chainCount k v := by
  induction k with
  | zero => intro v _; rw [chainCount_zero, chainCount_zero]
  | succ k ih =>
      intro v hv
      rw [chainCount_succ, chainCount_succ]
      have hkid : (addEdge F h j hjlt).kids v = F.kids v := addEdge_kids_of_ne F hjlt (by omega)
      rw [hkid]
      exact Finset.sum_congr rfl (fun x hx => ih (show x < h from by
        have := F.kids_lt v x hx
        omega))

/-- **The exact effect of adding one edge**: at the modified node, the new count is the old plus what `j` already carries. -/
public theorem chainCount_addEdge_self {h j : ℕ} (hjlt : j < h) (hj : j ∉ F.kids h) (k : ℕ) :
    (addEdge F h j hjlt).chainCount (k + 1) h = F.chainCount (k + 1) h + F.chainCount k j := by
  rw [chainCount_succ, addEdge_kids_self, Finset.sum_insert hj, chainCount_succ]
  rw [chainCount_addEdge_of_lt F hjlt k hjlt]
  rw [Finset.sum_congr rfl (fun x hx => chainCount_addEdge_of_lt F hjlt k (F.kids_lt h x hx))]
  omega

/-- **A live omission is load-bearing.** If the missing edge `j → h` would complete at least one new chain — `j` carries a chain below it — then adding it
strictly increases the rung-`(k+1)` count at `h`. This is the "live" case of `VON-C-000401` in general form: no profile, no level function, no maximality. -/
public theorem chainCount_addEdge_lt {h j : ℕ} (hjlt : j < h) (hj : j ∉ F.kids h) {k : ℕ}
    (hpos : 0 < F.chainCount k j) :
    F.chainCount (k + 1) h < (addEdge F h j hjlt).chainCount (k + 1) h := by
  rw [chainCount_addEdge_self F hjlt hj k]
  omega

/-- The same statement at the level of totals: adding a live edge inside the height bound strictly raises the total. -/
public theorem total_addEdge_lt {h j n : ℕ} (hjlt : j < h) (hj : j ∉ F.kids h) (hn : h ≤ n) {k : ℕ}
    (hpos : 0 < F.chainCount k j) :
    F.total (k + 1) n < (addEdge F h j hjlt).total (k + 1) n := by
  have hsub : ∀ v, F.kids v ⊆ (addEdge F h j hjlt).kids v := by
    intro v u hu
    rw [addEdge_kids]
    by_cases hv : v = h
    · rw [if_pos hv]
      exact Finset.subset_insert _ _ hu
    · rw [if_neg hv]
      exact hu
  rw [total, total]
  exact Finset.sum_lt_sum (fun v _ => chainCount_mono hsub (k + 1) v)
    ⟨h, Finset.mem_range.mpr (by omega), chainCount_addEdge_lt F hjlt hj hpos⟩

/-- The family is contained in any single-edge extension of it. -/
public theorem kids_subset_addEdge {h j : ℕ} (hjlt : j < h) (v : ℕ) :
    F.kids v ⊆ (addEdge F h j hjlt).kids v := by
  intro u hu
  rw [addEdge_kids]
  by_cases hv : v = h
  · rw [if_pos hv]
    exact Finset.subset_insert _ _ hu
  · rw [if_neg hv]
    exact hu

/-- **Maximality excludes live omissions.** If `F` maximises the rung-`(k+1)` total among its pointwise extensions, then it contains every edge that would
complete a chain: an omitted `j → h` with `j` carrying a chain below it would be refuted by adding the edge (`chainCount_addEdge_lt`).

This is case (a) of the maximality programme (`VON-C-000401`'s *live* case) — what remains is the *dead* case, where the edge must first be made live by
repairing connectivity inside the profile. -/
public theorem maximal_no_live_omission {h j n k : ℕ} (hjlt : j < h) (hj : j ∉ F.kids h) (hn : h ≤ n)
    (hpos : 0 < F.chainCount k j)
    (hmax : ∀ (G : LevelFamily), (∀ v, F.kids v ⊆ G.kids v) → G.total (k + 1) n ≤ F.total (k + 1) n) :
    False := by
  have hgt := total_addEdge_lt F hjlt hj hn hpos
  have hle := hmax (addEdge F h j hjlt) (kids_subset_addEdge F hjlt)
  omega

/-- **A live edge keeps the family inside the level-relative full family.** Adding `j → h` to `F` stays below `levelFull lvl`, because `j` is itself a lower-level
node of `h`. -/
public theorem addEdge_subset_levelFull {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    {h j : ℕ} (hjlt : j < h) (hlvlj : lvl j < lvl h) (v : ℕ) :
    (addEdge F h j hjlt).kids v ⊆ (levelFull lvl).kids v := by
  intro u hu
  rw [addEdge_kids] at hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
  · by_cases hv : v = h
    · rw [if_pos hv] at hu
      rcases Finset.mem_insert.mp hu with heq | hu'
      · rw [heq, hv]; exact hjlt
      · exact F.kids_lt v u hu'
    · rw [if_neg hv] at hu
      exact F.kids_lt v u hu
  · by_cases hv : v = h
    · rw [if_pos hv] at hu
      rcases Finset.mem_insert.mp hu with heq | hu'
      · rw [heq, hv]; exact hlvlj
      · exact hlvl v u hu'
    · rw [if_neg hv] at hu
      exact hlvl v u hu

/-- **A live omission puts a family strictly below the level maximum.** If `F` omits `j → h` and `j` already carries a chain of `k + 1` nodes, then adding the edge
is a legal step inside `levelFull lvl` that strictly raises the total — so `F` cannot attain the level maximum.

This is `maximal_no_live_omission` in the graded vocabulary: the comparison class is `levelFull lvl` itself, not all pointwise extensions. -/
public theorem total_lt_levelFull_of_live {lvl : ℕ → ℕ} (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v)
    {h j n : ℕ} (hjlt : j < h) (hj : j ∉ F.kids h) (hlvlj : lvl j < lvl h) (hn : h ≤ n) {k : ℕ}
    (hpos : 0 < F.chainCount k j) :
    F.total (k + 1) n < (levelFull lvl).total (k + 1) n := by
  have h1 := total_addEdge_lt F hjlt hj hn hpos
  have h2 := total_mono (F := addEdge F h j hjlt) (G := levelFull lvl)
    (addEdge_subset_levelFull F hlvl hjlt hlvlj) (k + 1) n
  omega

/-- **Attaining the level maximum forbids live omissions** — the graded contrapositive, stated as the exact corollary the plateau needs. -/
public theorem levelFull_attains_no_live_omission {lvl : ℕ → ℕ}
    (hlvl : ∀ v u, u ∈ F.kids v → lvl u < lvl v) {h j n k : ℕ} (hjlt : j < h) (hj : j ∉ F.kids h)
    (hlvlj : lvl j < lvl h) (hn : h ≤ n) (hpos : 0 < F.chainCount k j)
    (hmax : F.total (k + 1) n = (levelFull lvl).total (k + 1) n) : False := by
  have := total_lt_levelFull_of_live F hlvl hjlt hj hlvlj hn hpos
  omega

end LevelFamily

end Von
