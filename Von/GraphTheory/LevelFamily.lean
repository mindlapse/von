/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ChainLadder

set_option autoImplicit false

/-!
# The ladder on an abstract level family, and its maximum

`VON-C-000392` characterised the rung-`r` maximisers of the chain ladder by a condition on *levels*: a tree of the chain profile is
described by one child set `S_h ⊆ {0,…,h−1}` per level, and the maximisers are the families that are full except on a computable set of
free pairs. That statement is about families of child sets, not about codes, so it can be stated once, in general, and specialised later.

This module does that. A `LevelFamily` is a function `kids : ℕ → Finset ℕ` whose members at `h` are all `< h` — a DAG graded by level. The
ladder is

    chainCount F 0 h = 1,   chainCount F (r+1) h = Σ_{j ∈ F.kids h} chainCount F r j,   total F r n = Σ_{h ≤ n} chainCount F r h,

which is `VON-C-000390`'s ladder read on levels instead of on codes. Then

* `chainCount_mono` / `total_mono`: the ladder is monotone in each child set (adding a child never decreases a count) — the observation that
  `VON-C-000392` identified as the reason the earlier characterisation attempts failed, now as a lemma;
* `total_le_full`: the *full* family (`kids h = {0,…,h−1}`) maximises every rung, so the maximum of the ladder over all level families of
  height `n` is attained exactly at the full one — the upper half of the characterisation, in general form;
* `chainCount_full : chainCount full r h = h.choose r` and `total_full : total full r n = (n+1).choose (r+1)`: the full family's ladder is the
  binomial ladder, recovering `VON-C-000390`'s numeral values from the abstract statement, via the hockey stick `sum_range_choose`.

The equality case — *which* omissions preserve the maximum, i.e. `VON-C-000392`'s free pairs — is measured but not proved here; `monotone` alone
gives the inequality.
-/

@[expose] public section

namespace Von

/-- A level-indexed child family: the node at level `h` points to the levels in `kids h`, all of them below `h`. -/
public structure LevelFamily where
  /-- The set of levels that the node at level `h` points to. -/
  kids : ℕ → Finset ℕ
  /-- Every child of a node is at a strictly lower level. -/
  kids_lt : ∀ h j, j ∈ kids h → j < h

namespace LevelFamily

variable (F : LevelFamily)

/-- `chainCount F r h` is the number of chains of `r + 1` nodes whose highest level is `h`.

Exposed so that the rung-`0` value is a definitional equality: `levelLadder_zero` (`VON-C-000484`) needs
`chainCount F 0 v = 1` to hold by unfolding, and an exported theorem may only unfold exposed definitions. -/
@[expose] public noncomputable def chainCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, h => (F.kids h).sum (fun j => chainCount r j)

/-- `total F r n` sums the chains of `r + 1` nodes over the levels `0, …, n`. -/
public noncomputable def total (r n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum (fun h => F.chainCount r h)

public theorem chainCount_zero (h : ℕ) : F.chainCount 0 h = 1 := rfl

public theorem chainCount_succ (r h : ℕ) :
    F.chainCount (r + 1) h = (F.kids h).sum (fun j => F.chainCount r j) := rfl

/-- **Weighted chain sums.** `chainSum F w r h` is the total weight of the chains of `r + 1` nodes whose highest level is `h`, each chain weighted by `w` at its
bottom node. `chainCount` is the case `w = 1`, so this is the count made sensitive to what sits at the bottom of a chain (`VON-C-000450`). -/
public noncomputable def chainSum (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, h => w h
  | r + 1, h => (F.kids h).sum (fun j => chainSum w r j)

public theorem chainSum_zero (w : ℕ → ℕ) (h : ℕ) : F.chainSum w 0 h = w h := rfl

public theorem chainSum_succ (w : ℕ → ℕ) (r h : ℕ) :
    F.chainSum w (r + 1) h = (F.kids h).sum (fun j => F.chainSum w r j) := rfl

/-- The ordinary chain count is the weighted sum with constant weight one. -/
public theorem chainCount_eq_chainSum (r h : ℕ) :
    F.chainCount r h = F.chainSum (fun _ => 1) r h := by
  induction r generalizing h with
  | zero => rw [chainCount_zero, chainSum_zero]
  | succ k ih =>
      rw [chainCount_succ, chainSum_succ]
      exact Finset.sum_congr rfl (fun j _ => ih j)

/-- Weighted chain sums are monotone in the weight. -/
public theorem chainSum_mono {w w' : ℕ → ℕ} (hw : ∀ h, w h ≤ w' h) (r : ℕ) :
    ∀ h, F.chainSum w r h ≤ F.chainSum w' r h := by
  induction r with
  | zero => intro h; rw [chainSum_zero, chainSum_zero]; exact hw h
  | succ k ih =>
      intro h
      rw [chainSum_succ, chainSum_succ]
      exact Finset.sum_le_sum (fun j _ => ih j)

/-- Weighted chain sums are additive in the weight. -/
public theorem chainSum_add (w₁ w₂ : ℕ → ℕ) (r : ℕ) :
    ∀ h, F.chainSum (fun u => w₁ u + w₂ u) r h = F.chainSum w₁ r h + F.chainSum w₂ r h := by
  induction r with
  | zero => intro h; rw [chainSum_zero, chainSum_zero, chainSum_zero]
  | succ k ih =>
      intro h
      rw [chainSum_succ, chainSum_succ, chainSum_succ]
      rw [Finset.sum_congr rfl (fun j _ => ih j)]
      exact Finset.sum_add_distrib

/-- **Composition of weighted chain sums.** Weighting a chain `k` levels above its bottom and then running `j` levels down is the same as running `j + k` levels
in one step — the weight only ever reads the bottom node, so the two counts compose. -/
public theorem chainSum_comp (w : ℕ → ℕ) (j k : ℕ) :
    ∀ h, F.chainSum (fun u => F.chainSum w j u) k h = F.chainSum w (j + k) h := by
  induction k with
  | zero =>
      intro h
      rw [chainSum_zero, Nat.add_zero]
  | succ m ih =>
      intro h
      rw [chainSum_succ, Nat.add_succ, chainSum_succ]
      exact Finset.sum_congr rfl (fun j' _ => ih j')

/-- A constant weight multiplies the ordinary chain count. -/
public theorem chainSum_const (c r h : ℕ) :
    F.chainSum (fun _ => c) r h = c * F.chainCount r h := by
  induction r generalizing h with
  | zero => rw [chainSum_zero, chainCount_zero, Nat.mul_one]
  | succ k ih =>
      rw [chainSum_succ, chainCount_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => ih j)


/-- **Monotonicity of the ladder in the child sets.** Enlarging any child set never decreases a chain count. -/
public theorem chainCount_mono {F G : LevelFamily} (hsub : ∀ h, F.kids h ⊆ G.kids h) (r : ℕ) :
    ∀ h, F.chainCount r h ≤ G.chainCount r h := by
  induction r with
  | zero => intro h; rw [chainCount_zero, chainCount_zero]
  | succ r ih =>
      intro h
      rw [chainCount_succ, chainCount_succ]
      calc (F.kids h).sum (fun j => F.chainCount r j)
          ≤ (F.kids h).sum (fun j => G.chainCount r j) := Finset.sum_le_sum (fun j _ => ih j)
        _ ≤ (G.kids h).sum (fun j => G.chainCount r j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (hsub h) (fun j _ _ => Nat.zero_le _)

/-- Monotonicity of the ladder totals. -/
public theorem total_mono {F G : LevelFamily} (hsub : ∀ h, F.kids h ⊆ G.kids h) (r n : ℕ) :
    F.total r n ≤ G.total r n := by
  refine Finset.sum_le_sum (fun h _ => ?_)
  exact chainCount_mono hsub r h

/-- The full level family: every node points to every lower level. -/
public def full : LevelFamily where
  kids h := Finset.range h
  kids_lt := by
    intro h j hj
    exact Finset.mem_range.mp hj

@[simp] public theorem full_kids (h : ℕ) : full.kids h = Finset.range h := rfl

/-- Every level family is contained in the full one. -/
public theorem kids_subset_full (h : ℕ) : F.kids h ⊆ full.kids h := by
  intro j hj
  rw [full_kids]
  exact Finset.mem_range.mpr (F.kids_lt h j hj)

/-- **The full family maximises every rung.** The upper half of `VON-C-000392`'s characterisation, for an arbitrary level family. -/
public theorem total_le_full (r n : ℕ) : F.total r n ≤ full.total r n :=
  total_mono (kids_subset_full F) r n

/-- The full family's chain counts are binomial coefficients. -/
public theorem chainCount_full (r h : ℕ) : (full : LevelFamily).chainCount r h = h.choose r := by
  induction r generalizing h with
  | zero => rw [chainCount_zero]; exact (Nat.choose_zero_right h).symm
  | succ r ih =>
      rw [chainCount_succ, full_kids]
      rw [Finset.sum_congr rfl (fun j _ => ih j)]
      exact sum_range_choose h r

/-- **The full family's ladder is the binomial ladder** of `VON-C-000390`, now without passing through codes. -/
public theorem total_full (r n : ℕ) : (full : LevelFamily).total r n = (n + 1).choose (r + 1) := by
  rw [total]
  rw [Finset.sum_congr rfl (fun h _ => chainCount_full r h)]
  exact sum_range_choose (n + 1) r

end LevelFamily

end Von
