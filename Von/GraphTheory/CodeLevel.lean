/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.ChainLadder
public import Von.SetTheory.RankTower
public import Von.GraphTheory.HeightMono
public import Von.GraphTheory.HeightRank
public import Von.GraphTheory.ChainFibre
public import Von.GraphTheory.LevelDeficit

set_option autoImplicit false

/-!
# The code ladder as a level family

`codeChainCount r v` counts the chains of `r + 1` nodes topped at `v` in the interned-tree encoding, recursively over `kids v` — the same
recursion as `LevelFamily.chainCount`. So the code layer *is* a level family, and the ladder machinery applies to it directly:

* `codeFamily_chainCount` — the identification `codeFamily.chainCount r v = codeChainCount r v`;
* `height_kid_lt` — a child's height is strictly smaller, so the code layer sits inside the **level-full** family of its height;
* `codeChainCount_le_levelFull` — every code rung count is bounded by the level-full rung count at the same top;
* `codeFamily_total_eq_iff` — the code ladder attains that bound exactly when no full chain carries a missing edge.

## Why this matters

`VON-C-000411` characterised the plateau (`F` attaining the level maximum) by a **gap condition**, and `VON-C-000413` showed that condition
reaches only rungs `r ≤ 4` on codes: it needs every level inside `{0, …, n}` to be occupied, and the least code of height `k` grows like a tower
(`0, 1, 2, 4, 16, 65536, …`). The chain form of the plateau (`VON-C-000417`, `total_eq_iff_forall_not_hasMissingEdge`) needs **only the
grading** — and the grading of the code layer is `height_kid_lt`. So the plateau question is well posed on the code layer at *every* rung, which
is what `codeFamily_total_eq_iff` states, and the earlier occupancy obstruction is bypassed rather than worked around.

`codeChainTotal` sums over `closure t` while `codeFamily.total` sums over `{0, …, n}`; they are different objects and are deliberately not
identified here. The per-top statement `codeChainCount_le_levelFull` is the one that transfers without a support argument.
-/

namespace Von

open LevelFamily

/-- The code layer's height, as in `InternedTree`. -/
local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- The code layer as a `LevelFamily`: the children of a code are its set bits, and a child's code is smaller. -/
@[expose] public def codeFamily : LevelFamily where
  kids := kids
  kids_lt := fun _ _ hj => kid_lt hj

@[simp] public theorem codeFamily_kids (v : ℕ) : codeFamily.kids v = kids v := rfl

/-- **A child's height is strictly smaller.** The code of a node is the code of its children's set, and its height is one more than the largest
child height (`height_code`), so every child is strictly lower. This is the grading the whole level-full machinery needs. -/
public theorem height_kid_lt {c t : ℕ} (hc : c ∈ kids t) : H c < H t := by
  have ht : H t = (kids t).sup (fun c => H c + 1) := by
    conv_lhs => rw [← code_kids t]
    exact height_code (kids t)
  have hle := Finset.le_sup (f := fun c => H c + 1) hc
  omega

/-- The code family sits inside the level-full family of its height: `u ∈ kids v` forces `u < v` (kid_lt) and `H u < H v` (height_kid_lt),
which is exactly the membership condition of `levelFull H`. -/
public theorem codeFamily_subset_levelFull (v : ℕ) : codeFamily.kids v ⊆ (levelFull H).kids v := by
  intro u hu
  rw [codeFamily_kids] at hu
  rw [levelFull_kids, Finset.mem_filter]
  exact ⟨Finset.mem_range.mpr (kid_lt hu), height_kid_lt hu⟩

/-- **The code ladder is the chain ladder of a level family.** Both recursions are `0 ↦ 1`, `r+1 ↦ Σ over kids`, so the identification is
immediate once the kids agree. -/
public theorem codeFamily_chainCount (r v : ℕ) : codeFamily.chainCount r v = codeChainCount r v := by
  induction r generalizing v with
  | zero => rw [chainCount_zero, codeChainCount_zero]
  | succ r ih =>
      rw [chainCount_succ, codeChainCount_succ, codeFamily_kids]
      exact Finset.sum_congr rfl (fun u _ => ih u)

/-- **Every code rung count is bounded by the level-full rung count at the same top.** The bound is attained exactly when no chain that the
level-full family allows carries a missing edge (`codeFamily_total_eq_iff`, and per top by the same argument). -/
public theorem codeChainCount_le_levelFull (r v : ℕ) :
    codeChainCount r v ≤ (levelFull H).chainCount r v := by
  rw [← codeFamily_chainCount r v]
  exact chainCount_mono (fun v => codeFamily_subset_levelFull v) r v

/-- Summed form of `codeChainCount_le_levelFull`: the code layer's rung-`r` total over `{0, …, n}` is bounded by the level-full family's. -/
public theorem codeFamily_total_le (r n : ℕ) :
    codeFamily.total r n ≤ (levelFull H).total r n :=
  total_le_levelFull codeFamily (fun v u hu => height_kid_lt (by rwa [codeFamily_kids] at hu)) r n

/-- **The plateau on the code layer, at every rung.** The code ladder attains the level maximum exactly when no chain the level-full family
allows carries an edge the code layer omits. Unlike the gap form of `VON-C-000411`, this needs no occupancy hypothesis, so the obstruction of
`VON-C-000413` (occupancy fails above level 4 on codes) does not apply. -/
public theorem codeFamily_total_eq_iff (r n : ℕ) :
    codeFamily.total r n = (levelFull H).total r n ↔
      ∀ v ≤ n, ∀ s ∈ (levelFull H).chains r v, ¬ codeFamily.HasMissingEdge s :=
  total_eq_iff_forall_not_hasMissingEdge (F := codeFamily) (r := r) (n := n)
    (fun v u hu => height_kid_lt (by rwa [codeFamily_kids] at hu))

/-! ## The height of the first codes

`locallyFiniteHeight` is noncomputable, so these are derived from `height_code` (`H (code s) = s.sup (fun c => H c + 1)`) and
`code_singleton` rather than evaluated. They are what turns the shortfall of `VON-C-000428` into a theorem for every bound, instead of a
measurement up to `n = 2000`. -/

public theorem height_zero : H 0 = 0 := height_eq_zero_iff.mpr rfl

public theorem height_one : H 1 = 1 := by
  have h : (1 : ℕ) = code {0} := by rw [code_singleton]; norm_num
  nth_rewrite 1 [h]
  rw [height_code]
  simp [height_zero]

public theorem height_two : H 2 = 2 := by
  have h : (2 : ℕ) = code {1} := by rw [code_singleton]; norm_num
  nth_rewrite 1 [h]
  rw [height_code]
  simp [height_one]

public theorem height_four : H 4 = 3 := by
  have h : (4 : ℕ) = code {2} := by rw [code_singleton]; norm_num
  nth_rewrite 1 [h]
  rw [height_code]
  simp [height_two]

/-- The code children of `4 = 2^2` are the single node `2`. -/
public theorem kids_four : kids 4 = {2} := by
  have h : (4 : ℕ) = code {2} := by rw [code_singleton]; norm_num
  rw [h, kids_code]

/-- **The first level the encoding omits.** `4 = 2^2` has the single code child `2`, but its height is `3`, so `0`, `1` and `2` are all lower and
smaller and therefore children in the level-full family. The code layer is not the level-full family, and `4` is where the difference first
shows. -/
public theorem levelFull_kids_four_subset : ({0, 1, 2} : Finset ℕ) ⊆ (levelFull H).kids 4 := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rw [levelFull_kids, Finset.mem_filter]
  rcases hu with rfl | rfl | rfl
  · exact ⟨by norm_num, by rw [height_four, height_zero]; norm_num⟩
  · exact ⟨by norm_num, by rw [height_four, height_one]; norm_num⟩
  · exact ⟨by norm_num, by rw [height_four, height_two]; norm_num⟩

/-- The level-full family counts at least three chains through `4` at rung 1, one per child in `{0,1,2}`. -/
public theorem three_le_levelFull_chainCount_one_four : 3 ≤ (levelFull H).chainCount 1 4 := by
  have hcard : 3 ≤ ((levelFull H).kids 4).card := by
    have h := Finset.card_le_card levelFull_kids_four_subset
    simpa using h
  rw [chainCount_succ]
  simp only [chainCount_zero]
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  exact hcard

/-- At `4` the code ladder counts one chain where the level-full family counts at least three. -/
public theorem codeChainCount_one_four_lt : codeChainCount 1 4 < (levelFull H).chainCount 1 4 := by
  rw [show codeChainCount 1 4 = 1 by simp [codeChainCount_succ, codeChainCount_zero, kids_four]]
  exact lt_of_lt_of_le (by norm_num) three_le_levelFull_chainCount_one_four

/-- **The code ladder never attains the level maximum at rung 1.** For every bound `n ≥ 4` the totals differ. Together with
`codeChainCount_le_levelFull` — which says the code side can never exceed — this makes the non-maximality of `von-e-218` a theorem for all `n`,
not a measurement up to `2000`. -/
public theorem codeFamily_total_one_lt (n : ℕ) (hn : 4 ≤ n) :
    codeFamily.total 1 n < (levelFull H).total 1 n := by
  unfold LevelFamily.total
  refine Finset.sum_lt_sum ?_ ⟨4, Finset.mem_range.mpr (by omega), ?_⟩
  · intro v _
    rw [codeFamily_chainCount]
    exact codeChainCount_le_levelFull 1 v
  · rw [codeFamily_chainCount]
    exact codeChainCount_one_four_lt

/-! ## Rungs 2 and 3 at the same top

The single top `4` separates three rungs, not one. The code side is forced — `4` has the single child `2`, `2` the single child `1`, `1` the single child
`0` — so `codeChainCount r 4 = 1` for `r = 1, 2, 3`; the level-full side has four children and counts `4`, `5`, `2`. So `D(r) > 0` at every rung the
encoding can reach at this bound, from one witness (`VON-C-000429`).
-/

/-- Membership in the level-full family, in the form every witness below uses. -/
public theorem mem_levelFull_kids (h u : ℕ) (hu : u < h) (hH : H u < H h) : u ∈ (levelFull H).kids h := by
  rw [levelFull_kids, Finset.mem_filter]
  exact ⟨Finset.mem_range.mpr hu, hH⟩

/-- The code children of the first codes. `4 = 2^2`, `3 = 2^1 + 2^0`, `2 = 2^1`, `1 = 2^0`. (`kids_zero` is already in `InternedTree`.) -/
public theorem kids_one : kids 1 = {0} := by decide
public theorem kids_two : kids 2 = {1} := by decide
public theorem kids_three : kids 3 = {0, 1} := by decide

/-- `3 = code {0,1}` follows from `code_kids`, which is the only route to a code equation since `code`'s body is not exposed. -/
public theorem code_zero_one : code {0, 1} = 3 := by
  rw [← kids_three]
  exact code_kids 3

public theorem height_three : H 3 = 2 := by
  nth_rewrite 1 [← code_zero_one]
  rw [height_code]
  simp [height_zero, height_one]

/-- **The code side is forced at `4`**: `4 → 2 → 1 → 0` is the only chain, at every rung up to 3. -/
public theorem codeChainCount_one_four : codeChainCount 1 4 = 1 := by
  simp [codeChainCount_succ, codeChainCount_zero, kids_four]

public theorem codeChainCount_two_four : codeChainCount 2 4 = 1 := by
  simp [codeChainCount_succ, codeChainCount_zero, kids_four, kids_two]

public theorem codeChainCount_three_four : codeChainCount 3 4 = 1 := by
  simp [codeChainCount_succ, codeChainCount_zero, kids_four, kids_two, kids_one]

/-- One node below a child extends a chain upward, so any child chain is counted by its parent. -/
public theorem le_chainCount_succ_of_mem {F : LevelFamily} {r j h : ℕ} (hj : j ∈ F.kids h) :
    F.chainCount r j ≤ F.chainCount (r + 1) h := by
  rw [chainCount_succ]
  exact Finset.single_le_sum (f := fun j => F.chainCount r j) (fun _ _ => Nat.zero_le _) hj

/-- At most the sum over a subset of the children, since every term is nonnegative. -/
public theorem sum_le_chainCount_succ {F : LevelFamily} {r h : ℕ} {S : Finset ℕ} (hS : S ⊆ F.kids h) :
    S.sum (fun j => F.chainCount r j) ≤ F.chainCount (r + 1) h := by
  rw [chainCount_succ]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

/-- A level-full child contributes at least one chain to its parent's count. -/
public theorem one_le_levelFull_chainCount_succ {r h u : ℕ} (hu : u ∈ (levelFull H).kids h)
    (h1 : 1 ≤ (levelFull H).chainCount r u) : 1 ≤ (levelFull H).chainCount (r + 1) h :=
  le_trans h1 (le_chainCount_succ_of_mem hu)

public theorem one_le_levelFull_chainCount_one_one : 1 ≤ (levelFull H).chainCount 1 1 := by
  have h : 0 ∈ (levelFull H).kids 1 :=
    mem_levelFull_kids 1 0 (by norm_num) (by simp [height_one, height_zero])
  simpa [chainCount_zero] using le_chainCount_succ_of_mem (F := levelFull H) (r := 0) h

public theorem one_le_levelFull_chainCount_one_two : 1 ≤ (levelFull H).chainCount 1 2 := by
  have h : 0 ∈ (levelFull H).kids 2 :=
    mem_levelFull_kids 2 0 (by norm_num) (by simp [height_two, height_zero])
  simpa [chainCount_zero] using le_chainCount_succ_of_mem (F := levelFull H) (r := 0) h

public theorem one_le_levelFull_chainCount_two_two : 1 ≤ (levelFull H).chainCount 2 2 :=
  one_le_levelFull_chainCount_succ
    (mem_levelFull_kids 2 1 (by norm_num) (by simp [height_two, height_one]))
    one_le_levelFull_chainCount_one_one

public theorem one_le_levelFull_chainCount_two_three : 1 ≤ (levelFull H).chainCount 2 3 :=
  one_le_levelFull_chainCount_succ
    (mem_levelFull_kids 3 1 (by norm_num) (by simp [height_three, height_one]))
    one_le_levelFull_chainCount_one_one

/-- At rung 2 the level-full family counts at least two chains through `4`: one through `1`, one through `2`. -/
public theorem two_le_levelFull_chainCount_two_four : 2 ≤ (levelFull H).chainCount 2 4 := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ (levelFull H).kids 4 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_levelFull_kids 4 1 (by norm_num) (by simp [height_four, height_one])
    · exact mem_levelFull_kids 4 2 (by norm_num) (by simp [height_four, height_two])
  have hsum := sum_le_chainCount_succ (F := levelFull H) (r := 1) hsub
  rw [Finset.sum_insert (by norm_num), Finset.sum_singleton] at hsum
  have h1 := one_le_levelFull_chainCount_one_one
  have h2 := one_le_levelFull_chainCount_one_two
  show 2 ≤ (levelFull H).chainCount (1 + 1) 4
  omega

/-- At rung 3 the level-full family counts at least two chains through `4`: one through `2`, one through `3`. -/
public theorem two_le_levelFull_chainCount_three_four : 2 ≤ (levelFull H).chainCount 3 4 := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ (levelFull H).kids 4 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_levelFull_kids 4 2 (by norm_num) (by simp [height_four, height_two])
    · exact mem_levelFull_kids 4 3 (by norm_num) (by simp [height_four, height_three])
  have hsum := sum_le_chainCount_succ (F := levelFull H) (r := 2) hsub
  rw [Finset.sum_insert (by norm_num), Finset.sum_singleton] at hsum
  have h2 := one_le_levelFull_chainCount_two_two
  have h3 := one_le_levelFull_chainCount_two_three
  show 2 ≤ (levelFull H).chainCount (2 + 1) 4
  omega

/-- **The code ladder is strictly below the level maximum at rungs 1, 2 and 3, for every bound `n ≥ 4`.** One witness — the top `4` — separates all
three rungs: the code side is forced to a single chain while the level-full side has four children to choose from. -/
public theorem codeFamily_total_lt_of_le_three (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (n : ℕ) (hn : 4 ≤ n) :
    codeFamily.total r n < (levelFull H).total r n := by
  have hstrict : codeFamily.chainCount r 4 < (levelFull H).chainCount r 4 := by
    rw [codeFamily_chainCount]
    interval_cases r
    · rw [codeChainCount_one_four]
      exact lt_of_lt_of_le (by norm_num) three_le_levelFull_chainCount_one_four
    · rw [codeChainCount_two_four]
      exact lt_of_lt_of_le (by norm_num) two_le_levelFull_chainCount_two_four
    · rw [codeChainCount_three_four]
      exact lt_of_lt_of_le (by norm_num) two_le_levelFull_chainCount_three_four
  unfold LevelFamily.total
  refine Finset.sum_lt_sum ?_ ⟨4, Finset.mem_range.mpr (by omega), ?_⟩
  · intro v _
    rw [codeFamily_chainCount]
    exact codeChainCount_le_levelFull r v
  · simpa only [codeFamily_chainCount] using hstrict

/-! ## One missing child with depth is enough

`VON-C-000429` computed a witness per rung. This is the structural reason behind all of them, and it removes the need for any further computation: if a
top `v` has a level-full child `u` that the encoding omits, **and `u` carries at least one chain of the right length**, then the code count at `v` is
strictly below the level-full count. The deficit is generated by the omission times the depth below the omitted child.
-/

public theorem codeChainCount_lt_of_missing_child {r v u : ℕ}
    (hu : u ∈ (levelFull H).kids v) (hnot : u ∉ kids v) (hpos : 1 ≤ (levelFull H).chainCount r u) :
    codeChainCount (r + 1) v < (levelFull H).chainCount (r + 1) v := by
  have hcode : codeChainCount (r + 1) v ≤ (kids v).sum (fun j => (levelFull H).chainCount r j) := by
    rw [codeChainCount_succ]
    exact Finset.sum_le_sum (fun j _ => codeChainCount_le_levelFull r j)
  have hsub : kids v ⊆ ((levelFull H).kids v).erase u := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hnot hj, codeFamily_subset_levelFull v hj⟩
  have hle : (kids v).sum (fun j => (levelFull H).chainCount r j)
      ≤ (((levelFull H).kids v).erase u).sum (fun j => (levelFull H).chainCount r j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsplit := Finset.sum_erase_add ((levelFull H).kids v) (fun j => (levelFull H).chainCount r j) hu
  rw [chainCount_succ]
  omega

/-- The heights and children of `8 = 2^3` and `16 = 2^4`, from `code_singleton` and `kids_two_pow`. -/
public theorem height_eight : H 8 = 3 := by
  have h : (8 : ℕ) = code {3} := by rw [code_singleton]; norm_num
  nth_rewrite 1 [h]
  rw [height_code]
  simp [height_three]

public theorem height_sixteen : H 16 = 4 := by
  have h : (16 : ℕ) = code {4} := by rw [code_singleton]; norm_num
  nth_rewrite 1 [h]
  rw [height_code]
  simp [height_four]

public theorem kids_sixteen : kids 16 = {4} := kids_two_pow 4

public theorem kids_eight : kids 8 = {3} := kids_two_pow 3

/-- **The first top with a rung-4 deficit.** `16 = 2^4` has the single code child `4`, but `H 16 = 4`, so everything below with smaller height is a
level-full child — including `8 = 2^3`, which has two chains of four nodes of its own. The code ladder counts nothing there, the level-full family counts
at least one, so the totals separate. -/
public theorem codeChainCount_four_sixteen_lt : codeChainCount 4 16 < (levelFull H).chainCount 4 16 := by
  have hu : 8 ∈ (levelFull H).kids 16 :=
    mem_levelFull_kids 16 8 (by norm_num) (by simp [height_sixteen, height_eight])
  have hnot : 8 ∉ kids 16 := by
    rw [kids_sixteen]
    norm_num
  have hpos : 1 ≤ (levelFull H).chainCount 3 8 :=
    one_le_levelFull_chainCount_succ
      (mem_levelFull_kids 8 3 (by norm_num) (by simp [height_eight, height_three]))
      one_le_levelFull_chainCount_two_three
  simpa using codeChainCount_lt_of_missing_child (r := 3) hu hnot hpos

/-- **The code ladder is strictly below the level maximum at rung 4, for every bound `n ≥ 16`.** Rung 4 is empty for `n < 16`, so this covers every bound
at which the rung exists at all. -/
public theorem codeFamily_total_four_lt (n : ℕ) (hn : 16 ≤ n) :
    codeFamily.total 4 n < (levelFull H).total 4 n := by
  have hstrict : codeFamily.chainCount 4 16 < (levelFull H).chainCount 4 16 := by
    rw [codeFamily_chainCount]
    exact codeChainCount_four_sixteen_lt
  unfold LevelFamily.total
  refine Finset.sum_lt_sum ?_ ⟨16, Finset.mem_range.mpr (by omega), ?_⟩
  · intro v _
    rw [codeFamily_chainCount]
    exact codeChainCount_le_levelFull 4 v
  · simpa only [codeFamily_chainCount] using hstrict

/-! ## Every rung is deficient somewhere

`VON-C-000430` reduced the general claim to exhibiting, for each `r`, a top `v` and an omitted child `u` of depth below it. The tower supplies them
uniformly (`VON-C-000431`): for rung `r` take `u = EncTower (r−1)` and `v = 2 ^ (u + 1)`. Then `kids v = {u + 1}` omits `u`, `u < v`, and
`H u < H v` because `H` is monotone in the code and `H (2 ^ (n+1)) = H (n+1) + 1` — the last two facts are all that is needed, and *no* exact value of
`H (u + 1)` is required.

The point of the construction is that it uses the tower, not the powers of two. The refuted candidate of `VON-C-000430` failed because `H (2^k) = H k + 1`
and `H k = k` only for `k ≤ 4`; here the *child* is the tower value, whose height is exactly its index.
-/

/-- **The tower has height its index.** `H (EncTower r) = r` — by induction, since `EncTower (r+1) = 2 ^ EncTower r` is `code {EncTower r}`. -/
public theorem height_EncTower (r : ℕ) : H (EncTower r) = r := by
  induction r with
  | zero => exact height_zero
  | succ k ih =>
      have h : EncTower (k + 1) = code {EncTower k} := by
        rw [EncTower_succ, ← code_singleton]
      rw [h, height_code]
      simp [ih]

/-- `H` of a power of two above `1`, where only the *successor* is needed: `H (2^(n+1)) = H (n+1) + 1`. -/
public theorem height_two_pow_succ (n : ℕ) : H (2 ^ (n + 1)) = H (n + 1) + 1 := by
  have h : 2 ^ (n + 1) = code {n + 1} := by rw [code_singleton]
  nth_rewrite 1 [h]
  rw [height_code]
  simp

/-- **The tower value is below `2 ^ (tower + 1)`**, which is the top that omits it. -/
public theorem EncTower_lt_two_pow_succ (r : ℕ) : EncTower r < 2 ^ (EncTower r + 1) := by
  have h1 : EncTower r < 2 ^ EncTower r := Nat.lt_two_pow_self
  have h2 : 2 ^ EncTower r ≤ 2 ^ (EncTower r + 1) :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ (EncTower r))
  omega

/-- The children of a tower value: the previous tower value. -/
public theorem kids_EncTower_succ (r : ℕ) : kids (EncTower (r + 1)) = {EncTower r} := by
  rw [EncTower_succ]
  exact kids_two_pow (EncTower r)

/-- **Every rung below a tower value is occupied.** `EncTower r` carries a chain of `j + 1` nodes at every rung `j ≤ r`, because its only child is the
previous tower value. -/
public theorem one_le_levelFull_chainCount_EncTower : ∀ (r j : ℕ), j ≤ r → 1 ≤ (levelFull H).chainCount j (EncTower r) := by
  intro r
  induction r with
  | zero =>
      intro j hj
      have : j = 0 := by omega
      subst this
      simp [chainCount_zero]
  | succ k ih =>
      intro j hj
      have hmem : EncTower k ∈ (levelFull H).kids (EncTower (k + 1)) := by
        refine mem_levelFull_kids _ _ (EncTower_lt_succ k) ?_
        rw [height_EncTower, height_EncTower]
        omega
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp [chainCount_zero]
      · have hlt : j - 1 + 1 = j := Nat.sub_add_cancel hpos
        have hstep := one_le_levelFull_chainCount_succ hmem (ih (j - 1) (by omega))
        rwa [hlt] at hstep

/-- The witness top for rung `m+1`: `2 ^ (EncTower m + 1)`, whose only code child is `EncTower m + 1` and which therefore omits `EncTower m`. -/
public theorem codeChainCount_pow_lt (m : ℕ) :
    codeChainCount (m + 1) (2 ^ (EncTower m + 1))
      < (levelFull H).chainCount (m + 1) (2 ^ (EncTower m + 1)) := by
  have hmono : H (EncTower m) ≤ H (EncTower m + 1) :=
    height_mono_code (EncTower m + 1) (EncTower m) (Nat.le_succ _)
  have hheight : H (EncTower m) = m := height_EncTower m
  have hu : EncTower m ∈ (levelFull H).kids (2 ^ (EncTower m + 1)) := by
    refine mem_levelFull_kids _ _ (EncTower_lt_two_pow_succ m) ?_
    rw [height_two_pow_succ]
    omega
  have hnot : EncTower m ∉ kids (2 ^ (EncTower m + 1)) := by
    rw [kids_two_pow]
    simp
  exact codeChainCount_lt_of_missing_child hu hnot (one_le_levelFull_chainCount_EncTower m m (le_refl m))

/-- **No rung of the code ladder attains its level maximum.** For every `r ≥ 1` there is a top at which the code count is strictly below the level-full
count. The witness is the tower: `u = EncTower (r−1)` has height `r−1` and carries a chain of `r` nodes, and the top `2 ^ (u + 1)` has the single code
child `u + 1`, so the encoding omits `u`. -/
public theorem exists_codeChainCount_lt_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ v : ℕ, codeChainCount r v < (levelFull H).chainCount r v := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  exact ⟨2 ^ (EncTower m + 1), codeChainCount_pow_lt m⟩

/-- **Every rung is deficient at every sufficiently large bound.** For each `r ≥ 1` there is an `N` beyond which the code ladder is strictly below its level
maximum at rung `r` — so the plateau fails on codes at every rung, not merely at the four reachable below `65536` (`VON-C-000431`). -/
public theorem exists_bound_codeFamily_total_lt {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → codeFamily.total r n < (levelFull H).total r n := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  refine ⟨2 ^ (EncTower m + 1), fun n hn => ?_⟩
  have hstrict := codeChainCount_pow_lt m
  unfold LevelFamily.total
  refine Finset.sum_lt_sum ?_ ⟨2 ^ (EncTower m + 1), Finset.mem_range.mpr (by omega), ?_⟩
  · intro v _
    rw [codeFamily_chainCount]
    exact codeChainCount_le_levelFull (m + 1) v
  · rwa [codeFamily_chainCount]

/-! ## The deficit counts *every* omitted child

`codeChainCount_lt_of_missing_child` uses one omitted child. This is the quantitative version: the rung-`(r+1)` deficit at a top is at least the total number of
chains through **all** the children the encoding omits. The proof splits the level-full sum over its children into the code's children and the omission.
-/

public theorem levelFull_sub_ge_sum_sdiff (r v : ℕ) :
    (((levelFull H).kids v) \ kids v).sum (fun u => (levelFull H).chainCount r u)
      ≤ (levelFull H).chainCount (r + 1) v - codeChainCount (r + 1) v := by
  classical
  have hK : kids v ⊆ (levelFull H).kids v := codeFamily_subset_levelFull v
  have hcode : codeChainCount (r + 1) v ≤ (kids v).sum (fun u => (levelFull H).chainCount r u) := by
    rw [codeChainCount_succ]
    exact Finset.sum_le_sum (fun u _ => codeChainCount_le_levelFull r u)
  have hfull : (levelFull H).chainCount (r + 1) v
      = (((levelFull H).kids v) \ kids v).sum (fun u => (levelFull H).chainCount r u)
        + (kids v).sum (fun u => (levelFull H).chainCount r u) := by
    rw [chainCount_succ]
    rw [Finset.sum_sdiff hK]
  omega

/-- **The deficit is at least the number of omitted children that carry depth.** The code layer's deficit at a top therefore grows with the number of children
its encoding leaves out, not merely with the existence of one. -/
public theorem card_sdiff_le_deficit {r v : ℕ}
    (hr : ∀ u ∈ ((levelFull H).kids v \ kids v), 1 ≤ (levelFull H).chainCount r u) :
    (((levelFull H).kids v) \ kids v).card
      ≤ (levelFull H).chainCount (r + 1) v - codeChainCount (r + 1) v := by
  have hsum := levelFull_sub_ge_sum_sdiff r v
  have hcard : (((levelFull H).kids v) \ kids v).card
      ≤ (((levelFull H).kids v) \ kids v).sum (fun u => (levelFull H).chainCount r u) := by
    have h := Finset.card_nsmul_le_sum ((levelFull H).kids v \ kids v)
      (fun u => (levelFull H).chainCount r u) 1 hr
    simpa using h
  omega

/-! ## The ladder is a triangle of height `H`

A rung cannot be taller than the node is high: a chain's nodes have pairwise distinct heights, all at most the top's, so a chain of `r + 1` nodes needs
`r + 1` distinct heights in `{0, …, H v}`. Conversely every rung up to `H v` is occupied — measured with no counterexample over 401 nodes and 9 rungs in both
the code and level-full families (`von-e-219`), and proved here only in the direction that explains emptiness.

    Von.codeChainCount_eq_zero_of_lt (hr : H v < r) : codeChainCount r v = 0

This is what makes the empty rungs of `VON-C-000428` (rungs `≥ 5` below `n = 65536`) a theorem rather than a measurement: `H ≤ 4` there, so every rung above 4
is empty at every top in the bound.
-/

public theorem codeFamily_grade (v u : ℕ) (hu : u ∈ codeFamily.kids v) : H u < H v :=
  height_kid_lt (by rwa [codeFamily_kids] at hu)

/-- **A rung above the node's height is empty.** -/
public theorem codeChainCount_eq_zero_of_lt {r v : ℕ} (hr : H v < r) : codeChainCount r v = 0 := by
  classical
  by_contra hne
  have hpos : 0 < (codeFamily.chains r v).card := by
    rw [← chainCount_eq_card_chains (F := codeFamily), codeFamily_chainCount]
    omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  have hcard : (s.image H).card = r + 1 := card_image_lvl (F := codeFamily) codeFamily_grade hs
  have hsub : s.image H ⊆ Finset.range (H v + 1) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (chains_lvl_le (F := codeFamily) codeFamily_grade hs a ha)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

/-- **A rung above every height in the bound is empty at the level of totals.** -/
public theorem codeFamily_total_eq_zero_of_forall_lt {r n : ℕ} (h : ∀ v ≤ n, H v < r) :
    codeFamily.total r n = 0 := by
  unfold LevelFamily.total
  refine Finset.sum_eq_zero (fun v hv => ?_)
  rw [codeFamily_chainCount]
  exact codeChainCount_eq_zero_of_lt (h v (by rw [Finset.mem_range] at hv; omega))

/-- **Every rung up to the node's height is occupied.** A code of height `h` carries a chain of `r + 1` nodes for every `r ≤ h` — descend one level at a time,
using `Von.exists_kid_height` from `ChainFibre` for the step.
Combined with `codeChainCount_eq_zero_of_lt` this gives the exact triangle: **rung `r` is non-empty at `v` exactly when `r ≤ H v`** (`VON-C-000433`). -/
public theorem chains_nonempty_of_le_height {r v : ℕ} (h : r ≤ H v) : (codeFamily.chains r v).Nonempty := by
  induction r generalizing v with
  | zero => exact ⟨{v}, by rw [chains_zero]; exact Finset.mem_singleton.mpr rfl⟩
  | succ r ih =>
      obtain ⟨c, hc, hHc⟩ := exists_kid_height (c := v) (by omega)
      obtain ⟨s, hs⟩ := ih (v := c) (by omega)
      refine ⟨insert v s, ?_⟩
      rw [chains_succ]
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ hs⟩

/-- **The ladder's height is the node's height.** `codeChainCount r v` is nonzero exactly for `r ≤ H v`. The forward direction is
`codeChainCount_eq_zero_of_lt`, the converse `chains_nonempty_of_le_height`. -/
public theorem codeChainCount_pos_iff {r v : ℕ} : 0 < codeChainCount r v ↔ r ≤ H v := by
  constructor
  · intro hpos
    by_contra hle
    rw [not_le] at hle
    rw [codeChainCount_eq_zero_of_lt hle] at hpos
    omega
  · intro h
    obtain ⟨s, hs⟩ := chains_nonempty_of_le_height h
    have : 0 < (codeFamily.chains r v).card := Finset.card_pos.mpr ⟨s, hs⟩
    rwa [← chainCount_eq_card_chains (F := codeFamily), codeFamily_chainCount] at this

/-! ## The level classes are the tower intervals

`rank_decAux_lt_iff` says a numeral is the code of a set of rank below `r` exactly when it is below `EncTower r`. Reading `H n` as the rank of `decAux n`
turns that into a statement about the graph height, and it gives the **census** the aggregate deficit needs: the codes of height `h` are exactly the interval
`[EncTower h, EncTower (h+1))`, so there are `EncTower (h+1) − EncTower h` of them (`VON-C-000440`).
-/

/-- **The level classes are the tower intervals.** A code has height below `k` exactly when it lies below the tower's `k`-th step. -/
public theorem height_lt_iff_lt_EncTower (n k : ℕ) : H n < k ↔ n < EncTower k := by
  obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega (decAux.{0} n).2)
  have hH : H (enc (decAux.{0} n).1 (decAux.{0} n).2) = r := height_enc_of_rank (decAux.{0} n).2 hr
  rw [enc_decAux] at hH
  have hrank : ZFSet.rank.{0} (decAux.{0} n).1 < (k : Ordinal.{0}) ↔ r < k := by
    rw [hr]; exact_mod_cast Iff.rfl
  rw [hH, ← hrank, ← rank_decAux_lt_iff]

/-- **The interval form.** A code has height exactly `h` between the tower's `h`-th and `h+1`-st steps. -/
public theorem height_eq_iff_EncTower (n h : ℕ) :
    H n = h ↔ EncTower h ≤ n ∧ n < EncTower (h + 1) := by
  have h1 : H n < h ↔ n < EncTower h := height_lt_iff_lt_EncTower n h
  have h2 : H n < h + 1 ↔ n < EncTower (h + 1) := height_lt_iff_lt_EncTower n (h + 1)
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      have : H n < h := h1.mpr hcon
      omega
    · exact h2.mp (by omega)
  · rintro ⟨hlo, hhi⟩
    have hlt : H n < h + 1 := h2.mpr hhi
    have hge : ¬ (H n < h) := fun hc => absurd (h1.mp hc) (by omega)
    omega

/-- **The census of a level class.** Inside `0, …, EncTower (h+1) − 1` exactly `EncTower (h+1) − EncTower h` codes have height `h`. -/
public theorem card_height_class (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).filter (fun v => H v = h)).card
      = EncTower (h + 1) - EncTower h := by
  have hset : (Finset.range (EncTower (h + 1))).filter (fun v => H v = h)
      = Finset.Ico (EncTower h) (EncTower (h + 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hlt, heq⟩
      exact ⟨((height_eq_iff_EncTower v h).mp heq).1, hlt⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨hhi, (height_eq_iff_EncTower v h).mpr ⟨hlo, hhi⟩⟩
  rw [hset, Nat.card_Ico]

/-! ## The level-full family at a code is the tower's initial segment

A code sees, as level-full children, exactly the codes of lower height — and a code is always at least the tower step for its own height, so that set is
precisely `0, …, EncTower (H v) − 1` whatever the code's size. Two consequences matter: the level-full child count is `EncTower (H v)`, and the number of
children the encoding **omits** is `EncTower (H v) − #kids v`, the closed form behind the bound of `VON-C-000432` (`VON-C-000441`).
-/

/-- A code is at least the tower's step for its own height — the lower end of `height_eq_iff_EncTower`. -/
public theorem EncTower_height_le (v : ℕ) : EncTower (H v) ≤ v :=
  ((height_eq_iff_EncTower v (H v)).mp rfl).1

/-- **The level-full family at a code is exactly the initial segment of the tower.** -/
public theorem levelFull_kids_eq_range (v : ℕ) : (levelFull H).kids v = Finset.range (EncTower (H v)) := by
  ext u
  rw [levelFull_kids, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨_, hlt⟩
    exact (height_lt_iff_lt_EncTower u (H v)).mp hlt
  · intro hlt
    exact ⟨lt_of_lt_of_le hlt (EncTower_height_le v), (height_lt_iff_lt_EncTower u (H v)).mpr hlt⟩

/-- A code has exactly `EncTower (H v)` level-full children. -/
public theorem card_levelFull_kids (v : ℕ) : ((levelFull H).kids v).card = EncTower (H v) := by
  rw [levelFull_kids_eq_range, Finset.card_range]

/-- The code's own children sit inside the level-full children. -/
public theorem kids_subset_range (v : ℕ) : kids v ⊆ Finset.range (EncTower (H v)) := by
  intro u hu
  rw [Finset.mem_range]
  exact (height_lt_iff_lt_EncTower u (H v)).mp (height_kid_lt hu)

/-- **The number of omitted children is `EncTower (H v) − #kids v`** — the gap between the tower step for a top's height and the number of bits in its code. -/
public theorem card_sdiff_kids (v : ℕ) :
    (((levelFull H).kids v) \ kids v).card = EncTower (H v) - (kids v).card := by
  rw [levelFull_kids_eq_range, Finset.card_sdiff_of_subset (kids_subset_range v), Finset.card_range]

/-- **The deficit in closed form, as a lower bound.** When every omitted child carries depth, the rung-`(r+1)` deficit at `v` is at least `EncTower (H v) −
#kids v` — the numeric content of `card_sdiff_le_deficit`. -/
public theorem deficit_ge_EncTower_sub_card (r v : ℕ)
    (hr : ∀ u ∈ ((levelFull H).kids v) \ kids v, 1 ≤ (levelFull H).chainCount r u) :
    EncTower (H v) - (kids v).card
      ≤ (levelFull H).chainCount (r + 1) v - codeChainCount (r + 1) v := by
  rw [← card_sdiff_kids v]
  exact card_sdiff_le_deficit hr

/-! ## The aggregate over a tower block

The census says how many codes sit at each height; the next question is what happens when a level-dependent weight is summed over a block. The answer is a
weighted census, and with `card_sdiff_kids` it makes the total sparsity of the encoding below a tower step a difference of two closed forms (`VON-C-000442`).
-/

/-- On a tower block the height is constant and equal to the block's index. -/
public theorem height_eq_of_mem_Ico (h v : ℕ)
    (hv : v ∈ Finset.Ico (EncTower h) (EncTower (h + 1))) : H v = h := by
  rw [Finset.mem_Ico] at hv
  exact (height_eq_iff_EncTower v h).mpr hv

/-- **The census-weighted sum, for an arbitrary summand.** Summing any function of the height over a complete tower block counts each level once per code at that
level:

    Σ_{v < EncTower h} f (H v) = Σ_{j < h} f j · (EncTower (j+1) − EncTower j)

`sum_EncTower_height` is the case `f = EncTower`; the maximal ladder's own recursion is another instance (`VON-C-000446`). -/
public theorem sum_height_weight (f : ℕ → ℕ) (h : ℕ) :
    ((Finset.range (EncTower h)).sum (fun v => f (H v)))
      = ((Finset.range h).sum (fun j => f j * (EncTower (j + 1) - EncTower j))) := by
  induction h with
  | zero => simp
  | succ k ih =>
      have hmono : EncTower k ≤ EncTower (k + 1) := (EncTower_lt_succ k).le
      have hsplit : Finset.range (EncTower (k + 1))
          = Finset.range (EncTower k) ∪ Finset.Ico (EncTower k) (EncTower (k + 1)) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hmono).symm
      have hdisj : Disjoint (Finset.range (EncTower k))
          (Finset.Ico (EncTower k) (EncTower (k + 1))) := by
        rw [Finset.range_eq_Ico]
        exact Finset.Ico_disjoint_Ico_consecutive _ _ _
      have hB : (Finset.Ico (EncTower k) (EncTower (k + 1))).sum (fun v => f (H v))
          = f k * (EncTower (k + 1) - EncTower k) := by
        rw [Finset.sum_congr rfl (fun v hv => by rw [height_eq_of_mem_Ico k v hv])]
        rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
        exact Nat.mul_comm _ _
      rw [hsplit, Finset.sum_union hdisj, ih, hB, Finset.sum_range_succ]

/-- **The aggregate of a level-dependent weight over a tower block.** Summing `EncTower (H v)` over `0, …, EncTower (h+1) − 1` counts each level `j ≤ h` once
per code at that level:

    Σ_{v < EncTower (h+1)} EncTower (H v) = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j) -/
public theorem sum_EncTower_height (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum (fun v => EncTower (H v)))
      = ((Finset.range (h + 1)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))) :=
  sum_height_weight EncTower (h + 1)

/-- The code's child count is bounded by the tower step for its height. -/
public theorem card_kids_le (v : ℕ) : (kids v).card ≤ EncTower (H v) := by
  have h := Finset.card_le_card (kids_subset_range v)
  rwa [Finset.card_range] at h

/-- **The aggregate omitted-children count over a tower block, in closed form.**

    Σ_{v < EncTower (h+1)} (EncTower (H v) − #kids v)
      = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j) − Σ_{v < EncTower (h+1)} #kids v

The second term is the edge count of the induced graph on the block, so the total sparsity of the encoding below a tower step is a difference of two closed
forms: a tower-weighted level census and an edge count. -/
public theorem sum_omitted (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum (fun v => EncTower (H v) - (kids v).card))
      = ((Finset.range (h + 1)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j)))
        - ((Finset.range (EncTower (h + 1))).sum (fun v => (kids v).card)) := by
  rw [Finset.sum_tsub_distrib _ (fun v _ => card_kids_le v), sum_EncTower_height]

/-! ## The maximal ladder at a code is an initial-segment recursion

Because the level-full family at a code is exactly `0, …, EncTower (H v) − 1` (`levelFull_kids_eq_range`), every rung of the maximal ladder is a sum of the rung
below over a plain interval — no intersections, no side conditions. At rung 1 both ladders therefore have closed forms, and the deficit is not merely bounded
there: it *is* the omitted-children count (`VON-C-000443`).
-/

/-- **The maximal ladder collapses to an initial-segment recursion.** -/
public theorem levelFull_chainCount_succ (r v : ℕ) :
    (levelFull H).chainCount (r + 1) v
      = (Finset.range (EncTower (H v))).sum (fun u => (levelFull H).chainCount r u) := by
  rw [LevelFamily.chainCount_succ, levelFull_kids_eq_range]

/-- The first rung of the maximal ladder is the tower step itself. -/
public theorem levelFull_chainCount_one (v : ℕ) : (levelFull H).chainCount 1 v = EncTower (H v) := by
  rw [levelFull_chainCount_succ,
    Finset.sum_congr rfl (fun u _ => LevelFamily.chainCount_zero (F := levelFull H) u),
    Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]

/-- The second rung is the weighted census over a shorter block. -/
public theorem levelFull_chainCount_two (v : ℕ) :
    (levelFull H).chainCount 2 v
      = (Finset.range (EncTower (H v))).sum (fun u => EncTower (H u)) := by
  rw [levelFull_chainCount_succ]
  exact Finset.sum_congr rfl (fun u _ => levelFull_chainCount_one u)

/-- The code's first rung is its child count. -/
public theorem codeChainCount_one (v : ℕ) : codeChainCount 1 v = (kids v).card := by
  rw [codeChainCount_succ,
    Finset.sum_congr rfl (fun u _ => codeChainCount_zero u), Finset.sum_const, smul_eq_mul, mul_one]

/-- **The first deficit is exact.** At rung 1 both ladders have closed forms, so the deficit is not merely bounded — it *is* the number of omitted children. This is
the measured `rung1_deficit_equals_missing_edges` of `von-e-218`, now a theorem. -/
public theorem deficit_one_eq (v : ℕ) :
    (levelFull H).chainCount 1 v - codeChainCount 1 v = EncTower (H v) - (kids v).card := by
  rw [levelFull_chainCount_one, codeChainCount_one]

/-- The code's second rung is the sum of its children's child counts. -/
public theorem codeChainCount_two (v : ℕ) :
    codeChainCount 2 v = (kids v).sum (fun u => (kids u).card) := by
  rw [codeChainCount_succ]
  exact Finset.sum_congr rfl (fun u _ => codeChainCount_one u)

/-! ## The truncated census, and rung 2 in closed form

The census counts codes per level; the truncated census sums a level-dependent weight up to an arbitrary bound, and between two tower steps the weight is constant.
At a tower step there is no partial block, so the maximal ladder's second rung depends on the code **only through its height** — while the code's second rung depends
on it only through its bits (`VON-C-000444`).
-/

/-- **The truncated weighted census.** For `EncTower h ≤ N < EncTower (h+1)` the sum over `0, …, N−1` is the complete blocks below plus one partial block:

    Σ_{u < N} EncTower (H u) = Σ_{j < h} EncTower j · (EncTower (j+1) − EncTower j) + EncTower h · (N − EncTower h) -/
public theorem sum_EncTower_height_range (h N : ℕ) (hlo : EncTower h ≤ N)
    (hhi : N < EncTower (h + 1)) :
    (Finset.range N).sum (fun u => EncTower (H u))
      = (Finset.range h).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))
        + EncTower h * (N - EncTower h) := by
  have hsplit : Finset.range N
      = Finset.range (EncTower h) ∪ Finset.Ico (EncTower h) N := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hlo).symm
  have hdisj : Disjoint (Finset.range (EncTower h)) (Finset.Ico (EncTower h) N) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hpartial : (Finset.Ico (EncTower h) N).sum (fun u => EncTower (H u))
      = EncTower h * (N - EncTower h) := by
    have hconst : ∀ u ∈ Finset.Ico (EncTower h) N, EncTower (H u) = EncTower h := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      rw [height_eq_of_mem_Ico h u (Finset.mem_Ico.mpr ⟨hu.1, lt_of_lt_of_le hu.2 hhi.le⟩)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.card_Ico]
    exact Nat.mul_comm _ _
  cases h with
  | zero =>
      rw [hsplit, Finset.sum_union hdisj, hpartial, EncTower_zero]
      simp
  | succ k =>
      rw [hsplit, Finset.sum_union hdisj, hpartial, sum_EncTower_height k]

/-- **Rung 2 of the maximal ladder is level-indexed.** At a tower step the truncated census has no partial block, so the second rung depends on the code only
through `H v`. -/
public theorem levelFull_chainCount_two_closed (v : ℕ) :
    (levelFull H).chainCount 2 v
      = (Finset.range (H v)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j)) := by
  rw [levelFull_chainCount_two]
  have h := sum_EncTower_height_range (H v) (EncTower (H v)) (le_refl _) (EncTower_lt_succ (H v))
  rw [h, Nat.sub_self, Nat.mul_zero, Nat.add_zero]

/-- **The second deficit, exactly: a height-indexed quantity minus a bit-indexed one.**

    (levelFull H).chainCount 2 v − codeChainCount 2 v
      = Σ_{j < H v} EncTower j · (EncTower (j+1) − EncTower j) − Σ_{u ∈ kids v} #kids u

The maximal side sees only `H v`; the code side sees only the bits of `v`. Rung-2 completeness is therefore a comparison between two invariants that share no
argument. -/
public theorem deficit_two_eq (v : ℕ) :
    (levelFull H).chainCount 2 v - codeChainCount 2 v
      = (Finset.range (H v)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))
        - (kids v).sum (fun u => (kids u).card) := by
  rw [levelFull_chainCount_two_closed, codeChainCount_two]

/-- **Rung-2 completeness is an equation between a height and a bit pattern.** The second deficit vanishes exactly when the level-indexed tower sum agrees with the
sum of the children's child counts. -/
public theorem deficit_two_eq_zero_iff (v : ℕ) :
    (levelFull H).chainCount 2 v - codeChainCount 2 v = 0
      ↔ (Finset.range (H v)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))
        = (kids v).sum (fun u => (kids u).card) := by
  have hle : (kids v).sum (fun u => (kids u).card)
      ≤ (Finset.range (H v)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j)) := by
    rw [← codeChainCount_two, ← levelFull_chainCount_two_closed]
    exact codeChainCount_le_levelFull 2 v
  rw [deficit_two_eq]
  omega

/-! ## The maximal ladder depends only on the height

Every rung of the level-full ladder is a sum of the rung below over the initial segment `0, …, EncTower (H v) − 1`, so it consults the code *only* through `H v`.
The code's own ladder consults it only through its bits. At **every** rung, therefore, the deficit separates into a height-only part and a bit-only part
(`VON-C-000445`).
-/

/-- **The maximal ladder depends on a code only through its height.** -/
public theorem levelFull_chainCount_congr_height (r v w : ℕ) (h : H v = H w) :
    (levelFull H).chainCount r v = (levelFull H).chainCount r w := by
  induction r with
  | zero => rw [LevelFamily.chainCount_zero, LevelFamily.chainCount_zero]
  | succ k ih =>
      rw [levelFull_chainCount_succ, levelFull_chainCount_succ, h]

/-- **The deficit at every rung splits into a height-only part and a bit-only part.**

    deficit(r+1, v) = Σ_{u < EncTower (H v)} L r u − Σ_{u ∈ kids v} C r u

The first summand is a function of `H v` alone; the second only reads `kids`, i.e. the bits of `v`. So the deficit measures the disagreement between the two
invariants at every rung, not merely at rung 2. -/
public theorem deficit_succ_eq (r v : ℕ) :
    (levelFull H).chainCount (r + 1) v - codeChainCount (r + 1) v
      = (Finset.range (EncTower (H v))).sum (fun u => (levelFull H).chainCount r u)
        - (kids v).sum (fun u => codeChainCount r u) := by
  rw [levelFull_chainCount_succ, codeChainCount_succ]

/-- **The maximal ladder is monotone in the height.** A code at a greater height sums the same rung over a longer initial segment. -/
public theorem levelFull_chainCount_mono_height (r v w : ℕ) (h : H v ≤ H w) :
    (levelFull H).chainCount (r + 1) v ≤ (levelFull H).chainCount (r + 1) w := by
  rw [levelFull_chainCount_succ, levelFull_chainCount_succ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (EncTower_mono h)) (fun _ _ _ => Nat.zero_le _)

/-- **Completeness at rung `r+1` is an equation between a height and a bit pattern**, in general. -/
public theorem deficit_succ_eq_zero_iff (r v : ℕ) :
    (levelFull H).chainCount (r + 1) v - codeChainCount (r + 1) v = 0
      ↔ (Finset.range (EncTower (H v))).sum (fun u => (levelFull H).chainCount r u)
        = (kids v).sum (fun u => codeChainCount r u) := by
  have hle : (kids v).sum (fun u => codeChainCount r u)
      ≤ (Finset.range (EncTower (H v))).sum (fun u => (levelFull H).chainCount r u) := by
    rw [← codeChainCount_succ, ← levelFull_chainCount_succ]
    exact codeChainCount_le_levelFull (r + 1) v
  rw [deficit_succ_eq]
  omega

/-! ## The height ladder: the maximal ladder as a one-variable recurrence

`levelFull_chainCount_congr_height` says every maximal rung count is a function of the height alone. Composing that with the census-weighted sum turns the ladder into a
recurrence with no codes in it: a linear operator on the level-class sizes (`VON-C-000446`).
-/

/-- **The maximal ladder is a convolution of the level-class sizes with its own tower-step values.**

    L (r+1) v = Σ_{j < H v} L r (EncTower j) · (EncTower (j+1) − EncTower j) -/
public theorem levelFull_chainCount_succ_weighted (r v : ℕ) :
    (levelFull H).chainCount (r + 1) v
      = (Finset.range (H v)).sum (fun j =>
          (levelFull H).chainCount r (EncTower j) * (EncTower (j + 1) - EncTower j)) := by
  rw [levelFull_chainCount_succ]
  rw [Finset.sum_congr rfl (fun u _ =>
    levelFull_chainCount_congr_height r u (EncTower (H u)) (by rw [height_EncTower]))]
  exact sum_height_weight (fun j => (levelFull H).chainCount r (EncTower j)) (H v)

/-- **The height ladder**: the maximal rung count at the tower's `h`-th step. -/
public noncomputable def heightLadder (r h : ℕ) : ℕ := (levelFull H).chainCount r (EncTower h)

/-- Every maximal rung count is the height ladder read at the code's height. -/
public theorem levelFull_chainCount_eq_heightLadder (r v : ℕ) :
    (levelFull H).chainCount r v = heightLadder r (H v) := by
  rw [heightLadder]
  exact levelFull_chainCount_congr_height r v (EncTower (H v)) (by rw [height_EncTower])

/-- **The height ladder's recurrence — no codes in it.** With `w j = EncTower (j+1) − EncTower j` the level-class sizes,

    heightLadder 0 h = 1,      heightLadder (r+1) h = Σ_{j < h} w j · heightLadder r j

so the whole maximal ladder is the iterated action of the fixed lower-triangular operator `w` on the constant vector `1`. -/
public theorem heightLadder_succ (r h : ℕ) :
    heightLadder (r + 1) h
      = (Finset.range h).sum (fun j => heightLadder r j * (EncTower (j + 1) - EncTower j)) := by
  rw [heightLadder, levelFull_chainCount_succ_weighted, height_EncTower]
  exact Finset.sum_congr rfl (fun j _ => by rw [heightLadder])

/-- The base of the height ladder. -/
public theorem heightLadder_zero (h : ℕ) : heightLadder 0 h = 1 := by
  rw [heightLadder]
  exact LevelFamily.chainCount_zero (F := levelFull H) (EncTower h)

/-! ## The height ladder is bounded by a power of the tower step

The recurrence of `heightLadder` is monotone in the height, and the level-class sizes telescope to `EncTower h`. Together they bound every rung by `(EncTower h)^r`
— which, since the code's ladder never exceeds the maximal one, bounds the **deficit** above by a closed form. Every earlier inequality in this arc bounded it from
below (`VON-C-000447`).
-/

/-- The level-class sizes telescope to the tower step. -/
public theorem sum_range_EncTower_sub (h : ℕ) :
    ((Finset.range h).sum (fun j => EncTower (j + 1) - EncTower j)) = EncTower h := by
  induction h with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have := (EncTower_lt_succ k).le
      omega

/-- The first rung of the height ladder is the tower step itself. -/
public theorem heightLadder_one (h : ℕ) : heightLadder 1 h = EncTower h := by
  rw [heightLadder_succ]
  simp only [heightLadder_zero, one_mul]
  exact sum_range_EncTower_sub h

/-- The height ladder is monotone in the height. -/
public theorem heightLadder_mono (r : ℕ) : Monotone (heightLadder r) := by
  intro a b hab
  induction r with
  | zero => rw [heightLadder_zero, heightLadder_zero]
  | succ k ih =>
      rw [heightLadder_succ, heightLadder_succ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hab)
        (fun _ _ _ => Nat.zero_le _)

/-- **Each rung is at most the tower step times the rung below**: the level-class sizes telescope to `EncTower h`, and the rung below is monotone in the height. -/
public theorem heightLadder_succ_le (r h : ℕ) :
    heightLadder (r + 1) h ≤ EncTower h * heightLadder r h := by
  have hw : ∀ j ∈ Finset.range h, heightLadder r j ≤ heightLadder r h :=
    fun j hj => heightLadder_mono r (Finset.mem_range.mp hj).le
  have h1 : heightLadder (r + 1) h
      ≤ (Finset.range h).sum (fun j => heightLadder r h * (EncTower (j + 1) - EncTower j)) := by
    rw [heightLadder_succ]
    exact Finset.sum_le_sum (fun j hj => Nat.mul_le_mul_right _ (hw j hj))
  have h2 : (Finset.range h).sum (fun j => heightLadder r h * (EncTower (j + 1) - EncTower j))
      = EncTower h * heightLadder r h := by
    rw [← Finset.mul_sum, sum_range_EncTower_sub, Nat.mul_comm]
  exact h1.trans_eq h2

/-- **The per-level upper bound.** The maximal rung-`r` count at height `h` is at most `EncTower h` to the `r`: each of the `r` factors is bounded by the tower step
for that height. -/
public theorem heightLadder_le_pow (r h : ℕ) : heightLadder r h ≤ (EncTower h) ^ r := by
  induction r with
  | zero => rw [heightLadder_zero, pow_zero]
  | succ k ih =>
      calc heightLadder (k + 1) h
          ≤ EncTower h * heightLadder k h := heightLadder_succ_le k h
        _ ≤ EncTower h * (EncTower h) ^ k := Nat.mul_le_mul_left _ ih
        _ = (EncTower h) ^ (k + 1) := by rw [pow_succ]; ring

/-- **The deficit is bounded above by a closed form** — the direction every earlier bound left open: the deficit at rung `r` is at most `EncTower (H v)` to the `r`. -/
public theorem deficit_le_pow (r v : ℕ) :
    (levelFull H).chainCount r v - codeChainCount r v ≤ (EncTower (H v)) ^ r := by
  refine (Nat.sub_le _ _).trans ?_
  rw [levelFull_chainCount_eq_heightLadder]
  exact heightLadder_le_pow r (H v)

/-! ## The sharp (product) upper bound on the deficit

`deficit_le_pow` bounds every rung by `(EncTower h)^r`, but it does so by replacing `heightLadder r j` with `heightLadder r h` for every `j < h`, discarding the fact
that `EncTower j ≪ EncTower h` for almost all `j`. The correct constant is a product of *distinct descending* tower steps (`VON-C-000448`).
-/

/-- **The nested bound.** Rung `r+1` is at most the level-class sizes weighted by the actual rung-`r` values. -/
public theorem heightLadder_succ_le_sum (r h : ℕ) :
    heightLadder (r + 1) h
      ≤ (Finset.range h).sum (fun j => (EncTower j) ^ r * (EncTower (j + 1) - EncTower j)) := by
  rw [heightLadder_succ]
  exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (heightLadder_le_pow r j))

/-- One step of the sharper bound: every `heightLadder r j` with `j < h` is at most `heightLadder r (h−1)`. -/
public theorem heightLadder_succ_le_prev (r h : ℕ) :
    heightLadder (r + 1) h ≤ heightLadder r (h - 1) * EncTower h := by
  have hw : ∀ j ∈ Finset.range h, heightLadder r j ≤ heightLadder r (h - 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact heightLadder_mono r (by omega)
  have h1 : heightLadder (r + 1) h
      ≤ (Finset.range h).sum (fun j => heightLadder r (h - 1) * (EncTower (j + 1) - EncTower j)) := by
    rw [heightLadder_succ]
    exact Finset.sum_le_sum (fun j hj => Nat.mul_le_mul_right _ (hw j hj))
  have h2 : (Finset.range h).sum (fun j => heightLadder r (h - 1) * (EncTower (j + 1) - EncTower j))
      = heightLadder r (h - 1) * EncTower h := by
    rw [← Finset.mul_sum, sum_range_EncTower_sub]
  exact h1.trans_eq h2

/-- **The product bound — the sharp form.** The maximal rung-`r` count at height `h` is at most the product of the `r` tower steps descending from `h`:

    heightLadder r h ≤ Π_{i < r} EncTower (h − i) -/
public theorem heightLadder_le_prod (r h : ℕ) :
    heightLadder r h ≤ (Finset.range r).prod (fun i => EncTower (h - i)) := by
  revert h
  induction r with
  | zero =>
      intro h
      rw [heightLadder_zero, Finset.prod_range_zero]
  | succ k ih =>
      intro h
      have hstep : ∀ i, h - (i + 1) = (h - 1) - i := fun i => by omega
      calc heightLadder (k + 1) h
          ≤ heightLadder k (h - 1) * EncTower h := heightLadder_succ_le_prev k h
        _ ≤ ((Finset.range k).prod (fun i => EncTower ((h - 1) - i))) * EncTower h :=
            Nat.mul_le_mul_right _ (ih (h - 1))
        _ = (Finset.range (k + 1)).prod (fun i => EncTower (h - i)) := by
            rw [Finset.prod_range_succ']
            simp only [Nat.sub_zero]
            rw [Finset.prod_congr rfl (fun i _ => by rw [← hstep i]), Nat.mul_comm]

/-- The product bound is dominated by the power bound, so it is a **refinement** rather than an alternative. -/
public theorem prod_EncTower_le_pow (r h : ℕ) :
    (Finset.range r).prod (fun i => EncTower (h - i)) ≤ (EncTower h) ^ r := by
  have hle : ∀ i ∈ Finset.range r, EncTower (h - i) ≤ EncTower h :=
    fun i _ => EncTower_mono (Nat.sub_le _ _)
  have h := Finset.prod_le_pow_card (Finset.range r) (fun i => EncTower (h - i)) (EncTower h) hle
  rwa [Finset.card_range] at h

/-- **The deficit in the sharp form**: at most the product of the descending tower steps from the code's height. -/
public theorem deficit_le_prod (r v : ℕ) :
    (levelFull H).chainCount r v - codeChainCount r v
      ≤ (Finset.range r).prod (fun i => EncTower (H v - i)) := by
  refine (Nat.sub_le _ _).trans ?_
  rw [levelFull_chainCount_eq_heightLadder]
  exact heightLadder_le_prod r (H v)

/-! ## The deficit satisfies an exact recursion, and is forced positive at every rung

The deficit is not merely bounded — it decomposes. Splitting the maximal sum at the code's own children makes it an identity, and the identity shows that every
omitted child of sufficient height carries full chains the code cannot reach. So the deficit is a **structural gap**, not a rounding effect (`VON-C-000449`).
-/

/-- **The deficit satisfies an exact recursion.**

    deficit(r+1, v) = Σ_{u ∈ omitted} L r u + Σ_{u ∈ kids v} deficit(r, u)

The first term is what the missing edges themselves carry; the second is the deficit one level down. So the deficit is the total weight of every level-full chain
rooted at `v` that uses at least one missing edge — the definition of `VON-C-000417`, now as a recursion. -/
public theorem deficit_succ_eq_omitted_sum (r v : ℕ) :
    (levelFull H).chainCount (r + 1) v - codeChainCount (r + 1) v
      = (((levelFull H).kids v) \ kids v).sum (fun u => (levelFull H).chainCount r u)
        + (kids v).sum (fun u => (levelFull H).chainCount r u - codeChainCount r u) := by
  rw [deficit_succ_eq, levelFull_kids_eq_range]
  set N := EncTower (H v)
  have hsub : kids v ⊆ Finset.range N := kids_subset_range v
  have hsplit : (Finset.range N \ kids v).sum (fun u => (levelFull H).chainCount r u)
      + (kids v).sum (fun u => (levelFull H).chainCount r u)
      = (Finset.range N).sum (fun u => (levelFull H).chainCount r u) :=
    Finset.sum_sdiff hsub
  have hsub2 : (kids v).sum (fun u => (levelFull H).chainCount r u - codeChainCount r u)
      = (kids v).sum (fun u => (levelFull H).chainCount r u)
        - (kids v).sum (fun u => codeChainCount r u) := by
    rw [Finset.sum_tsub_distrib _ (fun u _ => codeChainCount_le_levelFull r u)]
  have hle : (kids v).sum (fun u => codeChainCount r u)
      ≤ (kids v).sum (fun u => (levelFull H).chainCount r u) :=
    Finset.sum_le_sum (fun u _ => codeChainCount_le_levelFull r u)
  omega

/-- **A full chain exists at every code of height at least `r`.** The witness stack is the tower: `EncTower r` has height exactly `r`, so it carries a full chain, and
it lies inside every initial segment of height above `r`. -/
public theorem one_le_levelFull_chainCount_of_le_height (r u : ℕ) (h : r ≤ H u) :
    1 ≤ (levelFull H).chainCount r u := by
  induction r generalizing u with
  | zero => rw [LevelFamily.chainCount_zero]
  | succ k ih =>
      rw [levelFull_chainCount_succ]
      have hlt : EncTower k < EncTower (H u) := EncTower_strictMono (by omega)
      have hmem : EncTower k ∈ Finset.range (EncTower (H u)) := Finset.mem_range.mpr hlt
      have hpos : 1 ≤ (levelFull H).chainCount k (EncTower k) :=
        ih (EncTower k) (by rw [height_EncTower])
      exact hpos.trans (Finset.single_le_sum (f := fun j => (levelFull H).chainCount k j)
        (fun _ _ => Nat.zero_le _) hmem)

/-- **The deficit is forced positive at every rung, with no hypotheses.**

    #{u ∈ omitted : r ≤ H u}  ≤  deficit(r+1, v)

Each omitted child of height at least `r` carries at least one full chain the code cannot reach. The deficit is therefore a structural gap at every rung, not a
rounding effect — the rung-`≥2` lower bound that `VON-C-000448` left open. -/
public theorem card_omitted_height_le_deficit (r v : ℕ) :
    ((((levelFull H).kids v) \ kids v).filter (fun u => r ≤ H u)).card
      ≤ (levelFull H).chainCount (r + 1) v - codeChainCount (r + 1) v := by
  rw [deficit_succ_eq_omitted_sum, Finset.card_filter]
  refine (Finset.sum_le_sum (fun u hu => ?_)).trans (Nat.le_add_right _ _)
  split_ifs with hc
  · exact one_le_levelFull_chainCount_of_le_height r u hc
  · exact Nat.zero_le _

/-! ## The deficit as a recursive sequence

The recursion `deficit_succ_eq_omitted_sum` is a definition in disguise: the deficit is determined by the missing-edge weight at each rung plus the same quantity one
rung down, summed along the code's own edges. Writing it that way removes the rung-by-rung subtraction and makes the deficit a first-class sequence (`VON-C-000450`).
-/

/-- The weight the deficit recursion carries: what the missing edges at a node carry `m` levels down. -/
@[expose] public noncomputable def omittedWeight (m u : ℕ) : ℕ :=
  (((levelFull H).kids u) \ kids u).sum (fun w => (levelFull H).chainCount m w)

/-- **The deficit as a recursive sequence**, with the rung-by-rung subtraction eliminated. -/
public noncomputable def deficitLadder : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, v => omittedWeight n v + codeFamily.chainSum (fun u => deficitLadder n u) 1 v

/-- **The deficit *is* the recursive sequence** — every rung is the missing-edge weight plus the deficit one rung down, summed along code edges. -/
public theorem deficit_eq_deficitLadder (n v : ℕ) :
    (levelFull H).chainCount n v - codeChainCount n v = deficitLadder n v := by
  induction n generalizing v with
  | zero => rw [deficitLadder]; exact Nat.sub_self _
  | succ n ih =>
      rw [deficit_succ_eq_omitted_sum, deficitLadder]
      have hcode : (kids v).sum (fun u => (levelFull H).chainCount n u - codeChainCount n u)
          = codeFamily.chainSum (fun u => deficitLadder n u) 1 v := by
        rw [LevelFamily.chainSum_succ, codeFamily_kids]
        exact Finset.sum_congr rfl (fun u _ => by rw [LevelFamily.chainSum_zero]; exact ih u)
      rw [hcode]
      rfl

/-- The base of the recursion is the exact rung-1 deficit of `VON-C-000443`. -/
public theorem deficitLadder_one (v : ℕ) : deficitLadder 1 v = EncTower (H v) - (kids v).card := by
  rw [deficitLadder, omittedWeight]
  have hz : codeFamily.chainSum (fun u => deficitLadder 0 u) 1 v = 0 := by
    rw [LevelFamily.chainSum_succ]
    exact Finset.sum_eq_zero (fun u _ => rfl)
  rw [hz, Nat.add_zero]
  simp only [LevelFamily.chainCount_zero, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← card_sdiff_kids v]

/-! ## The deficit iterated to a sum over code-paths

Unrolling the recursion splits every missing chain at its **first** missing edge. The index must be counted from the top: with `k` the depth of that edge below the
chain's top, the step leaves `k` fixed and the truncated subtraction never appears under a binder (`VON-C-000451`).
-/

/-- **The deficit iterated to a sum over code-paths.**

    deficit n v = Σ_{k < n} chainSum (omittedWeight k) (n−1−k) v

After `n−1−k` code-steps a missing chain meets its first missing edge, whose weight `k` levels down is `omittedWeight k`. -/
public theorem deficit_iterated (n v : ℕ) :
    (levelFull H).chainCount n v - codeChainCount n v
      = (Finset.range n).sum (fun k => codeFamily.chainSum (omittedWeight k) (n - 1 - k) v) := by
  induction n generalizing v with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact Nat.sub_self _
  | succ n ih =>
      rw [deficit_succ_eq_omitted_sum]
      have hcode : (kids v).sum (fun u => (levelFull H).chainCount n u - codeChainCount n u)
          = (Finset.range n).sum (fun k => codeFamily.chainSum (omittedWeight k) (n - k) v) := by
        calc (kids v).sum (fun u => (levelFull H).chainCount n u - codeChainCount n u)
            = (kids v).sum (fun u => (Finset.range n).sum
                (fun k => codeFamily.chainSum (omittedWeight k) (n - 1 - k) u)) :=
                Finset.sum_congr rfl (fun u _ => ih u)
          _ = (Finset.range n).sum (fun k => (kids v).sum
                (fun u => codeFamily.chainSum (omittedWeight k) (n - 1 - k) u)) :=
                Finset.sum_comm
          _ = (Finset.range n).sum (fun k => codeFamily.chainSum (omittedWeight k) (n - k) v) := by
                refine Finset.sum_congr rfl (fun k hk => ?_)
                rw [Finset.mem_range] at hk
                rw [show n - k = (n - 1 - k) + 1 from by omega,
                  LevelFamily.chainSum_succ, codeFamily_kids]
      rw [hcode, Finset.sum_range_succ]
      rw [show n + 1 - 1 - n = 0 from by omega, LevelFamily.chainSum_zero]
      show omittedWeight n v + _ = _ + omittedWeight n v
      have hsum : (Finset.range n).sum
            (fun k => codeFamily.chainSum (omittedWeight k) (n + 1 - 1 - k) v)
          = (Finset.range n).sum (fun k => codeFamily.chainSum (omittedWeight k) (n - k) v) :=
        Finset.sum_congr rfl (fun k _ => by
          rw [show n + 1 - 1 - k = n - k from by omega])
      rw [hsum]
      exact Nat.add_comm _ _

/-! ## Every depth is a lower bound

The path sum `deficit n v = Σ_{k<n} chainSum (omittedWeight k) (n−1−k) v` has non-negative terms, so each layer is separately a lower bound. The top layer needs no
code steps at all; the bottom layer counts omitted children along every code-path. Both dominate the single count of `VON-C-000449` (`VON-C-000452`).
-/

/-- **Every depth is a lower bound**: `chainSum (omittedWeight k) (n−1−k) v ≤ deficit n v` for `k < n`. -/
public theorem deficit_ge_term (n k v : ℕ) (hk : k < n) :
    codeFamily.chainSum (omittedWeight k) (n - 1 - k) v
      ≤ (levelFull H).chainCount n v - codeChainCount n v := by
  rw [deficit_iterated]
  exact Finset.single_le_sum
    (f := fun j => codeFamily.chainSum (omittedWeight j) (n - 1 - j) v)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

/-- **The top layer.** At `k = n−1` the term needs no code steps: the deficit is at least the omitted weight at its own top. -/
public theorem deficit_ge_omittedWeight (n v : ℕ) (hn : 1 ≤ n) :
    omittedWeight (n - 1) v ≤ (levelFull H).chainCount n v - codeChainCount n v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := deficit_ge_term (m + 1) m v (Nat.lt_succ_self m)
  rwa [show m + 1 - 1 - m = 0 from by omega, LevelFamily.chainSum_zero] at h

/-- At depth `0` the omitted weight is a plain count of missing children. -/
public theorem omittedWeight_zero (u : ℕ) :
    omittedWeight 0 u = (((levelFull H).kids u) \ kids u).card := by
  rw [omittedWeight]
  simp only [LevelFamily.chainCount_zero, Finset.sum_const, smul_eq_mul, mul_one]

/-- The depth-`0` weight is the omitted-child count, as a weight function. -/
public theorem chainSum_omittedWeight_zero (r v : ℕ) :
    codeFamily.chainSum (omittedWeight 0) r v
      = codeFamily.chainSum (fun u => (((levelFull H).kids u) \ kids u).card) r v := by
  congr 1
  funext u
  exact omittedWeight_zero u

/-- **The bottom layer.** At `k = 0` the weight is a plain count of missing children, so

    Σ_{code-chains of length n from v} #omitted (last) ≤ deficit n v

— the deficit accumulates the omitted children of every node reachable from `v` along code edges, which `VON-C-000449` could only see at the top. -/
public theorem deficit_ge_chainSum_card_omitted (n v : ℕ) (hn : 1 ≤ n) :
    codeFamily.chainSum (fun u => (((levelFull H).kids u) \ kids u).card) (n - 1) v
      ≤ (levelFull H).chainCount n v - codeChainCount n v := by
  have h := deficit_ge_term n 0 v (by omega)
  rw [Nat.sub_zero] at h
  rwa [chainSum_omittedWeight_zero] at h

/-- The omitted weight dominates the height-conditioned count of `VON-C-000449` — every omitted child of height at least `n` carries at least one full chain, which is
why the path-sum bounds are sharper than the single count. -/
public theorem card_omitted_height_le_omittedWeight (n u : ℕ) :
    ((((levelFull H).kids u) \ kids u).filter (fun w => n ≤ H w)).card ≤ omittedWeight n u := by
  rw [omittedWeight, Finset.card_filter]
  refine Finset.sum_le_sum (fun w hw => ?_)
  split_ifs with hc
  · exact one_le_levelFull_chainCount_of_le_height n w hc
  · exact Nat.zero_le _

/-! ## Both ends of the gap in the same units

The path-sum lower bound counts omitted children along code-paths; the product upper bound multiplies tower steps. They can now be compared, because the tower
step is monotone along a code-path — so both live below the same expression (`VON-C-000453`).
-/

/-- **The tower step along a code-path is at most the tower step at its top.** Every child has smaller height, so weighting by `EncTower (H u)` never exceeds
`EncTower (H v)` times the plain chain count. -/
public theorem chainSum_EncTower_le (r v : ℕ) :
    codeFamily.chainSum (fun u => EncTower (H u)) r v ≤ EncTower (H v) * codeChainCount r v := by
  induction r generalizing v with
  | zero =>
      rw [LevelFamily.chainSum_zero, codeChainCount_zero, Nat.mul_one]
  | succ k ih =>
      rw [LevelFamily.chainSum_succ, codeChainCount_succ, Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      exact (ih u).trans (Nat.mul_le_mul_right _ (EncTower_mono (height_kid_lt hu).le))

/-- **Both ends of the gap in the same units.** The path-sum lower bound and the product upper bound both live below `(EncTower (H v))^n`:

    chainSum #omitted (n−1) v  ≤  deficit n v  ≤  (EncTower (H v))^n

so the lower end is never larger than the natural scale of the upper one. -/
public theorem deficit_sandwich (n v : ℕ) (hn : 1 ≤ n) :
    codeFamily.chainSum (fun u => (((levelFull H).kids u) \ kids u).card) (n - 1) v
      ≤ (levelFull H).chainCount n v - codeChainCount n v
      ∧ (levelFull H).chainCount n v - codeChainCount n v ≤ (EncTower (H v)) ^ n :=
  ⟨deficit_ge_chainSum_card_omitted n v hn, deficit_le_pow n v⟩

/-! ## Rung 2 in full

At rung 2 the path sum has only two terms, both explicit: the missing edges at the top, and the omitted children of the top's own children. That makes rung-2
completeness an exact condition on the bits, and it explains the four exceptional tops that `von-e-220` measured (`VON-C-000456`).
-/

/-- The depth-1 omitted weight, explicitly: the tower steps of the omitted children. -/
public theorem omittedWeight_one (u : ℕ) :
    omittedWeight 1 u = (((levelFull H).kids u) \ kids u).sum (fun w => EncTower (H w)) := by
  rw [omittedWeight]
  exact Finset.sum_congr rfl (fun w _ => levelFull_chainCount_one w)

/-- **Rung 2's two layers, explicitly:**

    deficit 2 v = omittedWeight 1 v + Σ_{u ∈ kids v} #omitted u  -/
public theorem deficit_two_eq_layers (v : ℕ) :
    (levelFull H).chainCount 2 v - codeChainCount 2 v
      = omittedWeight 1 v
        + (kids v).sum (fun u => (((levelFull H).kids u) \ kids u).card) := by
  rw [deficit_iterated, Finset.sum_range_succ, Finset.sum_range_one,
    LevelFamily.chainSum_zero, show 2 - 1 - 0 = 1 from by omega,
    chainSum_omittedWeight_zero, LevelFamily.chainSum_succ, codeFamily_kids]
  rw [Finset.sum_congr rfl (fun u _ => LevelFamily.chainSum_zero (F := codeFamily)
    (w := fun x => (((levelFull H).kids x) \ kids x).card) (h := u)), Nat.add_comm]

/-- **Rung-2 completeness is the vanishing of the second layer**: the top layer carries the whole deficit at rung 2 exactly when no child of `v` omits any of its own
children. This is the exceptional set `von-e-220` found in 4 of 997 cases, characterised. -/
public theorem deficit_two_eq_top_iff (v : ℕ) :
    (levelFull H).chainCount 2 v - codeChainCount 2 v = omittedWeight 1 v
      ↔ ∀ u ∈ kids v, ((levelFull H).kids u) \ kids u = ∅ := by
  rw [deficit_two_eq_layers, Nat.add_eq_left]
  constructor
  · intro h u hu
    have h0 : (((levelFull H).kids u) \ kids u).card = 0 := by
      rcases Finset.eq_empty_or_nonempty (((levelFull H).kids u) \ kids u) with he | ⟨w, hw⟩
      · rw [he, Finset.card_empty]
      · have hpos : 0 < (((levelFull H).kids u) \ kids u).card := Finset.card_pos.mpr ⟨w, hw⟩
        have := Finset.single_le_sum (f := fun x => (((levelFull H).kids x) \ kids x).card)
          (fun _ _ => Nat.zero_le _) hu
        omega
    exact Finset.card_eq_zero.mp h0
  · intro h
    refine Finset.sum_eq_zero (fun u hu => ?_)
    rw [h u hu, Finset.card_empty]

/-- **A code omits nothing exactly when its bit count is the tower step for its height** — completeness is a condition on the binary expansion alone. -/
public theorem omitted_eq_empty_iff (u : ℕ) :
    ((levelFull H).kids u) \ kids u = ∅ ↔ (kids u).card = EncTower (H u) := by
  have hle : (kids u).card ≤ ((levelFull H).kids u).card := by
    rw [card_levelFull_kids]
    exact card_kids_le u
  rw [← Finset.card_eq_zero, card_sdiff_kids, ← card_levelFull_kids]
  omega

/-! ## The complete codes are the all-ones blocks

`omitted_eq_empty_iff` turned completeness into a bit count. It turns out to force the whole binary expansion: a code with `M = EncTower (H u)` bits is below `2 ^ M`,
so having `M` bits means *every* bit below `M` is set. Hence `u = 2 ^ M − 1` — the complete codes are `0, 1, 3, 15, 65535, …` and there is at most one per height
(`VON-C-000457`).
-/

/-- Bit positions of a number below `2 ^ M` are all below `M`. -/
public theorem kids_subset_range_of_lt_two_pow {u M : ℕ} (h : u < 2 ^ M) :
    kids u ⊆ Finset.range M := by
  intro i hi
  rw [Finset.mem_range]
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 2 ^ M ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hcon
  have h2 : 2 ^ i ≤ u := by
    have := Finset.single_le_sum (f := fun j => 2 ^ j) (fun _ _ => Nat.zero_le _)
      (show i ∈ u.bitIndices.toFinset from hi)
    simpa [code, kids] using this
  omega

/-- The code of an initial segment is one less than the corresponding power of two. -/
public theorem code_range (M : ℕ) : code (Finset.range M) = 2 ^ M - 1 := by
  rw [code]
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; omega

/-- **A complete code has all ones in binary.** `#kids u = EncTower (H u)` forces `u = 2 ^ EncTower (H u) − 1`. -/
public theorem complete_eq_two_pow_sub_one (u : ℕ)
    (h : (kids u).card = EncTower (H u)) : u = 2 ^ EncTower (H u) - 1 := by
  have hlt : u < 2 ^ EncTower (H u) := by
    have h1 := (height_lt_iff_lt_EncTower u (H u + 1)).mp (Nat.lt_succ_self (H u))
    rwa [EncTower_succ] at h1
  have hsub := kids_subset_range_of_lt_two_pow hlt
  have heq : kids u = Finset.range (EncTower (H u)) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_range, h]
  calc u = code (kids u) := (code_kids u).symm
    _ = code (Finset.range (EncTower (H u))) := by rw [heq]
    _ = 2 ^ EncTower (H u) - 1 := code_range _

/-- **The complete codes are exactly `2 ^ EncTower j − 1`.** -/
public theorem omitted_eq_empty_iff_two_pow (u : ℕ) :
    ((levelFull H).kids u) \ kids u = ∅ ↔ u = 2 ^ EncTower (H u) - 1 := by
  constructor
  · intro h
    exact complete_eq_two_pow_sub_one u ((omitted_eq_empty_iff u).mp h)
  · intro h
    refine (omitted_eq_empty_iff u).mpr ?_
    have hu : u = code (Finset.range (EncTower (H u))) := by
      rw [code_range]; exact h
    have hk : kids u = Finset.range (EncTower (H u)) := by
      conv_lhs => rw [hu]
      rw [kids_code]
    rw [hk, Finset.card_range]

/-- **The rung-1 deficit vanishes exactly at the all-ones codes.** By `VON-C-000443` the rung-1 deficit is the number of omitted children, so it is zero precisely when
the code is `2 ^ EncTower (H v) − 1`. -/
public theorem deficit_one_eq_zero_iff (v : ℕ) :
    (levelFull H).chainCount 1 v - codeChainCount 1 v = 0 ↔ v = 2 ^ EncTower (H v) - 1 := by
  rw [deficit_one_eq, ← card_sdiff_kids v]
  constructor
  · intro h
    refine (omitted_eq_empty_iff_two_pow v).mp ?_
    by_contra hne
    have hpos : 0 < (((levelFull H).kids v) \ kids v).card := by
      rcases Finset.eq_empty_or_nonempty (((levelFull H).kids v) \ kids v) with he | ⟨w, hw⟩
      · exact absurd he hne
      · exact Finset.card_pos.mpr ⟨w, hw⟩
    omega
  · intro h
    have hempty := (omitted_eq_empty_iff_two_pow v).mpr h
    rw [hempty, Finset.card_empty]

/-- **At most one complete code per height** — the complete codes are `2 ^ EncTower j − 1`, one for each `j`. -/
public theorem complete_code_unique_per_height {u w : ℕ}
    (hu : (((levelFull H).kids u) \ kids u).card = 0)
    (hw : (((levelFull H).kids w) \ kids w).card = 0) (h : H u = H w) : u = w := by
  rw [(omitted_eq_empty_iff_two_pow u).mp (Finset.card_eq_zero.mp hu),
    (omitted_eq_empty_iff_two_pow w).mp (Finset.card_eq_zero.mp hw), h]

/-! ## Rung 1 as a digit statistic, and rung 3 explicitly

The level-full children of a code are the initial segment `0, …, EncTower (H v) − 1`, so the rung-1 deficit is the complement of the code's own bits in that window —
a statement about the binary expansion rather than the graph. Rung 3, meanwhile, has exactly three layers and they can be written out (`VON-C-000458`).
-/

/-- **The rung-1 deficit is the number of zeros in the all-ones window at the code's height.** -/
public theorem deficit_one_eq_zeros (v : ℕ) :
    (levelFull H).chainCount 1 v - codeChainCount 1 v
      = (Finset.range (EncTower (H v)) \ kids v).card := by
  rw [deficit_one_eq, ← card_sdiff_kids v, levelFull_kids_eq_range]

/-- **Completeness at a fixed height.** A code of height `h` omits nothing exactly when it is the all-ones block at that height. -/
public theorem complete_at_height (u h : ℕ) (hu : H u = h) :
    ((levelFull H).kids u) \ kids u = ∅ ↔ u = 2 ^ EncTower h - 1 := by
  rw [omitted_eq_empty_iff_two_pow, hu]

/-- **Rung 3's three layers, explicitly:**

    deficit 3 v = omittedWeight 2 v + Σ_{u ∈ kids v} omittedWeight 1 u
                  + Σ_{u ∈ kids v} Σ_{w ∈ kids u} #omitted w  -/
public theorem deficit_three_eq_layers (v : ℕ) :
    (levelFull H).chainCount 3 v - codeChainCount 3 v
      = omittedWeight 2 v
        + (kids v).sum (fun u => omittedWeight 1 u)
        + (kids v).sum (fun u => (kids u).sum (fun w => (((levelFull H).kids w) \ kids w).card)) := by
  rw [deficit_iterated, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    LevelFamily.chainSum_zero,
    show 3 - 1 - 0 = 2 from by omega, show 3 - 1 - 1 = 1 from by omega]
  rw [chainSum_omittedWeight_zero]
  -- the depth-2 layer
  rw [LevelFamily.chainSum_succ (F := codeFamily), codeFamily_kids]
  rw [Finset.sum_congr rfl (fun u _ => by
    rw [LevelFamily.chainSum_succ (F := codeFamily)
      (w := fun x => (((levelFull H).kids x) \ kids x).card), codeFamily_kids])]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ =>
    LevelFamily.chainSum_zero (F := codeFamily)
      (w := fun x => (((levelFull H).kids x) \ kids x).card) (h := w)))]
  -- the depth-1 layer
  rw [LevelFamily.chainSum_succ (F := codeFamily), codeFamily_kids]
  rw [Finset.sum_congr rfl (fun u _ =>
    LevelFamily.chainSum_zero (F := codeFamily) (w := omittedWeight 1) (h := u))]
  rw [show (kids v).sum (omittedWeight 1) = (kids v).sum (fun u => omittedWeight 1 u) from rfl]
  omega

/-! ## The digit sum, and the first fully closed aggregate

The rung-1 deficit is a digit statistic (`VON-C-000458`), so summing it over a full tower block needs a digit sum: the total number of set bits in `0, …, 2^M − 1`.
That is `M · 2^(M−1)`, proved here from the `bitIndices` recursion, and it closes the aggregate to a difference of two explicit quantities (`VON-C-000459`).
-/

/-- Pairing identity: summing over `0, …, 2N−1` is summing over even/odd pairs below `N`. -/
public theorem sum_range_two_mul (N : ℕ) (f : ℕ → ℕ) :
    (Finset.range (2 * N)).sum f
      = (Finset.range N).sum (fun v => f (2 * v) + f (2 * v + 1)) := by
  induction N with
  | zero => simp
  | succ k ih =>
      have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      omega

/-- Doubling shifts the bit indices by one, so the child count is unchanged. -/
public theorem card_kids_two_mul (v : ℕ) : (kids (2 * v)).card = (kids v).card := by
  have hmap : kids (2 * v) = (kids v).image (· + 1) := by
    ext x
    simp [kids, Nat.bitIndices_two_mul]
  rw [hmap, Finset.card_image_of_injective _ (fun a b hab => Nat.succ.inj hab)]

/-- Doubling and adding one adds the bit `0`, so the child count rises by one. -/
public theorem card_kids_two_mul_add_one (v : ℕ) : (kids (2 * v + 1)).card = (kids v).card + 1 := by
  have hmap : kids (2 * v + 1) = insert 0 ((kids v).image (· + 1)) := by
    ext x
    simp [kids, Nat.bitIndices_two_mul_add_one]
  rw [hmap, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (fun a b hab => Nat.succ.inj hab)]
  simp

/-- **The digit sum, in successor form**: the total number of set bits in `0, …, 2^(M+1) − 1` is `(M+1) · 2^M`. -/
public theorem sum_card_kids_pow_two_succ (M : ℕ) :
    ((Finset.range (2 ^ (M + 1))).sum (fun v => (kids v).card)) = (M + 1) * 2 ^ M := by
  induction M with
  | zero => norm_num [Finset.sum_range_succ, kids]
  | succ k ih =>
      have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [h2, sum_range_two_mul]
      have hpair : ∀ v ∈ Finset.range (2 ^ (k + 1)),
          (kids (2 * v)).card + (kids (2 * v + 1)).card = 2 * (kids v).card + 1 := by
        intro v _
        rw [card_kids_two_mul, card_kids_two_mul_add_one]
        ring
      rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, smul_eq_mul, ih, pow_succ]
      ring

/-- **The digit sum**: the total number of set bits in `0, …, 2^M − 1` is `M · 2^(M−1)`. -/
public theorem sum_card_kids_pow_two (M : ℕ) :
    ((Finset.range (2 ^ M)).sum (fun v => (kids v).card)) = M * 2 ^ (M - 1) := by
  cases M with
  | zero => simp [kids]
  | succ k =>
      rw [show k + 1 - 1 = k from by omega]
      exact sum_card_kids_pow_two_succ k

/-- **The aggregate rung-1 deficit over a full tower block, closed.** Since `EncTower (h+1) = 2 ^ EncTower h` the block is a full binary range:

    Σ_{v < EncTower (h+1)} deficit 1 v
      = Σ_{j ≤ h} EncTower j · (EncTower (j+1) − EncTower j) − EncTower h · 2 ^ (EncTower h − 1)

— a tower-weighted level census minus the digit sum. -/
public theorem sum_deficit_one (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount 1 v - codeChainCount 1 v))
      = ((Finset.range (h + 1)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j)))
        - EncTower h * 2 ^ (EncTower h - 1) := by
  have hN : EncTower (h + 1) = 2 ^ EncTower h := EncTower_succ h
  rw [hN]
  rw [Finset.sum_congr rfl (fun v _ => deficit_one_eq v)]
  rw [Finset.sum_tsub_distrib _ (fun v _ => card_kids_le v)]
  have hfirst : (∑ v ∈ Finset.range (2 ^ EncTower h), EncTower (H v))
      = ∑ j ∈ Finset.range (h + 1), EncTower j * (EncTower (j + 1) - EncTower j) := by
    rw [← hN]
    exact sum_EncTower_height h
  have hsecond : (∑ v ∈ Finset.range (2 ^ EncTower h), (kids v).card)
      = EncTower h * 2 ^ (EncTower h - 1) := sum_card_kids_pow_two (EncTower h)
  rw [hfirst, hsecond]

/-! ## The truncated aggregate

`sum_deficit_one` needs a full tower block. For an arbitrary bound the weighted census is `sum_EncTower_height_range` (`VON-C-000444`) and the digit sum has an
**exact self-similar recursion** of depth `log N` — so the truncated aggregate is available at every bound, with no closed form needed (`VON-C-000460`).
-/

/-- **The digit sum's recursion, even case**: `S(2M) = 2·S(M) + M`. -/
public theorem sum_card_kids_two_mul' (M : ℕ) :
    ((Finset.range (2 * M)).sum (fun v => (kids v).card))
      = 2 * ((Finset.range M).sum (fun v => (kids v).card)) + M := by
  rw [sum_range_two_mul]
  have hpair : ∀ v ∈ Finset.range M,
      (kids (2 * v)).card + (kids (2 * v + 1)).card = 2 * (kids v).card + 1 := by
    intro v _
    rw [card_kids_two_mul, card_kids_two_mul_add_one]
    ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **The digit sum's recursion, odd case**: `S(2M+1) = 2·S(M) + M + #kids M`. -/
public theorem sum_card_kids_two_mul_add_one' (M : ℕ) :
    ((Finset.range (2 * M + 1)).sum (fun v => (kids v).card))
      = 2 * ((Finset.range M).sum (fun v => (kids v).card)) + M + (kids M).card := by
  rw [Finset.sum_range_succ, sum_card_kids_two_mul', card_kids_two_mul]

/-- **The truncated rung-1 aggregate**, for every bound: the weighted level census minus the truncated digit sum, which the recursion above supplies in `log N` steps. -/
public theorem sum_deficit_one_lt (N : ℕ) :
    ((Finset.range N).sum (fun v => (levelFull H).chainCount 1 v - codeChainCount 1 v))
      = ((Finset.range N).sum (fun v => EncTower (H v)))
        - ((Finset.range N).sum (fun v => (kids v).card)) := by
  rw [Finset.sum_congr rfl (fun v _ => deficit_one_eq v)]
  rw [Finset.sum_tsub_distrib _ (fun v _ => card_kids_le v)]

/-! ## Rung 1 grows

The aggregate is a difference of a census and a digit sum. The census's own last block alone dominates the digit sum, so the aggregate is bounded below by an explicit
growing quantity — and numerically its share of the census tends to one half (`VON-C-000461`).
-/

/-- The census's last block is a lower bound for the census. -/
public theorem census_ge_last (h : ℕ) :
    EncTower h * (EncTower (h + 1) - EncTower h)
      ≤ ((Finset.range (h + 1)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))) := by
  have hmem : h ∈ Finset.range (h + 1) := Finset.mem_range.mpr (Nat.lt_succ_self h)
  exact Finset.single_le_sum (f := fun j => EncTower j * (EncTower (j + 1) - EncTower j))
    (fun _ _ => Nat.zero_le _) hmem

/-- **The aggregate rung-1 deficit is bounded below by its last census block minus the digit sum:**

    Σ_{v < EncTower (h+1)} deficit 1 v  ≥  EncTower h · (EncTower (h+1) − EncTower h) − EncTower h · 2^(EncTower h − 1)

so it grows without bound with `h`: the census's dominant block, `2^M − M` per code, dwarfs the `2^(M−1)` that the digit sum subtracts. -/
public theorem sum_deficit_one_ge (h : ℕ) :
    EncTower h * (EncTower (h + 1) - EncTower h) - EncTower h * 2 ^ (EncTower h - 1)
      ≤ ((Finset.range (EncTower (h + 1))).sum
          (fun v => (levelFull H).chainCount 1 v - codeChainCount 1 v)) := by
  rw [sum_deficit_one]
  exact Nat.sub_le_sub_right (census_ge_last h) _

/-! ## The rung-1 share is sandwiched at one half

The deficit aggregate is census minus digit sum. The census telescopes against the tower's squares, which bounds it by `M · 2^M` — exactly twice the digit sum — so the
deficit never exceeds half the census. Together with `sum_deficit_one_ge` the share is pinned at `1/2 − o(1)` (`VON-C-000462`).
-/

/-- Each census term is dominated by the difference of consecutive squares of tower values — the telescoping step. -/
public theorem EncTower_gap_le_sq_sub (j : ℕ) :
    EncTower j * (EncTower (j + 1) - EncTower j)
      ≤ EncTower (j + 1) * EncTower (j + 1) - EncTower j * EncTower j := by
  have hmono : EncTower j ≤ EncTower (j + 1) := (EncTower_lt_succ j).le
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hmono) _

/-- The telescoping sum: the gaps of the tower's squares add up to the last square. -/
public theorem sum_range_EncTower_sq_sub (h : ℕ) :
    ((Finset.range h).sum (fun j =>
        EncTower (j + 1) * EncTower (j + 1) - EncTower j * EncTower j))
      = EncTower h * EncTower h := by
  induction h with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hmono : EncTower k * EncTower k ≤ EncTower (k + 1) * EncTower (k + 1) :=
        Nat.mul_le_mul (EncTower_lt_succ k).le (EncTower_lt_succ k).le
      omega

/-- **Geometric domination.** All census blocks below the top sum to at most the square of the top's tower value. -/
public theorem sum_EncTower_gap_le_sq (h : ℕ) :
    ((Finset.range h).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j)))
      ≤ EncTower h * EncTower h := by
  refine (Finset.sum_le_sum (fun j _ => EncTower_gap_le_sq_sub j)).trans_eq ?_
  exact sum_range_EncTower_sq_sub h

/-- **The census is at most `M · 2^M`**: the top block is `M(2^M − M)` and everything below it is at most `M²`. -/
public theorem census_le (h : ℕ) :
    ((Finset.range (h + 1)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j)))
      ≤ EncTower h * 2 ^ EncTower h := by
  rw [Finset.sum_range_succ]
  have hbelow := sum_EncTower_gap_le_sq h
  have htop : EncTower (h + 1) = 2 ^ EncTower h := EncTower_succ h
  have hgap : EncTower h * (EncTower (h + 1) - EncTower h)
      = EncTower h * 2 ^ EncTower h - EncTower h * EncTower h := by
    rw [htop, Nat.mul_sub]
  rw [hgap]
  have hsq : EncTower h * EncTower h ≤ EncTower h * 2 ^ EncTower h :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self))
  omega

/-- The digit sum is exactly half the census bound. -/
public theorem two_mul_digit_sum (h : ℕ) :
    EncTower h * 2 ^ EncTower h = 2 * (EncTower h * 2 ^ (EncTower h - 1)) := by
  rcases Nat.eq_zero_or_pos (EncTower h) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨k, hk⟩ : ∃ k, EncTower h = k + 1 := ⟨EncTower h - 1, by omega⟩
    rw [hk, show k + 1 - 1 = k from by omega, pow_succ]
    ring

/-- **The rung-1 aggregate is at most half the census.** Together with `sum_deficit_one_ge` the share is sandwiched at `1/2 − o(1)`. -/
public theorem sum_deficit_one_le_half (h : ℕ) :
    2 * ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount 1 v - codeChainCount 1 v))
      ≤ ((Finset.range (h + 1)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))) := by
  rw [sum_deficit_one]
  have hcensus := census_le h
  rw [two_mul_digit_sum h] at hcensus
  rcases Nat.lt_or_ge (EncTower h * 2 ^ (EncTower h - 1))
      (∑ j ∈ Finset.range (h + 1), EncTower j * (EncTower (j + 1) - EncTower j)) with hgt | hle
  · omega
  · have hzero : (∑ j ∈ Finset.range (h + 1), EncTower j * (EncTower (j + 1) - EncTower j))
        - EncTower h * 2 ^ (EncTower h - 1) = 0 := by omega
    rw [hzero]
    omega

/-- **The rung-1 share is sandwiched.** For every `h` the aggregate lies between its last census block minus the digit sum, and half the census. -/
public theorem sum_deficit_one_sandwich (h : ℕ) :
    EncTower h * (EncTower (h + 1) - EncTower h) - EncTower h * 2 ^ (EncTower h - 1)
        ≤ ((Finset.range (EncTower (h + 1))).sum
            (fun v => (levelFull H).chainCount 1 v - codeChainCount 1 v))
      ∧ 2 * ((Finset.range (EncTower (h + 1))).sum
            (fun v => (levelFull H).chainCount 1 v - codeChainCount 1 v))
        ≤ ((Finset.range (h + 1)).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))) :=
  ⟨sum_deficit_one_ge h, sum_deficit_one_le_half h⟩


/-- Doubling shifts every bit index by one. -/
public theorem kids_two_mul (v : ℕ) : kids (2 * v) = (kids v).image (· + 1) := by
  ext x
  simp [kids, Nat.bitIndices_two_mul]

/-- Doubling and adding one adds bit `0` to the shifted indices. -/
public theorem kids_two_mul_add_one (v : ℕ) : kids (2 * v + 1) = insert 0 ((kids v).image (· + 1)) := by
  ext x
  simp [kids, Nat.bitIndices_two_mul_add_one]

/-- **The weighted digit sum**: over `0, …, 2^(M+1) − 1`, each bit position `j ≤ M` is set in exactly `2^M` numbers, so any weight
`f : ℕ → ℕ` aggregates to `2^M · Σ_{j ≤ M} f j`. This is `-000460`'s digit sum with a general weight. -/
public theorem sum_kids_weight_succ :
    ∀ (M : ℕ) (f : ℕ → ℕ),
      ((Finset.range (2 ^ (M + 1))).sum (fun v => (kids v).sum f)) = 2 ^ M * ((Finset.range (M + 1)).sum f)
  | 0, f => by
      have h2 : 2 ^ (0 + 1) = 2 := by norm_num
      rw [h2, show (2 : ℕ) = 0 + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp [kids]
  | k + 1, f => by
      have ih := sum_kids_weight_succ k (fun j => f (j + 1))
      have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hshift : ∀ v : ℕ, (kids (2 * v)).sum f = (kids v).sum (fun j => f (j + 1)) := by
        intro v
        rw [kids_two_mul, Finset.sum_image (fun a _ b _ hab => Nat.succ.inj hab)]
      have hshift1 : ∀ v : ℕ, (kids (2 * v + 1)).sum f = f 0 + (kids v).sum (fun j => f (j + 1)) := by
        intro v
        rw [kids_two_mul_add_one, Finset.sum_insert (by simp),
          Finset.sum_image (fun a _ b _ hab => Nat.succ.inj hab)]
      have hpair : ∀ v ∈ Finset.range (2 ^ (k + 1)),
          (kids (2 * v)).sum f + (kids (2 * v + 1)).sum f
            = 2 * ((kids v).sum (fun j => f (j + 1))) + f 0 := by
        intro v _
        rw [hshift v, hshift1 v]
        ring
      rw [h2, sum_range_two_mul, Finset.sum_congr rfl hpair, Finset.sum_add_distrib,
        ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_range_succ' (fun j => f j)]
      rw [pow_succ]
      ring

/-- **The rung-2 second layer is a weighted digit sum**: over a full binary block, the omitted-children counts of a code's children
aggregate to `2^M` times their total over the bit positions. -/
public theorem sum_child_omitted_succ (M : ℕ) :
    ((Finset.range (2 ^ (M + 1))).sum
        (fun v => (kids v).sum (fun u => EncTower (H u) - (kids u).card)))
      = 2 ^ M * ((Finset.range (M + 1)).sum
          (fun u => EncTower (H u) - (kids u).card)) :=
  sum_kids_weight_succ M _

/-- **The rung-2 aggregated deficit splits into a height-weighted term and a weighted digit sum.** The second layer is closed; the
first is not, because `omittedWeight 1 v` carries the height of each omitted child, and the omitted window shrinks with `H v`. -/
public theorem sum_deficit_two_layer_split (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount 2 v - codeChainCount 2 v))
      = ((Finset.range (EncTower (h + 1))).sum (fun v => omittedWeight 1 v))
        + 2 ^ (EncTower h - 1)
          * ((Finset.range (EncTower h)).sum (fun u => EncTower (H u) - (kids u).card)) := by
  have hN : EncTower (h + 1) = 2 ^ EncTower h := EncTower_succ h
  rw [hN]
  rw [Finset.sum_congr rfl (fun v _ => deficit_two_eq_layers v), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => card_sdiff_kids u))]
  rcases Nat.eq_zero_or_pos (EncTower h) with h0 | hpos
  · rw [h0]
    norm_num [kids]
  · obtain ⟨M, hM⟩ : ∃ M, EncTower h = M + 1 := ⟨EncTower h - 1, by omega⟩
    rw [hM, show M + 1 - 1 = M from by omega]
    exact sum_child_omitted_succ M


/-- The level-full rung-2 count at a height, as a function of the height alone. -/
public noncomputable def l2c (i : ℕ) : ℕ :=
  (Finset.range i).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))

/-- The rung-2 chain count is `l2c` of the height. -/
public theorem levelFull_chainCount_two_eq_l2c (v : ℕ) :
    (levelFull H).chainCount 2 v = l2c (H v) :=
  levelFull_chainCount_two_closed v

/-- **`omittedWeight 1` plus the code children is the level-full rung-2 count**: omitted children and the code's own children
partition the level-full children. -/
public theorem omittedWeight_one_add_kids (v : ℕ) :
    omittedWeight 1 v + (kids v).sum (fun w => EncTower (H w)) = (levelFull H).chainCount 2 v := by
  rw [omittedWeight_one, levelFull_chainCount_two, levelFull_kids_eq_range]
  have hsub : kids v ⊆ Finset.range (EncTower (H v)) := kids_subset_range v
  rw [← Finset.sum_sdiff hsub]

/-- The tower is zero only at height zero. -/
public theorem EncTower_eq_zero_iff_height {h : ℕ} (h0 : EncTower h = 0) : h = 0 := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    rw [EncTower_succ] at h0
    exact absurd h0 (Nat.pow_pos (by norm_num : 0 < 2)).ne'

/-- The code-children aggregate, with the level-full rung-1 count as the weight. -/
public theorem sum_kids_EncTower (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum (fun v => (kids v).sum (fun w => EncTower (H w))))
      = 2 ^ (EncTower h - 1) * l2c h := by
  have hN : EncTower (h + 1) = 2 ^ EncTower h := EncTower_succ h
  rcases Nat.eq_zero_or_pos (EncTower h) with h0 | hpos
  · have hh := EncTower_eq_zero_iff_height h0
    subst hh
    norm_num [l2c, kids]
  · obtain ⟨M, hM⟩ : ∃ M, EncTower h = M + 1 := ⟨EncTower h - 1, by omega⟩
    rw [hN, hM, show M + 1 - 1 = M from by omega]
    rw [sum_kids_weight_succ M (fun w => EncTower (H w)), ← hM]
    congr 1
    exact sum_height_weight EncTower h

/-- **The first layer plus the code-children census is the level-full rung-2 census.** -/
public theorem sum_omittedWeight_one_add (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum (fun v => omittedWeight 1 v))
      + 2 ^ (EncTower h - 1) * l2c h
      = ((Finset.range (h + 1)).sum (fun j => l2c j * (EncTower (j + 1) - EncTower j))) := by
  have hstep : ((Finset.range (EncTower (h + 1))).sum (fun v => omittedWeight 1 v))
      + ((Finset.range (EncTower (h + 1))).sum (fun v => (kids v).sum (fun w => EncTower (H w))))
      = ((Finset.range (EncTower (h + 1))).sum (fun v => (levelFull H).chainCount 2 v)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => omittedWeight_one_add_kids v)
  rw [sum_kids_EncTower h, Finset.sum_congr rfl (fun v _ => levelFull_chainCount_two_eq_l2c v),
    sum_height_weight l2c (h + 1)] at hstep
  exact hstep

/-- The digit sum below a tower value is at most `l2c` there. -/
public theorem sum_kids_card_le_l2c (h : ℕ) :
    ((Finset.range (EncTower h)).sum (fun u => (kids u).card)) ≤ l2c h := by
  rw [l2c, ← sum_height_weight EncTower h]
  exact Finset.sum_le_sum (fun u _ => card_kids_le u)

/-- The omitted-count sum below a tower value, in closed form. -/
public theorem sum_omitted_card_eq (h : ℕ) :
    ((Finset.range (EncTower h)).sum (fun u => EncTower (H u) - (kids u).card))
      = l2c h - ((Finset.range (EncTower h)).sum (fun u => (kids u).card)) := by
  rw [Finset.sum_tsub_distrib _ (fun u _ => card_kids_le u), l2c, ← sum_height_weight EncTower h]

/-- **Rung 2's aggregate, closed, truncation-free.** The deficit over a full tower block plus `2^(EncTower h − 1)` times the digit sum below `EncTower h` equals a
level census weighted by `l2c`. Compare `sum_deficit_one`: rung 1 is the same shape with weight `EncTower j` and no scaling. The weight at rung `r` is the
rung-`(r−1)` level-full census at that height — **the rungs compose**. -/
public theorem sum_deficit_two_add (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount 2 v - codeChainCount 2 v))
      + 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun u => (kids u).card))
      = ((Finset.range (h + 1)).sum (fun j => l2c j * (EncTower (j + 1) - EncTower j))) := by
  rw [sum_deficit_two_layer_split h, sum_omitted_card_eq h, Nat.mul_sub]
  have hL1 := sum_omittedWeight_one_add h
  have hCS : 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun u => (kids u).card))
      ≤ 2 ^ (EncTower h - 1) * l2c h := Nat.mul_le_mul_left _ (sum_kids_card_le_l2c h)
  omega

/-- **Rung 2's aggregate, closed, in subtraction form.** -/
public theorem sum_deficit_two (h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount 2 v - codeChainCount 2 v))
      = ((Finset.range (h + 1)).sum (fun j => l2c j * (EncTower (j + 1) - EncTower j)))
        - 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun u => (kids u).card)) :=
  Nat.eq_sub_of_add_eq (sum_deficit_two_add h)


/-- **The code-side aggregate at rung `n+1` is the rung-`n` weighted digit sum.** -/
public theorem sum_codeChainCount_succ (n h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum (fun v => codeChainCount (n + 1) v))
      = 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun w => codeChainCount n w)) := by
  have hN : EncTower (h + 1) = 2 ^ EncTower h := EncTower_succ h
  rw [hN]
  rcases Nat.eq_zero_or_pos (EncTower h) with h0 | hpos
  · have hh := EncTower_eq_zero_iff_height h0
    subst hh
    rw [h0]
    norm_num [codeChainCount_succ, kids]
  · obtain ⟨M, hM⟩ : ∃ M, EncTower h = M + 1 := ⟨EncTower h - 1, by omega⟩
    rw [hM, show M + 1 - 1 = M from by omega]
    rw [Finset.sum_congr rfl (fun v _ => codeChainCount_succ n v)]
    exact sum_kids_weight_succ M (fun w => codeChainCount n w)

/-- **The general rung, closed.** For every rung `n+1` and every tower block, the aggregated deficit plus `2^(EncTower h − 1)` times the
rung-`n` code aggregate below `EncTower h` equals the level-full census at rung `n+1`.

    Σ_{v < EncTower (h+1)} deficit (n+1) v  =  Σ_{v < EncTower (h+1)} chainCount_full (n+1) v
                                              − 2^(EncTower h − 1) · Σ_{w < EncTower h} codeChainCount n w

No hypothesis on `n`: the rungs compose because *both* sides of the deficit factor through the same weighted digit sum. -/
public theorem sum_deficit_succ_add (n h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v))
      + 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun w => codeChainCount n w))
      = ((Finset.range (EncTower (h + 1))).sum (fun v => (levelFull H).chainCount (n + 1) v)) := by
  have hle : 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun w => codeChainCount n w))
      ≤ ((Finset.range (EncTower (h + 1))).sum (fun v => (levelFull H).chainCount (n + 1) v)) := by
    rw [← sum_codeChainCount_succ n h]
    exact Finset.sum_le_sum (fun v _ => codeChainCount_le_levelFull (n + 1) v)
  rw [Finset.sum_tsub_distrib _ (fun v _ => codeChainCount_le_levelFull (n + 1) v),
    sum_codeChainCount_succ n h]
  exact Nat.sub_add_cancel hle

/-- **The general rung, in subtraction form.** -/
public theorem sum_deficit_succ (n h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v))
      = ((Finset.range (EncTower (h + 1))).sum (fun v => (levelFull H).chainCount (n + 1) v))
        - 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun w => codeChainCount n w)) := by
  rw [Finset.sum_tsub_distrib _ (fun v _ => codeChainCount_le_levelFull (n + 1) v),
    sum_codeChainCount_succ n h]

/-- **The level-full census at any rung is a weighted level census.** `chainCount r v` depends on `v` only through `H v`, so summing over a tower block
weights each level by the number of codes at that height. -/
public theorem sum_levelFull_chainCount (r h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum (fun v => (levelFull H).chainCount r v))
      = ((Finset.range (h + 1)).sum (fun j =>
          (levelFull H).chainCount r (EncTower j) * (EncTower (j + 1) - EncTower j))) := by
  rw [← sum_height_weight (fun j => (levelFull H).chainCount r (EncTower j)) (h + 1)]
  exact Finset.sum_congr rfl (fun v _ => by
    rw [levelFull_chainCount_congr_height r v (EncTower (H v)) (height_EncTower (H v)).symm])

/-- **The general rung, fully closed.** The aggregated deficit is a level-full census minus a scaled code aggregate. -/
public theorem sum_deficit_succ_closed (n h : ℕ) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v))
      = ((Finset.range (h + 1)).sum (fun j =>
            (levelFull H).chainCount (n + 1) (EncTower j) * (EncTower (j + 1) - EncTower j)))
        - 2 ^ (EncTower h - 1) * ((Finset.range (EncTower h)).sum (fun w => codeChainCount n w)) := by
  rw [sum_deficit_succ n h, sum_levelFull_chainCount (n + 1) h]


/-- **The code aggregate vanishes past the block's height.** Below `EncTower h` every code has height `< h`, so a chain of `n + 1` nodes needs `n < h`: for `h ≤ n`
there is none. -/
public theorem sum_codeChainCount_eq_zero (n h : ℕ) (hn : h ≤ n) :
    ((Finset.range (EncTower h)).sum (fun w => codeChainCount n w)) = 0 := by
  refine Finset.sum_eq_zero (fun w hw => ?_)
  rw [Finset.mem_range] at hw
  exact codeChainCount_eq_zero_of_lt
    (lt_of_lt_of_le ((height_lt_iff_lt_EncTower w h).mpr hw) hn)

/-- **The code aggregate steps down one rung and one height.** `sum_codeChainCount_succ` read as a recursion on the tower: the aggregate at rung `n` and height
`h` is the aggregate at rung `n − 1` and height `h − 1`, scaled by `2^(EncTower (h−1) − 1)`. -/
public theorem sum_codeChainCount_tower_step (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    ((Finset.range (EncTower h)).sum (fun w => codeChainCount n w))
      = 2 ^ (EncTower (h - 1) - 1) * ((Finset.range (EncTower (h - 1))).sum (fun w => codeChainCount (n - 1) w)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [show h' + 1 - 1 = h' from by omega, show n' + 1 - 1 = n' from by omega]
  exact sum_codeChainCount_succ n' h'

/-- **The code aggregate is zero after `min n h` tower steps, and explicit before that.** Recorded as the `n ≥ h` case here. -/
public theorem sum_codeChainCount_eq_zero_self (h : ℕ) :
    ((Finset.range (EncTower h)).sum (fun w => codeChainCount h w)) = 0 :=
  sum_codeChainCount_eq_zero h h (le_refl h)

/-- **The general rung, with the code aggregate reduced one level.** -/
public theorem sum_deficit_succ_rec (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v))
      = ((Finset.range (h + 1)).sum (fun j =>
            (levelFull H).chainCount (n + 1) (EncTower j) * (EncTower (j + 1) - EncTower j)))
        - 2 ^ (EncTower h - 1) * 2 ^ (EncTower (h - 1) - 1)
            * ((Finset.range (EncTower (h - 1))).sum (fun w => codeChainCount (n - 1) w)) := by
  rw [sum_deficit_succ_closed n h, sum_codeChainCount_tower_step n h hn hh, Nat.mul_assoc]

/-- **Rung `n+1` with `n ≥ h` is the whole census**: below `EncTower (h+1)` no code carries a chain of `n+2` nodes, so the deficit is complete. -/
public theorem sum_deficit_succ_top (n h : ℕ) (hn : h ≤ n) :
    ((Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v))
      = ((Finset.range (h + 1)).sum (fun j =>
          (levelFull H).chainCount (n + 1) (EncTower j) * (EncTower (j + 1) - EncTower j))) := by
  rw [sum_deficit_succ_closed n h, sum_codeChainCount_eq_zero n h hn, Nat.mul_zero, Nat.sub_zero]


/-- **The truncated weighted digit sum, even step.** `VON-C-000460`'s halving recursion for `S(N) = Σ_{v<N} #kids v`, with a general weight. -/
public theorem sum_kids_weight_two_mul (M : ℕ) (f : ℕ → ℕ) :
    ((Finset.range (2 * M)).sum (fun v => (kids v).sum f))
      = 2 * ((Finset.range M).sum (fun v => (kids v).sum (fun j => f (j + 1)))) + M * f 0 := by
  rw [sum_range_two_mul]
  have hpair : ∀ v ∈ Finset.range M,
      (kids (2 * v)).sum f + (kids (2 * v + 1)).sum f
        = 2 * ((kids v).sum (fun j => f (j + 1))) + f 0 := by
    intro v _
    rw [kids_two_mul, kids_two_mul_add_one, Finset.sum_insert (by simp),
      Finset.sum_image (fun a _ b _ hab => Nat.succ.inj hab)]
    ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, smul_eq_mul]

/-- **The truncated weighted digit sum, odd step.** -/
public theorem sum_kids_weight_two_mul_add_one (M : ℕ) (f : ℕ → ℕ) :
    ((Finset.range (2 * M + 1)).sum (fun v => (kids v).sum f))
      = 2 * ((Finset.range M).sum (fun v => (kids v).sum (fun j => f (j + 1))))
        + M * f 0 + (kids (2 * M)).sum f := by
  rw [Finset.sum_range_succ, sum_kids_weight_two_mul, Nat.add_assoc]

/-- **The code aggregate at rung `n+1` is a truncated weighted digit sum** — for every bound `N`, not only full blocks. -/
public theorem sum_codeChainCount_lt (n N : ℕ) :
    ((Finset.range N).sum (fun v => codeChainCount (n + 1) v))
      = ((Finset.range N).sum (fun v => (kids v).sum (fun w => codeChainCount n w))) :=
  Finset.sum_congr rfl (fun v _ => codeChainCount_succ n v)

/-- **The rung-`(n+1)` deficit aggregate at an arbitrary bound.** -/
public theorem sum_deficit_succ_lt (n N : ℕ) :
    ((Finset.range N).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v))
      = ((Finset.range N).sum (fun v => (levelFull H).chainCount (n + 1) v))
        - ((Finset.range N).sum (fun v => (kids v).sum (fun w => codeChainCount n w))) := by
  rw [Finset.sum_tsub_distrib _ (fun v _ => codeChainCount_le_levelFull (n + 1) v),
    sum_codeChainCount_lt n N]

/-- **Rung 2 at every bound.** The code side is a truncated weighted digit sum with the halving recursion above, so the rung-2 aggregate is available at every `N` in
`log N` steps, as rung 1's is by `VON-C-000460`. -/
public theorem sum_deficit_two_lt (N : ℕ) :
    ((Finset.range N).sum
        (fun v => (levelFull H).chainCount 2 v - codeChainCount 2 v))
      = ((Finset.range N).sum (fun v => (levelFull H).chainCount 2 v))
        - ((Finset.range N).sum (fun v => (kids v).sum (fun w => (kids w).card))) := by
  rw [sum_deficit_succ_lt 1 N]
  exact congrArg _ (Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => codeChainCount_one w)))


/-- `EncTower 4 = 16`. -/
public theorem EncTower_four : EncTower 4 = 16 := by decide

/-- `EncTower 5 = 65536`. -/
public theorem EncTower_five : EncTower 5 = 65536 := by decide

/-- **The mechanism behind the constant first stretch** (`VON-C-000471`): every code in `[16, 48)` carries exactly one rung-4 code chain. -/
public theorem codeChainCount_four_Ico : ∀ v ∈ Finset.Ico 16 48, codeChainCount 4 v = 1 := by
  decide

/-- **The crossover.** At `48 = 16 + 32` the code has bits `4` and `5` set, and the rung-4 count doubles. This is the first code past `47`, which is why the
cumulative share stops being constant there. -/
public theorem codeChainCount_four_48 : codeChainCount 4 48 = 2 := by
  decide

/-- **The count is not monotone in the number of high bits.** At `64` the code has a single bit, `6`, and the rung-4 count is back to `1` — so the doubling at
`48` is about bits `4` and `5` specifically, not about carrying many bits. A first draft of this file guessed `3` here and `decide` refuted it. -/
public theorem codeChainCount_four_64 : codeChainCount 4 64 = 1 := by
  decide

/-- Every code in `[16, 48)` has height `4`, because the height classes are the tower intervals. -/
public theorem height_eq_four_Ico : ∀ v ∈ Finset.Ico 16 48, H v = 4 := by
  intro v hv
  rw [Finset.mem_Ico] at hv
  exact (height_eq_iff_EncTower v 4).mpr ⟨by rw [EncTower_four]; exact hv.1, by
    rw [EncTower_five]; omega⟩

/-- **The level-full side is constant on the same stretch**, by height-invariance alone — no computation needed. -/
public theorem levelFull_chainCount_four_Ico :
    ∀ v ∈ Finset.Ico 16 48, (levelFull H).chainCount 4 v = (levelFull H).chainCount 4 16 := by
  intro v hv
  exact levelFull_chainCount_congr_height 4 v 16 (by rw [height_eq_four_Ico v hv, height_sixteen])

/-- A sum of a constant over an interval. -/
public theorem sum_Ico_const_mul (A B c : ℕ) (f : ℕ → ℕ) (h : ∀ v ∈ Finset.Ico A B, f v = c) :
    (Finset.Ico A B).sum f = (B - A) * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico, smul_eq_mul]

/-- **The rung-4 deficit grows linearly on `[16, 48)`**: both counts are constant there, so every code adds the same amount. That is why the share stays
constant over the stretch — numerator and denominator grow in proportion. -/
public theorem sum_deficit_four_Ico_linear :
    (Finset.Ico 16 48).sum (fun v => (levelFull H).chainCount 4 v - codeChainCount 4 v)
      = (48 - 16) * ((levelFull H).chainCount 4 16 - 1) :=
  sum_Ico_const_mul 16 48 ((levelFull H).chainCount 4 16 - 1)
    (fun v => (levelFull H).chainCount 4 v - codeChainCount 4 v)
    (by
      intro v hv
      rw [levelFull_chainCount_four_Ico v hv, codeChainCount_four_Ico v hv])


/-- `EncTower` at small numerals (`EncTower` is computable, unlike `H`). -/
public theorem EncTower_one : EncTower 1 = 1 := by decide
public theorem EncTower_two : EncTower 2 = 2 := by decide
public theorem EncTower_three : EncTower 3 = 4 := by decide

/-- The rung-2 level-full count at a numeral, via `VON-C-000444`'s closed form — a theorem, so it rewrites
where `l2c` (noncomputable, body not exposed downstream) does not. -/
public theorem levelFull_chainCount_two_closed_num (v h : ℕ) (hv : H v = h) :
    (levelFull H).chainCount 2 v
      = ((Finset.range h).sum (fun j => EncTower j * (EncTower (j + 1) - EncTower j))) := by
  rw [levelFull_chainCount_two_closed, hv]

/-- `chainCount 3` at the tower values below `16`. -/
public theorem levelFull_chainCount_three_zero : (levelFull H).chainCount 3 0 = 0 := by
  rw [levelFull_chainCount_succ, height_zero, EncTower_zero]
  simp

public theorem levelFull_chainCount_three_one : (levelFull H).chainCount 3 1 = 0 := by
  rw [levelFull_chainCount_succ, height_one, EncTower_one, Finset.sum_range_one,
    levelFull_chainCount_two_closed_num 0 0 height_zero]
  simp

public theorem levelFull_chainCount_three_two : (levelFull H).chainCount 3 2 = 0 := by
  rw [levelFull_chainCount_succ, height_two, EncTower_two, Finset.sum_range_succ,
    Finset.sum_range_one,
    levelFull_chainCount_two_closed_num 0 0 height_zero,
    levelFull_chainCount_two_closed_num 1 1 height_one]
  norm_num [Finset.sum_range_succ, Finset.sum_range_one, EncTower_zero, EncTower_one, EncTower_two]

public theorem levelFull_chainCount_three_four : (levelFull H).chainCount 3 4 = 2 := by
  rw [levelFull_chainCount_succ, height_four, EncTower_three, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    levelFull_chainCount_two_closed_num 0 0 height_zero,
    levelFull_chainCount_two_closed_num 1 1 height_one,
    levelFull_chainCount_two_closed_num 2 2 height_two,
    levelFull_chainCount_two_closed_num 3 2 height_three]
  norm_num [Finset.sum_range_succ, Finset.sum_range_one, EncTower_zero, EncTower_one, EncTower_two]

/-- **The rung-4 level-full count at `EncTower 4` is `24`** — the numeral `VON-C-000472` left open. It is
`Σ_{j<4} chainCount 3 (EncTower j) · (EncTower (j+1) − EncTower j) = 0·1 + 0·1 + 0·2 + 2·12`. -/
public theorem levelFull_chainCount_four_EncTower :
    (levelFull H).chainCount 4 (EncTower 4) = 24 := by
  have hstep : (levelFull H).chainCount 4 (EncTower 4)
      = ((Finset.range (EncTower 4)).sum (fun u => (levelFull H).chainCount 3 u)) := by
    rw [levelFull_chainCount_succ, height_EncTower]
  rw [hstep, sum_levelFull_chainCount 3 3]
  norm_num [Finset.sum_range_succ, EncTower_zero, EncTower_one, EncTower_two, EncTower_three,
    EncTower_four, levelFull_chainCount_three_zero, levelFull_chainCount_three_one,
    levelFull_chainCount_three_two, levelFull_chainCount_three_four]

/-- The rung-4 level-full census over the stretch. -/
public theorem sum_levelFull_four_Ico :
    (Finset.Ico 16 48).sum (fun v => (levelFull H).chainCount 4 v) = 32 * 24 := by
  rw [sum_Ico_const_mul 16 48 24 _
    (by intro v hv; rw [levelFull_chainCount_four_Ico v hv, ← EncTower_four,
      levelFull_chainCount_four_EncTower])]

/-- **The share on `[16, 48)` is `23/24`** — `VON-C-000471`'s measurement, now a theorem, stated multiplicatively so no
truncated division is involved: the deficit census times `24` is the full census times `23`. -/
public theorem share_four_Ico :
    (Finset.Ico 16 48).sum (fun v => (levelFull H).chainCount 4 v - codeChainCount 4 v) * 24
      = (Finset.Ico 16 48).sum (fun v => (levelFull H).chainCount 4 v) * 23 := by
  rw [sum_deficit_four_Ico_linear, sum_levelFull_four_Ico, ← EncTower_four,
    levelFull_chainCount_four_EncTower]
  norm_num


/-- `EncTower` is positive above index `0`. -/
public theorem EncTower_pos_succ (h : ℕ) : 0 < EncTower (h + 1) := by
  rw [EncTower_succ]
  exact Nat.pow_pos (by norm_num)

/-- If `2^n ≤ v < 2^(n+1)` then bit `n` of `v` is set, so `n` is a child. -/
public theorem mem_kids_of_two_pow_range {v n : ℕ} (hlo : 2 ^ n ≤ v) (hhi : v < 2 ^ (n + 1)) :
    n ∈ kids v := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
  have hdiv : v / 2 ^ n = 1 := by
    have h1 : 1 ≤ v / 2 ^ n := by
      rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]
      exact hlo
    have h2 : v / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      omega
    omega
  have hbit : v.testBit n = true := by
    have hq : (v / 2 ^ n).testBit 0 = v.testBit n := by
      rw [Nat.testBit_div_two_pow, Nat.zero_add]
    rw [← hq, hdiv]
    decide
  simpa [kids, Nat.mem_bitIndices] using hbit

/-- **The first stretch of every block has constant code chain count `1`.**

    Von.codeChainCount_EncTower_stretch (h) : EncTower h ≤ v → v < 2 · EncTower h → codeChainCount h v = 1

`VON-C-000472` proved this at `h = 4` by `decide`; the argument is general. For `v ∈ [EncTower (h+1), 2·EncTower (h+1))` the bits of `v` lie in
`[0, EncTower h]`, so every child is either below `EncTower h` — contributing `0`, since its height is `< h` — or is `EncTower h` itself, which lies
in the previous stretch and contributes `1` by induction. The sum is the indicator of one bit. -/
public theorem codeChainCount_EncTower_stretch :
    ∀ (h v : ℕ), EncTower h ≤ v → v < 2 * EncTower h → codeChainCount h v = 1
  | 0, v, hlo, hhi => by
      rw [EncTower_zero] at hhi
      omega
  | 1, v, hlo, hhi => by
      rw [EncTower_one] at hlo hhi
      have hv : v = 1 := by omega
      subst hv
      decide
  | h + 2, v, hlo, hhi => by
      have hpow : 2 * EncTower (h + 2) = 2 ^ (EncTower (h + 1) + 1) := by
        rw [EncTower_succ]
        ring
      have hsub : kids v ⊆ Finset.range (EncTower (h + 1) + 1) := by
        refine kids_subset_range_of_lt_two_pow ?_
        rw [← hpow]
        exact hhi
      have hmem : EncTower (h + 1) ∈ kids v := by
        refine mem_kids_of_two_pow_range ?_ ?_
        · rw [EncTower_succ]
          exact hlo
        · rw [← hpow]
          exact hhi
      have hself : codeChainCount (h + 1) (EncTower (h + 1)) = 1 := by
        refine codeChainCount_EncTower_stretch (h + 1) (EncTower (h + 1)) (le_refl _) ?_
        have := EncTower_pos_succ h
        omega
      rw [codeChainCount_succ]
      rw [Finset.sum_eq_single (EncTower (h + 1))]
      · exact hself
      · intro u hu hne
        have hlt : u < EncTower (h + 1) := by
          have := hsub hu
          rw [Finset.mem_range] at this
          omega
        exact codeChainCount_eq_zero_of_lt ((height_lt_iff_lt_EncTower u (h + 1)).mpr hlt)
      · intro hnot
        exact absurd hmem hnot


/-- A child's bit value is at most the code. -/
public theorem two_pow_le_of_mem_kids {i v : ℕ} (h : i ∈ kids v) : 2 ^ i ≤ v := by
  rw [← kids_sum_two_pow v]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h

/-- Two different children contribute at least the sum of their bits. -/
public theorem two_pow_add_le_of_mem_kids {i j v : ℕ} (hi : i ∈ kids v) (hj : j ∈ kids v) (hne : i ≠ j) :
    2 ^ i + 2 ^ j ≤ v := by
  rw [← kids_sum_two_pow v]
  have hsub : ({i, j} : Finset ℕ) ⊆ kids v := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · rw [Finset.mem_singleton] at hx
      exact hx ▸ hj
  calc 2 ^ i + 2 ^ j = ({i, j} : Finset ℕ).sum (fun x => 2 ^ x) := by
        rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    _ ≤ (kids v).sum (fun x => 2 ^ x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- **Exactly one of the bits `e`, `e + 1` is set when `2^e ≤ v < 3 · 2^e`.** -/
public theorem exactly_one_bit {v e : ℕ} (hlo : 2 ^ e ≤ v) (hhi : v < 3 * 2 ^ e) :
    (e ∈ kids v ∧ e + 1 ∉ kids v) ∨ (e + 1 ∈ kids v ∧ e ∉ kids v) := by
  have h3 : 3 * 2 ^ e = 2 ^ e + 2 ^ (e + 1) := by rw [pow_succ]; ring
  rcases lt_or_ge v (2 ^ (e + 1)) with hlt | hge
  · left
    refine ⟨mem_kids_of_two_pow_range hlo hlt, ?_⟩
    intro hmem
    have := two_pow_add_le_of_mem_kids (mem_kids_of_two_pow_range hlo hlt) hmem (by omega)
    omega
  · right
    have hlt2 : v < 2 ^ (e + 2) := by
      have : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [show e + 2 = e + 1 + 1 from rfl, pow_succ, pow_succ]; ring
      omega
    refine ⟨mem_kids_of_two_pow_range hge hlt2, ?_⟩
    intro hmem
    have := two_pow_add_le_of_mem_kids hmem (mem_kids_of_two_pow_range hge hlt2) (by omega)
    omega

/-- **The first stretch is exactly `[EncTower h, 3 · EncTower h)`, and it is sharp.**

    Von.codeChainCount_EncTower_stretch_three (h) : EncTower h ≤ v → v < 3 · EncTower h → codeChainCount h v = 1

`VON-C-000474` proved the bound `2 · EncTower h`; the true constant is `3`, which is where `VON-C-000471`'s crossover at `N = 48` comes from at `h = 4`
(`3 · 16 = 48`). A code below `3 · EncTower h` has bits within `[0, EncTower h + 1]`, so its only children of maximal height are `EncTower h` and
`EncTower h + 1`, each contributing `1`; `exactly_one_bit` says exactly one of the two is present. -/
public theorem codeChainCount_EncTower_stretch_three :
    ∀ (h v : ℕ), EncTower h ≤ v → v < 3 * EncTower h → codeChainCount h v = 1
  | 0, v, hlo, hhi => by
      rw [EncTower_zero] at hhi
      omega
  | 1, v, hlo, hhi => by
      rw [EncTower_one] at hlo hhi
      have hv : v = 1 ∨ v = 2 := by omega
      rcases hv with rfl | rfl <;> decide
  | h + 2, v, hlo, hhi => by
      have hE : EncTower (h + 2) = 2 ^ EncTower (h + 1) := EncTower_succ (h + 1)
      have hlt_pow : v < 2 ^ (EncTower (h + 1) + 2) := by
        have : 2 ^ (EncTower (h + 1) + 2) = 4 * 2 ^ EncTower (h + 1) := by
          rw [show EncTower (h + 1) + 2 = EncTower (h + 1) + 1 + 1 from rfl, pow_succ, pow_succ]
          ring
        omega
      have hsub : kids v ⊆ Finset.range (EncTower (h + 1) + 2) :=
        kids_subset_range_of_lt_two_pow hlt_pow
      have hones : ∀ u ∈ kids v, u ≤ EncTower (h + 1) + 1 := by
        intro u hu
        have := hsub hu
        rw [Finset.mem_range] at this
        omega
      have hbig : codeChainCount (h + 1) (EncTower (h + 1)) = 1 :=
        codeChainCount_EncTower_stretch_three (h + 1) _ (le_refl _) (by
          have := EncTower_pos_succ h
          omega)
      have hbig2 : codeChainCount (h + 1) (EncTower (h + 1) + 1) = 1 :=
        codeChainCount_EncTower_stretch_three (h + 1) _ (by omega) (by
          have := EncTower_pos_succ h
          omega)
      have hzero : ∀ u ∈ kids v, u ≠ EncTower (h + 1) → u ≠ EncTower (h + 1) + 1 →
          codeChainCount (h + 1) u = 0 := by
        intro u hu h1 h2
        have hle := hones u hu
        have hlt : u < EncTower (h + 1) := by omega
        exact codeChainCount_eq_zero_of_lt ((height_lt_iff_lt_EncTower u (h + 1)).mpr hlt)
      rw [codeChainCount_succ]
      rcases exactly_one_bit hlo (by rw [← hE]; exact hhi) with ⟨hm, hn⟩ | ⟨hm, hn⟩
      · rw [Finset.sum_eq_single (EncTower (h + 1))]
        · exact hbig
        · intro u hu hne
          exact hzero u hu hne (fun h => hn (h ▸ hu))
        · intro hnot
          exact absurd hm hnot
      · rw [Finset.sum_eq_single (EncTower (h + 1) + 1)]
        · exact hbig2
        · intro u hu hne
          exact hzero u hu (fun h => hn (h ▸ hu)) hne
        · intro hnot
          exact absurd hm hnot


/-- The bit `a` is set in `2^a + 2^b` when `a < b`: reducing mod `2^(a+1)` leaves `2^a`, whose own bit survives. -/
public theorem mem_kids_two_pow_add_two_pow_left {a b : ℕ} (hlt : a < b) :
    a ∈ kids (2 ^ a + 2 ^ b) := by
  have hmod : (2 ^ a + 2 ^ b) % 2 ^ (a + 1) = 2 ^ a := by
    obtain ⟨d, hd⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
    subst hd
    rw [pow_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have ht : (2 ^ a + 2 ^ b).testBit a = true := by
    have h1 : ((2 ^ a + 2 ^ b) % 2 ^ (a + 1)).testBit a = (2 ^ a + 2 ^ b).testBit a := by
      rw [Nat.testBit_mod_two_pow]
      simp
    have h2 : ((2 ^ a + 2 ^ b) % 2 ^ (a + 1)).testBit a = true := by
      rw [hmod, Nat.testBit_two_pow]
      simp
    rwa [← h1]
  simpa [kids, Nat.mem_bitIndices] using ht

/-- The bit `b` is set in `2^a + 2^b` when `a < b`: it is the leading bit. -/
public theorem mem_kids_two_pow_add_two_pow_right {a b : ℕ} (hlt : a < b) :
    b ∈ kids (2 ^ a + 2 ^ b) := by
  have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hlt
  have h2 : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by rw [pow_succ]; ring
  refine mem_kids_of_two_pow_range (Nat.le_add_left _ _) ?_
  omega

/-- **A code that is the sum of two distinct powers has exactly those two children** — the case `a < b`. -/
public theorem kids_two_pow_add_two_pow_lt {a b : ℕ} (hlt : a < b) :
    kids (2 ^ a + 2 ^ b) = {a, b} := by
  have ha := mem_kids_two_pow_add_two_pow_left hlt
  have hb := mem_kids_two_pow_add_two_pow_right hlt
  refine Finset.Subset.antisymm ?_ ?_
  · intro c hc
    by_contra hnot
    rw [Finset.mem_insert, Finset.mem_singleton] at hnot
    push Not at hnot
    obtain ⟨hca, hcb⟩ := hnot
    have hab : a ≠ b := Nat.ne_of_lt hlt
    have hac : a ≠ c := fun h => hca h.symm
    have hbc : b ≠ c := fun h => hcb h.symm
    have hset : ({a, b, c} : Finset ℕ) ⊆ kids (2 ^ a + 2 ^ b) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => 2 ^ i) hset
      (fun _ _ _ => Nat.zero_le _)
    rw [kids_sum_two_pow] at hle
    have h3 : ({a, b, c} : Finset ℕ).sum (fun i => 2 ^ i) = 2 ^ a + 2 ^ b + 2 ^ c := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]
      ring
    rw [h3] at hle
    have : 0 < 2 ^ c := Nat.pow_pos (by norm_num)
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

/-- **A code that is the sum of two distinct powers has exactly those two children.**

    Von.kids_two_pow_add_two_pow (a b) (a ≠ b) : kids (2 ^ a + 2 ^ b) = {a, b}

The equality companion of `kids_sum_two_pow` (`Σ_{i ∈ kids v} 2^i = v`): a code cannot carry a bit it does not pay for. -/
public theorem kids_two_pow_add_two_pow {a b : ℕ} (hne : a ≠ b) :
    kids (2 ^ a + 2 ^ b) = {a, b} := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact kids_two_pow_add_two_pow_lt hlt
  · rw [Nat.add_comm, Finset.pair_comm]
    exact kids_two_pow_add_two_pow_lt hgt

/-- **Sharpness of the first stretch.** At `3 · EncTower h` both bits `EncTower (h−1)` and `EncTower (h−1) + 1` are present, so the count is `2`. Together with
`codeChainCount_EncTower_stretch_three` this makes the constant `3` necessary, not merely sufficient. -/
public theorem codeChainCount_EncTower_three_mul (h : ℕ) (hh : 0 < h) :
    codeChainCount h (3 * EncTower h) = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rcases k with _ | k
  · decide
  · have hE : EncTower (k + 1 + 1) = 2 ^ EncTower (k + 1) := EncTower_succ (k + 1)
    have hthree : 3 * EncTower (k + 1 + 1) = 2 ^ EncTower (k + 1) + 2 ^ (EncTower (k + 1) + 1) := by
      rw [hE]; ring
    have hne : EncTower (k + 1) ≠ EncTower (k + 1) + 1 := by omega
    have hpos : 0 < EncTower (k + 1) := EncTower_pos_succ k
    rw [hthree, codeChainCount_succ, kids_two_pow_add_two_pow hne, Finset.sum_pair hne]
    have h1 : codeChainCount (k + 1) (EncTower (k + 1)) = 1 :=
      codeChainCount_EncTower_stretch_three (k + 1) _ (le_refl _) (by omega)
    have h2 : codeChainCount (k + 1) (EncTower (k + 1) + 1) = 1 :=
      codeChainCount_EncTower_stretch_three (k + 1) _ (by omega) (by omega)
    rw [h1, h2]


/-- **The full count.** Below `4 · EncTower (h+1)` a code's rung-`(h+2)` chain count is exactly the number of its children among the two children of maximal
height, `EncTower (h+1)` and `EncTower (h+1) + 1`:

    Von.codeChainCount_full_count (h) (v) :
      v < 4 · EncTower (h+2) →
      codeChainCount (h+2) v = #{u ∈ kids v : u = EncTower (h+1) ∨ u = EncTower (h+1) + 1}

Children below `EncTower (h+1)` have height `< h+1` and contribute `0`; the two named children each contribute `1` by the first-stretch theorem. This replaces the
enumeration in `von-e-225`: the shares in that table are now arithmetic. -/
public theorem codeChainCount_full_count (h v : ℕ)
    (hv : v < 4 * EncTower (h + 2)) :
    codeChainCount (h + 2) v
      = ((kids v).filter (fun u => u = EncTower (h + 1) ∨ u = EncTower (h + 1) + 1)).card := by
  have hE : EncTower (h + 2) = 2 ^ EncTower (h + 1) := EncTower_succ (h + 1)
  have hpow : 4 * EncTower (h + 2) = 2 ^ (EncTower (h + 1) + 2) := by
    rw [hE]
    rw [show EncTower (h + 1) + 2 = EncTower (h + 1) + 1 + 1 from rfl, pow_succ, pow_succ]
    ring
  have hsub : kids v ⊆ Finset.range (EncTower (h + 1) + 2) := by
    refine kids_subset_range_of_lt_two_pow ?_
    rw [← hpow]
    exact hv
  have hpos : 0 < EncTower (h + 1) := EncTower_pos_succ h
  have hone : codeChainCount (h + 1) (EncTower (h + 1)) = 1 :=
    codeChainCount_EncTower_stretch_three (h + 1) _ (le_refl _) (by omega)
  have hone2 : codeChainCount (h + 1) (EncTower (h + 1) + 1) = 1 :=
    codeChainCount_EncTower_stretch_three (h + 1) _ (by omega) (by omega)
  rw [codeChainCount_succ]
  have hcongr : ∀ u ∈ kids v,
      codeChainCount (h + 1) u
        = (if u = EncTower (h + 1) ∨ u = EncTower (h + 1) + 1 then 1 else 0) := by
    intro u hu
    have hle : u ≤ EncTower (h + 1) + 1 := by
      have := hsub hu
      rw [Finset.mem_range] at this
      omega
    rcases lt_or_ge u (EncTower (h + 1)) with hlt2 | hge
    · have hzero : codeChainCount (h + 1) u = 0 :=
        codeChainCount_eq_zero_of_lt ((height_lt_iff_lt_EncTower u (h + 1)).mpr hlt2)
      rw [hzero]
      split
      · omega
      · rfl
    · have hsplit : u = EncTower (h + 1) ∨ u = EncTower (h + 1) + 1 := by omega
      rcases hsplit with heq | heq
      · rw [heq, hone]
        split
        · rfl
        · omega
      · rw [heq, hone2]
        split
        · rfl
        · omega
  rw [Finset.sum_congr rfl hcongr, ← Finset.card_filter]


/-- **The range `4 · EncTower (h+2)` is sharp.** At `v = 4 · EncTower (h+2)` the only child is `EncTower (h+1) + 2`, which is neither of the two counted children, so the
formula predicts `0` while the count is `1`. -/
public theorem codeChainCount_full_count_range_sharp (h : ℕ) (hh : 0 < h) :
    codeChainCount (h + 2) (4 * EncTower (h + 2))
      ≠ ((kids (4 * EncTower (h + 2))).filter
          (fun u => u = EncTower (h + 1) ∨ u = EncTower (h + 1) + 1)).card := by
  have hE : EncTower (h + 2) = 2 ^ EncTower (h + 1) := EncTower_succ (h + 1)
  have hpow : 4 * EncTower (h + 2) = 2 ^ (EncTower (h + 1) + 2) := by
    rw [hE, show EncTower (h + 1) + 2 = EncTower (h + 1) + 1 + 1 from rfl, pow_succ, pow_succ]
    ring
  have hbig : 1 < EncTower (h + 1) := by
    have h1 : EncTower 1 = 1 := by decide
    have h2 : EncTower 1 ≤ EncTower (h + 1) := EncTower_mono (by omega)
    rcases Nat.lt_or_ge 1 (h + 1) with hlt | hge
    · have : EncTower 1 < EncTower (h + 1) := EncTower_strictMono hlt
      omega
    · omega
  have hcnt : codeChainCount (h + 1) (EncTower (h + 1) + 2) = 1 :=
    codeChainCount_EncTower_stretch_three (h + 1) _ (by omega) (by omega)
  rw [hpow, codeChainCount_succ, kids_two_pow, Finset.sum_singleton, hcnt,
    Finset.filter_singleton]
  split
  · omega
  · simp


/-- **Adding a bit above the range just adds the element.** If `R < 2^M` then `2^M + R` has exactly the children of `R` together with `M`. Three cases: below `M` the
`2^M` term is a multiple of `2^(j+1)` and vanishes mod it; at `M` the sum lands in `[2^M, 2^(M+1))`; above `M` both sides have no bit. -/
public theorem kids_two_pow_add_of_lt {M R : ℕ} (hR : R < 2 ^ M) :
    kids (2 ^ M + R) = insert M (kids R) := by
  have hlt : 2 ^ M + R < 2 ^ (M + 1) := by
    have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [pow_succ]; ring
    omega
  have hMmem : M ∈ kids (2 ^ M + R) :=
    mem_kids_of_two_pow_range (by omega) hlt
  ext j
  simp only [kids, List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_insert]
  rcases lt_trichotomy j M with hjm | hje | hjg
  · have hagree : (2 ^ M + R).testBit j = R.testBit j := by
      have e1 : (2 ^ M + R).testBit j = ((2 ^ M + R) % 2 ^ (j + 1)).testBit j := by
        rw [Nat.testBit_mod_two_pow]; simp
      have e2 : R.testBit j = (R % 2 ^ (j + 1)).testBit j := by
        rw [Nat.testBit_mod_two_pow]; simp
      have e3 : (2 ^ M + R) % 2 ^ (j + 1) = R % 2 ^ (j + 1) := by
        have hM2 : 2 ^ M = 2 ^ (j + 1) * 2 ^ (M - j - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hM2, Nat.add_comm, Nat.add_mul_mod_self_left]
      rw [e1, e2, e3]
    rw [hagree]
    constructor
    · intro h
      exact Or.inr h
    · rintro (h | h)
      · omega
      · exact h
  · rw [hje]
    have hMT : (2 ^ M + R).testBit M = true := by
      rwa [kids, List.mem_toFinset, Nat.mem_bitIndices] at hMmem
    rw [hMT]
    simp
  · have hj : 2 ^ (M + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : (2 ^ M + R).testBit j = false := Nat.testBit_lt_two_pow (by omega)
    have h2 : R.testBit j = false := Nat.testBit_lt_two_pow (by omega)
    rw [h1, h2]
    simp
    omega

/-- **`kids` is the inverse of the binary sum.** For any finite set of exponents,

    Von.kids_finset_sum_two_pow (s) : kids (∑ i ∈ s, 2 ^ i) = s

so a code's children are exactly the exponents it is built from. This is the equality companion of `kids_sum_two_pow` in full generality: the two-term case
`kids_two_pow_add_two_pow` is the instance `s = {a, b}`. -/
public theorem kids_finset_sum_two_pow (s : Finset ℕ) :
    kids (s.sum (fun i => 2 ^ i)) = s := by
  induction s using Finset.induction_on_max with
  | empty => simp [kids]
  | insert a s hlt ih =>
    have hbound : s.sum (fun i => 2 ^ i) < 2 ^ a := by
      have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hlt x hx)
      have h1 : s.sum (fun i => 2 ^ i) ≤ (Finset.range a).sum (fun i => 2 ^ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      have h2 : (Finset.range a).sum (fun i => 2 ^ i) = 2 ^ a - 1 := sum_range_two_pow a
      have hpos : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
      omega
    have ha : a ∉ s := fun h => absurd (hlt a h) (Nat.lt_irrefl a)
    rw [Finset.sum_insert ha, kids_two_pow_add_of_lt hbound, ih]


/-- **The whole ladder obeys the bit-subtree recursion.**

    Von.sum_ladder_rec (v) :
      Σ_{n ≤ H v} codeChainCount n v = 1 + Σ_{i ∈ kids v} Σ_{n ≤ H i} codeChainCount n i

Read as an invariant: the total number of code chains through `v`, summed over every rung, satisfies exactly the one-line
recursion satisfied by the size of `v`'s binary subtree. The ladder and the subtree are the same object, and every
per-rung statement in this arc is a slice of one identity. -/
public theorem sum_ladder_rec (v : ℕ) :
    (Finset.range (H v + 1)).sum (fun n => codeChainCount n v)
      = 1 + (kids v).sum (fun i => (Finset.range (H i + 1)).sum (fun n => codeChainCount n i)) := by
  rw [Finset.sum_range_succ', codeChainCount_zero, Nat.add_comm]
  congr 1
  simp only [codeChainCount_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hlt : H i < H v := height_kid_lt hi
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_).symm
  intro x hx hx'
  rw [Finset.mem_range] at hx hx'
  exact codeChainCount_eq_zero_of_lt (by omega)

public theorem codeChainCount_two_eight : codeChainCount 2 8 = 2 := by decide

/-- **No invariant of the code alone fixes the rung count.** `4` and `8` are single-bit codes of height `3` with one child
each, and their rung-`2` counts differ — `1` against `2`, because `kids 4 = {2}` and `kids 8 = {3}` and those two bits
carry different numbers of grandchildren. So `(n, H v, #kids v)` does not determine `codeChainCount n v`: any
characterisation has to descend into the bits, which is what `sum_ladder_rec` does at the level of the whole ladder. -/
public theorem no_characterisation_by_height_and_arity :
    ∃ u v : ℕ, H u = H v ∧ (kids u).card = (kids v).card
      ∧ codeChainCount 2 u ≠ codeChainCount 2 v := by
  refine ⟨4, 8, ?_, ?_, ?_⟩
  · rw [height_four, height_eight]
  · rw [kids_four, kids_eight]
    decide
  · rw [codeChainCount_two_four, codeChainCount_two_eight]
    decide

/-- The height of the tower is its own index. -/
public theorem height_EncTower_self (h : ℕ) : H (EncTower h) = h := by
  have h1 : ¬ (H (EncTower h) < h) := by
    rw [height_lt_iff_lt_EncTower]
    exact Nat.lt_irrefl _
  have h2 : H (EncTower h) < h + 1 := by
    rw [height_lt_iff_lt_EncTower]
    exact EncTower_lt_succ h
  omega

/-- **The whole ladder through the tower sums to its index plus one.**

    Von.sum_ladder_EncTower (h) : Σ_{n ≤ h} codeChainCount n (EncTower h) = h + 1

`EncTower 5 = 65536` and `EncTower 6 = 2^65536`; the number of code chains through either, counted over every rung, is
`6` and `7`. The tower's individual rung counts are what this arc has been computing one rung at a time; their sum is
linear in the height, which is the cleanest statement that the tower is a *spine* rather than a bushy tree. -/
public theorem sum_ladder_EncTower (h : ℕ) :
    (Finset.range (h + 1)).sum (fun n => codeChainCount n (EncTower h)) = h + 1 := by
  induction h with
  | zero => simp [codeChainCount_zero]
  | succ k ih =>
    have hH : H (EncTower (k + 1)) = k + 1 := height_EncTower_self (k + 1)
    have hk : H (EncTower k) = k := height_EncTower_self k
    rw [show k + 1 + 1 = H (EncTower (k + 1)) + 1 by rw [hH]]
    rw [sum_ladder_rec, kids_EncTower_succ k, Finset.sum_singleton]
    rw [show H (EncTower k) + 1 = k + 1 by rw [hk]]
    rw [ih, hH]
    omega


/-- **The level-full ladder depends only on the height.** Two codes of the same height have the same level-full chain count
at every rung: the level-full children of `v` are all `u < v` of lower height, which is exactly `range (EncTower (H v))`
(`levelFull_kids_eq_range`), so the rung recursion never looks at `v` again.

This is what makes the whole level-full side a one-variable object. The code side is not (`-000481`:
`no_characterisation_by_height_and_arity`), and the deficit is precisely the comparison between a one-variable and a
two-variable sequence. -/
public theorem levelFull_chainCount_eq_of_height {r u v : ℕ} (huv : H u = H v) :
    (levelFull H).chainCount r u = (levelFull H).chainCount r v := by
  induction r with
  | zero => rfl
  | succ r _ =>
    rw [levelFull_chainCount_succ_weighted, levelFull_chainCount_succ_weighted, huv]

/-- **The level-full block aggregate is a single ladder value.** Summing the rung-`r` level-full chain count over every code
below `EncTower (h+1)` gives exactly the rung-`(r+1)` level-full count at `EncTower (h+1)`:

    Von.sum_levelFull_block (r h) :
      Σ_{v < EncTower (h+1)} chainCount_full r v = chainCount_full (r+1) (EncTower (h+1))

So the denominator of the block share is one entry of the level-full ladder, not an aggregate. Together with
`sum_deficit_succ` this reduces every full-block share to a comparison of two recursively defined sequences. -/
public theorem sum_levelFull_block (r h : ℕ) :
    (Finset.range (EncTower (h + 1))).sum (fun v => (levelFull H).chainCount r v)
      = (levelFull H).chainCount (r + 1) (EncTower (h + 1)) := by
  rw [levelFull_chainCount_succ]
  exact congrArg
    (fun n => (Finset.range (EncTower n)).sum (fun u => (levelFull H).chainCount r u))
    (height_EncTower_self (h + 1)).symm

/-- **The block deficit is one ladder value minus a known aggregate.**

    Von.sum_deficit_succ_ladder (n h) :
      Σ_{v < EncTower (h+1)} deficit (n+1) v
        = chainCount_full (n+2) (EncTower (h+1)) − 2^(EncTower h − 1) · Σ_{w < EncTower h} codeChainCount n w

`sum_deficit_succ` expressed the same quantity with an explicit census on the level side and the tower recursion on the code
side; `sum_levelFull_block` collapses the census to a single level-full ladder value. The share at a full block is now a
ratio of two recursively defined sequences — `L (n+1) (h+1) = Σ_{j≤h} (EncTower (j+1) − EncTower j) · L n j` against the
`min`-step code recursion — which is the form in which the peak can be attacked. -/
public theorem sum_deficit_succ_ladder (n h : ℕ) :
    (Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v)
      = (levelFull H).chainCount (n + 1 + 1) (EncTower (h + 1))
        - 2 ^ (EncTower h - 1) * (Finset.range (EncTower h)).sum (fun w => codeChainCount n w) := by
  rw [sum_deficit_succ, sum_levelFull_block]


/-- **The level-full support is exactly `[0, H v]`.** `chainCount_full r v` is positive precisely when `r ≤ H v`, mirroring
`codeChainCount_pos_iff`. Forward: a child `u < EncTower (H v)` has `H u < H v`, so if `H v ≤ r` every term of the rung
sum vanishes. Backward: the witness `EncTower r` is a child whenever `r < H v`, and has height exactly `r`. -/
public theorem levelFull_chainCount_pos_iff {r v : ℕ} :
    0 < (levelFull H).chainCount r v ↔ r ≤ H v := by
  induction r generalizing v with
  | zero =>
    have h1 : (levelFull H).chainCount 0 v = 1 := rfl
    rw [h1]
    simp
  | succ r ih =>
    rw [levelFull_chainCount_succ]
    constructor
    · intro hpos
      by_contra hcon
      rw [not_le] at hcon
      have hzero : ∀ u ∈ Finset.range (EncTower (H v)), (levelFull H).chainCount r u = 0 := by
        intro u hu
        rw [Finset.mem_range] at hu
        have hltH : H u < H v := (height_lt_iff_lt_EncTower u (H v)).mpr hu
        have hnr : ¬ (r ≤ H u) := by omega
        exact Nat.eq_zero_of_not_pos ((ih (v := u)).not.mpr hnr)
      rw [Finset.sum_eq_zero hzero] at hpos
      exact absurd hpos (lt_irrefl 0)
    · intro hle
      have hlt : EncTower r < EncTower (H v) := by
        rw [EncTower_strictMono.lt_iff_lt]
        omega
      have hpos : 0 < (levelFull H).chainCount r (EncTower r) := by
        rw [ih, height_EncTower_self]
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun u => (levelFull H).chainCount r u)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt))

/-- **The level ladder drops to zero one step past the height.** `L (h+1) h = 0` while `L h h > 0`, so `L · h` is *not*
non-decreasing in `r`: the naive monotonicity `L r h ≤ L (r+1) h` — the auxiliary I proposed for the peak — is false. -/
public theorem levelLadder_top_zero (h : ℕ) :
    (levelFull H).chainCount (h + 1) (EncTower h) = 0 := by
  have hnr : ¬ (h + 1 ≤ H (EncTower h)) := by
    rw [height_EncTower_self]
    omega
  exact Nat.eq_zero_of_not_pos (levelFull_chainCount_pos_iff.not.mpr hnr)

public theorem levelLadder_top_pos (h : ℕ) :
    0 < (levelFull H).chainCount h (EncTower h) := by
  rw [levelFull_chainCount_pos_iff, height_EncTower_self]


/-- **The level-full ladder**, as a function of rung and height: the level-full chain count at the tower of that height.
Every level-full quantity in this arc is an evaluation of this one object, and `levelFull_chainCount_eq_ladder` says so:
the count at an arbitrary code is `levelLadder r (H v)`. -/
@[expose] public noncomputable def levelLadder (r h : ℕ) : ℕ := (levelFull H).chainCount r (EncTower h)

/-- The weight of rung `j`: how many codes sit at height exactly `j`. -/
@[expose] public def ladderWeight (j : ℕ) : ℕ := EncTower (j + 1) - EncTower j

public theorem levelLadder_zero (h : ℕ) : levelLadder 0 h = 1 := by
  rw [levelLadder]
  rfl

/-- **The ladder recursion**, in one variable: rung `r+1` at height `h` is rung `r` at every lower height, weighted by the
size of that height's class. This is `levelFull_chainCount_succ_weighted` read through the definition. -/
public theorem levelLadder_succ (r h : ℕ) :
    levelLadder (r + 1) h = (Finset.range h).sum (fun j => levelLadder r j * ladderWeight j) := by
  rw [levelLadder, levelFull_chainCount_succ_weighted, height_EncTower_self h]
  simp [levelLadder, ladderWeight]

/-- **Any level-full count is a ladder value at its own height.** -/
public theorem levelFull_chainCount_eq_ladder (r v : ℕ) :
    (levelFull H).chainCount r v = levelLadder r (H v) := by
  rw [levelLadder]
  exact levelFull_chainCount_eq_of_height (height_EncTower_self (H v)).symm

/-- **The block level census is one ladder value**, restated in the named vocabulary. -/
public theorem sum_levelFull_block_ladder (r h : ℕ) :
    (Finset.range (EncTower (h + 1))).sum (fun v => levelLadder r (H v))
      = levelLadder (r + 1) (h + 1) := by
  have h1 : ∀ v ∈ Finset.range (EncTower (h + 1)), levelLadder r (H v) = (levelFull H).chainCount r v :=
    fun v _ => (levelFull_chainCount_eq_ladder r v).symm
  rw [Finset.sum_congr rfl h1, sum_levelFull_block, levelLadder]

/-- **The block deficit as two ladder values.** The share at a full block is a ratio of `levelLadder` entries and the code
aggregate. -/
public theorem sum_deficit_succ_ladder_named (n h : ℕ) :
    (Finset.range (EncTower (h + 1))).sum
        (fun v => (levelFull H).chainCount (n + 1) v - codeChainCount (n + 1) v)
      = levelLadder (n + 1 + 1) (h + 1)
        - 2 ^ (EncTower h - 1) * (Finset.range (EncTower h)).sum (fun w => codeChainCount n w) := by
  rw [sum_deficit_succ_ladder, levelLadder]

/-- The support of the ladder is exactly `[0, h]`, in ladder notation. -/
public theorem levelLadder_pos_iff (r h : ℕ) : 0 < levelLadder r h ↔ r ≤ h := by
  rw [levelLadder, levelFull_chainCount_pos_iff, height_EncTower_self]

public theorem ladderWeight_zero : ladderWeight 0 = 1 := by
  simp [ladderWeight]

/-- The weights telescope to the tower: the height classes below `h` partition `EncTower h`. -/
public theorem sum_ladderWeight (h : ℕ) :
    (Finset.range h).sum ladderWeight = EncTower h := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ladderWeight]
    have hle : EncTower k ≤ EncTower (k + 1) := EncTower_mono (by omega)
    omega

/-- The first rung of the ladder is the tower itself. -/
public theorem levelLadder_one (h : ℕ) : levelLadder 1 h = EncTower h := by
  have h1 := levelLadder_succ 0 h
  simp only [levelLadder_zero, one_mul] at h1
  rw [show (1 : ℕ) = 0 + 1 from rfl, h1, sum_ladderWeight]


/-- **An executable twin of the level ladder.** `levelLadder` cannot be evaluated: it computes `(levelFull H).chainCount`,
whose `kids` filters by `H`, and `H` is not computable. This function is the same recursion written directly on the
weights — it needs only `EncTower` at numerals, which *is* computable — so the ladder's values become kernel-checkable
numerals rather than computed claims. -/
public def ladderC : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, h => (Finset.range h).sum (fun j => ladderC r j * ladderWeight j)

/-- The executable twin agrees with the ladder everywhere. Both sides satisfy the same recursion in `r`, and the recursion
determines the value. -/
public theorem levelLadder_eq_ladderC (r h : ℕ) : levelLadder r h = ladderC r h := by
  induction r generalizing h with
  | zero => rw [levelLadder_zero]; rfl
  | succ r ih =>
    rw [levelLadder_succ]
    simp only [ih]
    rfl

/-- **The ladder at height `4`.** `1, 16, 53, 62, 24` and then zero: rung `r` of the level-full ladder at the tower of
height `4` is a kernel-checked numeral, and the peak is at `r = 3`. -/
public theorem ladder_row_four :
    levelLadder 0 4 = 1 ∧ levelLadder 1 4 = 16 ∧ levelLadder 2 4 = 53
      ∧ levelLadder 3 4 = 62 ∧ levelLadder 4 4 = 24 ∧ levelLadder 5 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [levelLadder_eq_ladderC] <;> decide

/-- **The ladder at height `5`.** `1, 65536, 1048373, 3472622, 4062264, 1572480`, then zero — the peak at `r = 4`. Every
entry is a kernel-checked numeral; none required materialising `EncTower 6`. -/
public theorem ladder_row_five :
    levelLadder 0 5 = 1 ∧ levelLadder 1 5 = 65536 ∧ levelLadder 2 5 = 1048373
      ∧ levelLadder 3 5 = 3472622 ∧ levelLadder 4 5 = 4062264 ∧ levelLadder 5 5 = 1572480
      ∧ levelLadder 6 5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [levelLadder_eq_ladderC] <;> decide

/-- **The ladder at height `3`**, for comparison: `1, 4, 5, 2`, peak at `r = 2`. -/
public theorem ladder_row_three :
    levelLadder 0 3 = 1 ∧ levelLadder 1 3 = 4 ∧ levelLadder 2 3 = 5
      ∧ levelLadder 3 3 = 2 ∧ levelLadder 4 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [levelLadder_eq_ladderC] <;> decide

/-- The peak at height `4` is at rung `3`, strictly above its neighbours — the smallest instance of the phenomenon the
share table measures, now a kernel-checked fact rather than a computed table entry. -/
public theorem ladder_peak_four :
    levelLadder 2 4 < levelLadder 3 4 ∧ levelLadder 4 4 < levelLadder 3 4 := by
  obtain ⟨_, _, h2, h3, h4, _⟩ := ladder_row_four
  rw [h2, h3, h4]
  decide

/-- The peak at height `5` is at rung `4`. -/
public theorem ladder_peak_five :
    levelLadder 3 5 < levelLadder 4 5 ∧ levelLadder 5 5 < levelLadder 4 5 := by
  obtain ⟨_, _, _, h3, h4, h5, _⟩ := ladder_row_five
  rw [h3, h4, h5]
  decide


/-- **The ladder is bounded by the tower's power.** Rung `r` at height `h` is at most `EncTower h ^ r`: each rung is a
weighted sum over `j < h`, the weights total `EncTower h` (`sum_ladderWeight`), and every lower rung is itself bounded.

So `1 ≤ levelLadder r h ≤ EncTower h ^ r` on the support `r ≤ h` — a two-sided bracket whose lower end is
`levelLadder_pos_iff` and whose upper end is the only bound the peak estimate `#765` needs on the *small* side. -/
public theorem levelLadder_le_pow (r h : ℕ) : levelLadder r h ≤ EncTower h ^ r := by
  induction r generalizing h with
  | zero => rw [levelLadder_zero]; simp
  | succ r ih =>
    rw [levelLadder_succ]
    have hkey : ∀ j ∈ Finset.range h,
        levelLadder r j * ladderWeight j ≤ EncTower h ^ r * ladderWeight j := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h1 : levelLadder r j ≤ EncTower j ^ r := ih j
      have h2 : EncTower j ^ r ≤ EncTower h ^ r :=
        Nat.pow_le_pow_left (EncTower_mono hj.le) r
      exact Nat.mul_le_mul_right _ (le_trans h1 h2)
    refine le_trans (Finset.sum_le_sum hkey) ?_
    rw [← Finset.mul_sum, sum_ladderWeight, pow_succ, Nat.mul_comm]

/-- The bracket, with the lower end from the support theorem. -/
public theorem levelLadder_bracket (r h : ℕ) (hr : r ≤ h) :
    1 ≤ levelLadder r h ∧ levelLadder r h ≤ EncTower h ^ r :=
  ⟨Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ((levelLadder_pos_iff r h).mpr hr)),
    levelLadder_le_pow r h⟩


/-- **The Pascal relation for the ladder.** Rung `r+1` at height `h+1` is rung `r+1` at height `h` plus `w h` times rung `r`
at height `h`: in the generating function `f_h(x) = Σ_r L r h · x^r` this is the factor `(1 + x · w h)`. -/
public theorem levelLadder_succ_height (r h : ℕ) :
    levelLadder (r + 1) (h + 1) = levelLadder (r + 1) h + ladderWeight h * levelLadder r h := by
  rw [levelLadder_succ, Finset.sum_range_succ, ← levelLadder_succ]
  ring

/-- **The r-th elementary symmetric function of the weights**, computed by the Pascal recursion
`e_r(w_0..w_h) = e_r(w_0..w_{h-1}) + w_h · e_{r-1}(w_0..w_{h-1})`. -/
@[expose] public def ladderEsymm : ℕ → ℕ → ℕ
  | 0, _ => 1
  | (r + 1), h => Nat.rec 0 (fun h' ih => ih + ladderWeight h' * ladderEsymm r h') h

/-- **Closed form: the ladder row is an elementary symmetric polynomial.** `levelLadder r h` is the `r`-th elementary
symmetric function of the `h` weights `ladderWeight 0, …, ladderWeight (h−1)` — equivalently the coefficient of `x^r` in
`Π_{j<h} (1 + x · ladderWeight j)`.

This replaces the recursion as the compact description of the ladder: the rung table, the peak question and the increment
recursion all become statements about `e_r` of a fixed weight sequence. -/
public theorem levelLadder_eq_ladderEsymm (r h : ℕ) : levelLadder r h = ladderEsymm r h := by
  induction h generalizing r with
  | zero =>
    rcases r with _ | r
    · rw [levelLadder_zero]; rfl
    · rw [levelLadder_succ, Finset.sum_range_zero]; rfl
  | succ h ih =>
    rcases r with _ | r
    · rw [levelLadder_zero]; rfl
    · rw [levelLadder_succ_height, ih (r + 1), ih r]; rfl

/-- The empty product of weights is `1`. -/
public theorem ladderEsymm_zero_left (h : ℕ) : ladderEsymm 0 h = 1 := rfl

/-- The Pascal step, as a rewrite rule. -/
public theorem ladderEsymm_succ_right (r h : ℕ) :
    ladderEsymm (r + 1) (h + 1) = ladderEsymm (r + 1) h + ladderWeight h * ladderEsymm r h := rfl

/-- Above the diagonal the elementary symmetric function vanishes. -/
public theorem ladderEsymm_eq_zero_of_lt {r h : ℕ} (hr : h < r) : ladderEsymm r h = 0 := by
  rw [← levelLadder_eq_ladderEsymm]
  exact Nat.eq_zero_of_not_pos ((levelLadder_pos_iff r h).not.mpr (by omega))

/-- The top rung is the product of all the weights. -/
public theorem ladderEsymm_self (h : ℕ) :
    ladderEsymm h h = (Finset.range h).prod ladderWeight := by
  induction h with
  | zero => rfl
  | succ k ih =>
    rw [ladderEsymm_succ_right, ih, Finset.prod_range_succ,
      ladderEsymm_eq_zero_of_lt (by omega), Nat.zero_add, Nat.mul_comm]

/-- **The weights are super-increasing**: each weight is at least the sum of all smaller ones. This is the property that
puts the ladder's peak at the top rung rather than in the middle: in `Π_{j<h}(1 + x·w j)` the largest factor dominates, so
the coefficients are still rising when `x`-degree reaches `h−1`.

`ladderWeight j ≥ Σ_{i<j} ladderWeight i` is `EncTower (j+1) − EncTower j ≥ EncTower j`, i.e. `2·EncTower j ≤ 2^(EncTower j)`. -/
public theorem ladderWeight_ge_sum_below (j : ℕ) :
    (Finset.range j).sum ladderWeight ≤ ladderWeight j := by
  rw [sum_ladderWeight, ladderWeight, EncTower_succ]
  have h2 : 2 * EncTower j ≤ 2 ^ EncTower j := Nat.mul_le_pow (by norm_num) (EncTower j)
  omega

/-- The first weights, for reference: `1` and `2`. These are exactly the cases where `ladderWeight j = Σ_{i<j} ladderWeight i`,
so the super-increasing inequality above is sharp at `j = 1, 2`. -/
public theorem ladderWeight_one : ladderWeight 1 = 1 := by
  rw [ladderWeight, EncTower_one, EncTower_two]

public theorem ladderWeight_two : ladderWeight 2 = 2 := by
  rw [ladderWeight, EncTower_two, EncTower_three]


/-- The top rung of the ladder is the full product of the weights, in ladder notation. -/
public theorem levelLadder_self_eq_prod (h : ℕ) :
    levelLadder h h = (Finset.range h).prod ladderWeight := by
  rw [levelLadder_eq_ladderEsymm, ladderEsymm_self]

/-- **The rung below the top carries at least the full product.** Stated with `h+1` so the induction is on `h`:

    (P) : Π_{j ≤ h} w_j ≤ L h (h+1)

Step: `L (h+1) (h+2) = L (h+1) (h+1) + w_{h+1} · L h (h+1)` by the Pascal relation; drop the non-negative first term
and apply the induction hypothesis to the second. So one term of the Pascal sum already suffices — no subset machinery. -/
public theorem prod_le_levelLadder_succ (h : ℕ) :
    (Finset.range (h + 1)).prod ladderWeight ≤ levelLadder h (h + 1) := by
  induction h with
  | zero =>
    rw [Finset.prod_range_one, ladderWeight_zero, levelLadder_zero]
  | succ k ih =>
    rw [levelLadder_succ_height k (k + 1), Finset.prod_range_succ,
      Nat.mul_comm ((Finset.range (k + 1)).prod ladderWeight) (ladderWeight (k + 1))]
    exact le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_left _ _)

/-- **The top of the ladder is not its maximum: the rung below beats it.** `L h h` is the full product of the weights, and
`L (h-1) h` carries at least that product, so the ladder turns *down* at its last step.

Together with `levelLadder_top_zero` (everything above `h` vanishes) this makes `L (h-1) h` the maximum of the ladder over
all rungs `r ≥ h-1` — the upper half of the peak, with the lower half still the open estimate `#769`. -/
public theorem levelLadder_self_le_pred (h : ℕ) (hh : 1 ≤ h) :
    levelLadder h h ≤ levelLadder (h - 1) h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [levelLadder_self_eq_prod]
  have := prod_le_levelLadder_succ k
  simpa using this

/-- **The rung below the top dominates every rung at or above it.** Above height `h` the ladder is zero
(`levelLadder_top_zero`), and at height `h` the rung `h-1` beats the full product (`levelLadder_self_le_pred`). So the
upper half of the peak is settled: `levelLadder (h-1) h` is the maximum over `r ≥ h-1`, at every height.

The lower half — `L r h ≤ L (h-1) h` for `r ≤ h-2` — is the remaining case of `#769`. -/
public theorem levelLadder_pred_is_max_above (h r : ℕ) (hh : 1 ≤ h) (hr : h ≤ r) :
    levelLadder r h ≤ levelLadder (h - 1) h := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · rw [← heq]
    exact levelLadder_self_le_pred h hh
  · have hzero : levelLadder r h = 0 := by
      rw [levelLadder_eq_ladderEsymm]
      exact ladderEsymm_eq_zero_of_lt hlt
    rw [hzero]
    exact Nat.zero_le _


/-- **The elementary symmetric function of an arbitrary weight sequence**, by the same Pascal recursion the ladder uses.
`ladderEsymm` is the case `w = ladderWeight`. -/
@[expose] public def esymmSeq (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | (r + 1), h => Nat.rec 0 (fun h' ih => ih + w h' * esymmSeq w r h') h

/-- The Pascal step for `esymmSeq`. -/
public theorem esymmSeq_succ (w : ℕ → ℕ) (r h : ℕ) :
    esymmSeq w (r + 1) (h + 1) = esymmSeq w (r + 1) h + w h * esymmSeq w r h := rfl

public theorem esymmSeq_zero (w : ℕ → ℕ) (h : ℕ) : esymmSeq w 0 h = 1 := rfl

/-- `ladderEsymm` is `esymmSeq` at the ladder's own weights. -/
public theorem ladderEsymm_eq_esymmSeq (r h : ℕ) :
    ladderEsymm r h = esymmSeq ladderWeight r h := by
  induction r generalizing h with
  | zero => rfl
  | succ r ih =>
    induction h with
    | zero => rfl
    | succ k ihk =>
      rw [ladderEsymm_succ_right, esymmSeq_succ, ihk, ih k]

/-- Above the diagonal an elementary symmetric function vanishes. -/
public theorem esymmSeq_eq_zero_of_lt (w : ℕ → ℕ) {r h : ℕ} (hr : h < r) : esymmSeq w r h = 0 := by
  induction h generalizing r with
  | zero =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rfl
  | succ k ih =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [esymmSeq_succ, ih (r := r' + 1) (by omega), ih (r := r') (by omega)]
    simp

/-- The top symmetric function is the full product, for any weight sequence. -/
public theorem esymmSeq_self (w : ℕ → ℕ) (h : ℕ) :
    esymmSeq w h h = (Finset.range h).prod w := by
  induction h with
  | zero => rfl
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, esymmSeq_succ,
      esymmSeq_eq_zero_of_lt w (Nat.lt_succ_self k), Nat.zero_add, Nat.mul_comm]

/-- **The last step of the symmetric-function ladder is a drop, provided `w 0 ≤ 1`.**

    Von.esymmSeq_prod_le (w) (hw : w 0 ≤ 1) (h) : Π_{j ≤ h} w j ≤ esymmSeq w h (h+1)

Same induction as `prod_le_levelLadder_succ`: one term of one Pascal step carries the whole product. **`w 0 ≤ 1` is the
only hypothesis** — no monotonicity, no super-increasing property. My earlier claim that the drop needed no hypothesis at
all was wrong: `w = (2, 3)` gives `e_1 = 5 < 6 = e_2`. -/
public theorem esymmSeq_prod_le (w : ℕ → ℕ) (hw : w 0 ≤ 1) (h : ℕ) :
    (Finset.range (h + 1)).prod w ≤ esymmSeq w h (h + 1) := by
  induction h with
  | zero =>
    rw [Finset.prod_range_one, esymmSeq]
    exact hw
  | succ k ih =>
    rw [esymmSeq_succ, Finset.prod_range_succ,
      Nat.mul_comm ((Finset.range (k + 1)).prod w) (w (k + 1))]
    exact le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_left _ _)

/-- **The drop at the top of the symmetric-function ladder.** -/
public theorem esymmSeq_self_le_pred (w : ℕ → ℕ) (hw : w 0 ≤ 1) (h : ℕ) (hh : 1 ≤ h) :
    esymmSeq w h h ≤ esymmSeq w (h - 1) h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [esymmSeq_self]
  exact esymmSeq_prod_le w hw k

/-- The ladder's own drop is the instance `w = ladderWeight`, whose first weight is `1`. -/
public theorem esymmSeq_self_le_pred_ladder (h : ℕ) (hh : 1 ≤ h) :
    ladderEsymm h h ≤ ladderEsymm (h - 1) h := by
  rw [ladderEsymm_eq_esymmSeq, ladderEsymm_eq_esymmSeq]
  exact esymmSeq_self_le_pred ladderWeight (by rw [ladderWeight_zero]) h hh

/-- The weight sequence `2, 3, 4, …`, whose first weight exceeds `1`. -/
@[expose] public def wShiftTwo : ℕ → ℕ := fun j => j + 2

/-- **Without the hypothesis the drop fails**: `w = (2, 3)` gives `e_1 = 5 < 6 = e_2`. -/
public theorem esymmSeq_drop_fails_without_w0 :
    esymmSeq wShiftTwo 1 2 = 5 ∧ esymmSeq wShiftTwo 2 2 = 6 := by
  constructor <;> decide

/-- **But the hypothesis is not necessary**: the same sequence at `h = 3` still drops (`24 ≤ 26`). So `w 0 ≤ 1` is a
condition the induction needs, not the exact threshold. -/
public theorem esymmSeq_drop_holds_with_larger_w0 :
    esymmSeq wShiftTwo 2 3 = 26 ∧ esymmSeq wShiftTwo 3 3 = 24 := by
  constructor <;> decide


/-- **The complement sum** `Σ_{j<h} Π_{i<h, i≠j} w i`: the elementary symmetric function one below the top, written so that
its recursion is one line. `esymmComp w (h+1) = Π_{i<h} w i + w h · esymmComp w h` — the subsets of size `h` inside
`{0..h}` either omit `h` (there is one, with product `Π_{i<h}`) or contain it (each subset of `{0..h−1}` of size `h−1`,
times `w h`). -/
@[expose] public def esymmComp (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (h + 1) => (Finset.range h).prod w + w h * esymmComp w h

public theorem esymmComp_zero (w : ℕ → ℕ) : esymmComp w 0 = 0 := rfl

public theorem esymmComp_succ (w : ℕ → ℕ) (h : ℕ) :
    esymmComp w (h + 1) = (Finset.range h).prod w + w h * esymmComp w h := rfl

/-- **The complement sum is the rung below the top.** -/
public theorem esymmComp_eq (w : ℕ → ℕ) (k : ℕ) :
    esymmComp w (k + 1) = esymmSeq w k (k + 1) := by
  induction k with
  | zero =>
    rw [esymmComp_succ, Finset.prod_range_zero, esymmComp_zero, Nat.mul_zero, Nat.add_zero]
    rfl
  | succ k ih =>
    rw [esymmComp_succ, esymmSeq_succ (r := k) (h := k + 1), esymmSeq_self, ih]

/-- The drop, restated as a statement about the complement sum. -/
public theorem esymmComp_ge_prod_iff_drop (w : ℕ → ℕ) (k : ℕ) :
    esymmComp w (k + 1) ≥ (Finset.range (k + 1)).prod w
      ↔ esymmSeq w (k + 1) (k + 1) ≤ esymmSeq w k (k + 1) := by
  rw [esymmComp_eq, esymmSeq_self]

/-- **The drop propagates: it only has to be checked once.** If the rung below the top is at least the product at height
`h`, the same holds one height up, because `Π_h` alone already dominates `Π_{h+1} − w_h·Π_h`:

    Π_h + w_h·comp_h ≥ Π_h·w_h  ⟺  comp_h ≥ Π_h·(w_h − 1)/w_h

and `comp_h ≥ Π_h` is stronger than that. This is why `w 0 ≤ 1` at the base is *sufficient*: the base is the only place the
hypothesis is used. It is also why the hypothesis is not sharp — `(2, 3, 4)` fails the base and the height-`2` step yet
holds at height `3`, because `comp_2 = 5` was close enough to `Π_2 = 6`. -/
public theorem esymmComp_step (w : ℕ → ℕ) (h : ℕ)
    (hb : esymmComp w h ≥ (Finset.range h).prod w) :
    esymmComp w (h + 1) ≥ (Finset.range (h + 1)).prod w := by
  rw [esymmComp_succ, Finset.prod_range_succ]
  have h2 : (Finset.range h).prod w * w h
      ≤ (Finset.range h).prod w + w h * (Finset.range h).prod w := by
    have hw : w h ≤ 1 + w h := Nat.le_add_left _ _
    calc (Finset.range h).prod w * w h ≤ (Finset.range h).prod w * (1 + w h) :=
          Nat.mul_le_mul_left _ hw
      _ = (Finset.range h).prod w + (Finset.range h).prod w * w h := by
            rw [Nat.mul_add, Nat.mul_one]
      _ = (Finset.range h).prod w + w h * (Finset.range h).prod w := by
            rw [Nat.mul_comm ((Finset.range h).prod w) (w h)]
  exact le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)


/-- **The complement sum is the product times the reciprocal sum.**

    Von.esymmComp_rat_eq (w) (hw : ∀ j, w j ≠ 0) (h) :
      (esymmComp w h : ℚ) / (((Finset.range h).prod w : ℕ) : ℚ) = Σ_{j<h} 1 / (w j : ℚ)

Read off the recursion `comp (h+1) = Π_h + w_h·comp_h`: dividing by `Π_{h+1} = Π_h·w_h` splits it into `1/w_h` plus
`comp_h/Π_h`. This is the complement identity `e_{h−1} = e_h · Σ 1/w_j` in ratio form, and it needs no subset machinery. -/
public theorem esymmComp_rat_eq (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (h : ℕ) :
    (esymmComp w h : ℚ) / (((Finset.range h).prod w : ℕ) : ℚ)
      = (Finset.range h).sum (fun j => 1 / (w j : ℚ)) := by
  induction h with
  | zero => rw [esymmComp_zero]; simp
  | succ k ih =>
    rw [esymmComp_succ, Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
    push_cast
    have hPk : (∏ j ∈ Finset.range k, (w j : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast hw j)
    have hwk : (w k : ℚ) ≠ 0 := by exact_mod_cast hw k
    field_simp
    ring

/-- **The sharp threshold for the drop.** Since `e_{h−1} = comp h` and `e_h = Π_{h−1}`, and `comp/Π` is the reciprocal sum,
the rung below the top is at least the top exactly when the reciprocals sum to at least `1`:

    Von.esymmComp_ge_prod_iff_recip (hw : ∀ j, w j ≠ 0) (k) :
      esymmComp w (k+1) ≥ Π_{j≤k} w j  ↔  1 ≤ Σ_{j≤k} 1 / (w j : ℚ)

This explains both witnesses of `-000490`: `(2,3)` has `1/2 + 1/3 < 1` and fails, `(2,3,4)` has `1/2+1/3+1/4 > 1` and holds. -/
public theorem esymmComp_ge_prod_iff_recip (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ) :
    esymmComp w (k + 1) ≥ (Finset.range (k + 1)).prod w
      ↔ 1 ≤ (Finset.range (k + 1)).sum (fun j => 1 / (w j : ℚ)) := by
  have hPpos : (0 : ℚ) < (((Finset.range (k + 1)).prod w : ℕ) : ℚ) := by
    have hne : (Finset.range (k + 1)).prod w ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hw j)
    exact_mod_cast Nat.pos_of_ne_zero hne
  rw [← esymmComp_rat_eq w hw (k + 1)]
  constructor
  · intro hle
    rw [le_div_iff₀ hPpos, one_mul]
    exact_mod_cast hle
  · intro hle
    rw [le_div_iff₀ hPpos, one_mul] at hle
    exact_mod_cast hle

/-- **The drop at the top of the symmetric-function ladder, characterised exactly.**

    Von.esymm_drop_iff_recip (hw : ∀ j, w j ≠ 0) (k) :
      esymmSeq w k (k+1) ≥ esymmSeq w (k+1) (k+1)  ↔  1 ≤ Σ_{j≤k} 1 / (w j : ℚ)

This is a necessary *and* sufficient condition, not a hypothesis chosen because an induction needed one: the earlier
`w 0 ≤ 1` (`-000489`) is the special case `1/w_0 ≥ 1`, which is why it worked and why it was not sharp. -/
public theorem esymm_drop_iff_recip (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ) :
    esymmSeq w k (k + 1) ≥ esymmSeq w (k + 1) (k + 1)
      ↔ 1 ≤ (Finset.range (k + 1)).sum (fun j => 1 / (w j : ℚ)) := by
  rw [← esymmComp_eq, esymmSeq_self]
  exact esymmComp_ge_prod_iff_recip w hw k

/-- **The threshold separates the two witnesses.** With `w = (2, 3, 4, …)` the reciprocal sum is `5/6 < 1` over two terms and
`13/12 ≥ 1` over three — exactly the heights where `esymmSeq_drop_fails_without_w0` (5 < 6) and
`esymmSeq_drop_holds_with_larger_w0` (24 ≤ 26) put the failure and the success. The threshold is a characterisation, not a
sufficient condition. -/
public theorem esymmComp_threshold_witnesses :
    (Finset.range 2).sum (fun j => 1 / (wShiftTwo j : ℚ)) < 1
      ∧ 1 ≤ (Finset.range 3).sum (fun j => 1 / (wShiftTwo j : ℚ)) := by
  constructor <;>
    simp [wShiftTwo, Finset.sum_range_succ] <;> norm_num


/-- **The r-th elementary symmetric function as a sum over `r`-element subsets.** This is the form in which *which subsets*
contribute can be discussed, which the one-line recursion `esymmSeq` cannot express — the reason `-000493` records for
reopening the subset interface. -/
@[expose] public noncomputable def esymmSub (w : ℕ → ℕ) (r h : ℕ) : ℕ :=
  (Finset.powersetCard r (Finset.range h)).sum (fun s => s.prod w)

public theorem esymmSub_zero (w : ℕ → ℕ) (h : ℕ) : esymmSub w 0 h = 1 := by
  rw [esymmSub, Finset.powersetCard_zero]
  simp

/-- **The Pascal step, by splitting the `(r+1)`-subsets of `range (h+1)` into those containing `h` and those not.**
`powersetCard_succ_insert` gives the split; `sum_union` needs disjointness (an `(r+1)`-subset of `range h` cannot contain
`h`); `sum_image` needs `insert h` injective off `h`; `prod_insert` turns `Π (insert h t)` into `w h * Π t`. -/
public theorem esymmSub_succ_right (w : ℕ → ℕ) (r h : ℕ) :
    esymmSub w (r + 1) (h + 1) = esymmSub w (r + 1) h + w h * esymmSub w r h := by
  have hnot : h ∉ Finset.range h := Finset.notMem_range_self
  have hdisj : Disjoint (Finset.powersetCard (r + 1) (Finset.range h))
      (Finset.image (insert h) (Finset.powersetCard r (Finset.range h))) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rw [Finset.mem_image] at hb
    obtain ⟨t, _, rfl⟩ := hb
    have hna : h ∉ a := fun hc => hnot ((Finset.mem_powersetCard.mp ha).1 hc)
    exact hna (hab ▸ Finset.mem_insert_self h t)
  have hinj : Set.InjOn (insert h) ((Finset.powersetCard r (Finset.range h) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro a ha b hb hab
    have hna : h ∉ a := fun hc => hnot ((Finset.mem_powersetCard.mp ha).1 hc)
    have hnb : h ∉ b := fun hc => hnot ((Finset.mem_powersetCard.mp hb).1 hc)
    have := congrArg (fun s => s.erase h) hab
    simpa [Finset.erase_insert hna, Finset.erase_insert hnb] using this
  have key : ∀ t ∈ Finset.powersetCard r (Finset.range h), (insert h t).prod w = w h * t.prod w := by
    intro t ht
    exact Finset.prod_insert (fun hc => hnot ((Finset.mem_powersetCard.mp ht).1 hc))
  rw [esymmSub, Finset.range_add_one, Finset.powersetCard_succ_insert hnot r, Finset.sum_union hdisj,
    Finset.sum_image hinj, Finset.sum_congr rfl key, ← Finset.mul_sum]
  rfl

/-- **The two forms agree.** -/
public theorem esymmSub_eq_esymmSeq (w : ℕ → ℕ) (r h : ℕ) :
    esymmSub w r h = esymmSeq w r h := by
  induction h generalizing r with
  | zero =>
    rcases r with _ | r
    · rw [esymmSub_zero, esymmSeq_zero]
    · rw [esymmSub, Finset.range_zero,
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty,
        esymmSeq_eq_zero_of_lt w (Nat.zero_lt_succ r)]
  | succ h ih =>
    rcases r with _ | r
    · rw [esymmSub_zero, esymmSeq_zero]
    · rw [esymmSub_succ_right, ih (r + 1), ih r, esymmSeq_succ]


/-- `esymmSub` is monotone in the weight sequence. This is the reduction tool: a theorem proved for
one weight sequence transfers to every sequence above it coordinatewise, so it suffices to settle
the *minimal* member of a family. It is why the geometric sequence `1,1,2,4,8,…` is the decisive
test case for the super-increasing family. -/
public theorem esymmSub_mono {w w' : ℕ → ℕ} (h : ∀ j, w j ≤ w' j) (r hh : ℕ) :
    esymmSub w r hh ≤ esymmSub w' r hh := by
  refine Finset.sum_le_sum (fun s _ => ?_)
  exact Finset.prod_le_prod (fun i _ => h i)

/-- The least super-increasing sequence with `w 0 = 1` at length 5: `1, 1, 2, 4, 8`, where each
term equals the sum of its predecessors from index 2 on. -/
@[expose] public def refW : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | _ => 0

public theorem refW_super_increasing : refW 1 + refW 2 + refW 3 ≤ refW 4 ∧ refW 0 + refW 1 ≤ refW 2 := by
  decide

public theorem esymmSub_refW_three : esymmSub refW 3 5 = 190 := by decide

public theorem esymmSub_refW_four : esymmSub refW 4 5 = 184 := by decide

/-- **The bare super-increasing hypothesis does not put the peak at the top.** `w = 1,1,2,4,8` is
super-increasing with `w 0 = 1`, yet `e_4 = 184 < 190 = e_3`, so the peak of `r ↦ e_r` sits at
`r = 3 = h - 2` rather than at `h - 1`. Measured first (`von-e-227`), kernel-checked here. -/
public theorem super_increasing_does_not_put_peak_at_top :
    esymmSub refW 4 5 < esymmSub refW 3 5 := by
  rw [esymmSub_refW_four, esymmSub_refW_three]
  decide

/-- The next sequence in the family, `1, 1, 2, 4, 14`, reaches **equality** at the top: `e_4 = e_3`.
This locates the threshold for the last coordinate exactly at `14 = 7/4 · (1+1+2+4)`. -/
@[expose] public def refW14 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 14
  | _ => 0

public theorem esymmSub_refW14_three : esymmSub refW14 3 5 = 316 := by decide

public theorem esymmSub_refW14_four : esymmSub refW14 4 5 = 316 := by decide

public theorem refW14_top_is_tie : esymmSub refW14 4 5 = esymmSub refW14 3 5 := by
  rw [esymmSub_refW14_four, esymmSub_refW14_three]


/-- Nothing to choose from nothing: asking for more elements than the sequence has gives `0`. -/
public theorem esymmSub_eq_zero_of_lt (w : ℕ → ℕ) {r h : ℕ} (hr : h < r) : esymmSub w r h = 0 := by
  rw [esymmSub, Finset.powersetCard_eq_empty.mpr (by simpa using hr), Finset.sum_empty]

/-- **The step into the peak is affine in the last weight, with the previous step as its slope.**

For a sequence of length `k+3` whose last weight is `x = w (k+2)`,

    e_{k+2} − e_{k+1}  =  (top margin of the length-(k+2) prefix)  +  x · (peak step of that prefix)

so as `x` varies with the prefix fixed the margin is a straight line whose slope is the *earlier*
peak step. This is why the failing set in `von-e-227` was a contiguous interval with a single
boundary: a nonzero slope gives exactly one zero, and `e_{k+1} ≥ e_{k+2}` is then decided on one
side of it.

It is pure rewriting — two applications of the Pascal step `esymmSub_succ_right` — with no
induction: the statement *is* the Pascal relation read as a linear function of the last coordinate. -/
public theorem esymmSub_peakStep_succ (w : ℕ → ℕ) (k : ℕ) :
    ((esymmSub w (k + 2) (k + 3) : ℤ) - (esymmSub w (k + 1) (k + 3) : ℤ))
      = ((esymmSub w (k + 2) (k + 2) : ℤ) - (esymmSub w (k + 1) (k + 2) : ℤ))
        + (w (k + 2) : ℤ)
            * ((esymmSub w (k + 1) (k + 2) : ℤ) - (esymmSub w k (k + 2) : ℤ)) := by
  have e1 : (esymmSub w (k + 2) (k + 3) : ℤ)
      = (esymmSub w (k + 2) (k + 2) : ℤ)
        + (w (k + 2) : ℤ) * (esymmSub w (k + 1) (k + 2) : ℤ) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, show k + 3 = (k + 1) + 1 + 1 from rfl,
      esymmSub_succ_right]
    push_cast
    ring
  have e2 : (esymmSub w (k + 1) (k + 3) : ℤ)
      = (esymmSub w (k + 1) (k + 2) : ℤ)
        + (w (k + 2) : ℤ) * (esymmSub w k (k + 2) : ℤ) := by
    rw [show k + 3 = k + 1 + 1 + 1 from rfl, show k + 2 = k + 1 + 1 from rfl,
      esymmSub_succ_right]
    push_cast
    ring
  rw [e1, e2]
  ring

/-- **The margin above the peak obeys a one-term recursion.** For a sequence of length `k+2` the
margin between the top rung and the rung below it is the last weight times the same margin one
length down, minus the product of the prefix. Together with `esymmSub_peakStep_succ` this pins the
peak: the slope at each length is the previous step, and the intercept is this margin.

The multiplier is `w (k+1)`, the last weight of a length-`k+2` sequence. An earlier statement used
`w (k+2)` and was arithmetically wrong; the two indices then appeared side by side in the unsolved
goal, which is how the error was caught. -/
public theorem esymmSub_topMargin_succ (w : ℕ → ℕ) (k : ℕ) :
    ((esymmSub w (k + 2) (k + 2) : ℤ) - (esymmSub w (k + 1) (k + 2) : ℤ))
      = (w (k + 1) : ℤ)
          * ((esymmSub w (k + 1) (k + 1) : ℤ) - (esymmSub w k (k + 1) : ℤ))
        - (esymmSub w (k + 1) (k + 1) : ℤ) := by
  have e1 : (esymmSub w (k + 2) (k + 2) : ℤ)
      = (esymmSub w (k + 2) (k + 1) : ℤ)
        + (w (k + 1) : ℤ) * (esymmSub w (k + 1) (k + 1) : ℤ) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, esymmSub_succ_right]
    push_cast
    ring
  have e2 : (esymmSub w (k + 1) (k + 2) : ℤ)
      = (esymmSub w (k + 1) (k + 1) : ℤ)
        + (w (k + 1) : ℤ) * (esymmSub w k (k + 1) : ℤ) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, esymmSub_succ_right]
    push_cast
    ring
  have e3 : (esymmSub w (k + 2) (k + 1) : ℤ) = 0 := by
    rw [esymmSub_eq_zero_of_lt w (show k + 1 < k + 2 by omega)]
    norm_num
  rw [e1, e2, e3]
  ring

/-- The counterexample family `(1, 1, 2, 4, x)`, parameterised by its last weight. -/
@[expose] public def refFam (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => x
  | _ => 0

/-- The family agrees with its `x = 0` member on the prefix that the prefix sums use. -/
public theorem refFam_eq_on_prefix (x j : ℕ) (hj : j < 4) : refFam x j = refFam 0 j := by
  interval_cases j <;> rfl

/-- Hence every `esymmSub` confined to a prefix of length four is independent of `x`. -/
public theorem esymmSub_refFam_prefix (x r : ℕ) (_hr : r ≤ 4) :
    esymmSub (refFam x) r 4 = esymmSub (refFam 0) r 4 := by
  refine Finset.sum_congr rfl (fun s hs => ?_)
  refine Finset.prod_congr rfl (fun j hj => ?_)
  exact refFam_eq_on_prefix x j (by
    have := (Finset.mem_powersetCard.mp hs).1 hj
    simpa using this)

public theorem refFam_prefix_e_two : (esymmSub (refFam 0) 2 4 : ℤ) = 21 := by decide

public theorem refFam_prefix_e_three : (esymmSub (refFam 0) 3 4 : ℤ) = 22 := by decide

public theorem refFam_prefix_e_four : (esymmSub (refFam 0) 4 4 : ℤ) = 8 := by decide

/-- **The threshold `14` is derived, not observed.** For every `x`, the peak step at length five is
identically `x − 14`, so `e_3 ≥ e_4` holds exactly when `x ≥ 14`. The measured failing set
`{8, …, 13}` and the tie at `14` are both consequences of this single identity. -/
public theorem refFam_peakStep (x : ℕ) :
    ((esymmSub (refFam x) 4 5 : ℤ) - (esymmSub (refFam x) 3 5 : ℤ)) = (x : ℤ) - 14 := by
  have h := esymmSub_peakStep_succ (refFam x) 2
  rw [esymmSub_refFam_prefix x 2 (by omega), esymmSub_refFam_prefix x 3 (by omega),
    esymmSub_refFam_prefix x 4 (by omega), refFam_prefix_e_two, refFam_prefix_e_three,
    refFam_prefix_e_four] at h
  rw [show refFam x 4 = x from rfl] at h
  linarith

/-- The criterion in the form the conjecture needs: no natural-number subtraction, so no
truncation at zero. -/
public theorem refFam_peak_iff (x : ℕ) :
    esymmSub (refFam x) 3 5 ≤ esymmSub (refFam x) 4 5 ↔ 14 ≤ x := by
  have h := refFam_peakStep x
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hlt' : (esymmSub (refFam x) 4 5 : ℤ) - (esymmSub (refFam x) 3 5 : ℤ) < 0 := by
      rw [h]
      omega
    have hge : (esymmSub (refFam x) 3 5 : ℤ) ≤ (esymmSub (refFam x) 4 5 : ℤ) := by
      exact_mod_cast hle
    omega
  · intro hx
    have hnn : (0 : ℤ) ≤ (esymmSub (refFam x) 4 5 : ℤ) - (esymmSub (refFam x) 3 5 : ℤ) := by
      rw [h]
      omega
    have hle : (esymmSub (refFam x) 3 5 : ℤ) ≤ (esymmSub (refFam x) 4 5 : ℤ) := by omega
    exact_mod_cast hle

/-- `refFam` subsumes the two witnesses already in the library: `refW = refFam 8` and
`refW14 = refFam 14`. Proved here so the overlap is machine-checked rather than silent; the
consolidation (deleting `refW`/`refW14` and restating their two theorems from `refFam_peakStep`) is
deferred, because it rewrites audited declarations for no mathematical gain. -/
public theorem refW_agrees_refFam (j : ℕ) (hj : j < 5) : refW j = refFam 8 j := by
  interval_cases j <;> simp [refW, refFam]

public theorem refW14_agrees_refFam (j : ℕ) (hj : j < 5) : refW14 j = refFam 14 j := by
  interval_cases j <;> simp [refW14, refFam]

/-- The two endpoints, restated from the single affine identity: at `x = 8` the peak step is `-6`
and at `x = 14` it is `0`. Neither numeral is enumerated; both are consequences of
`refFam_peakStep`. -/
public theorem refFam_step_at_eight :
    ((esymmSub (refFam 8) 4 5 : ℤ) - (esymmSub (refFam 8) 3 5 : ℤ)) = -6 := by
  rw [refFam_peakStep 8]; norm_num

public theorem refFam_step_at_fourteen :
    ((esymmSub (refFam 14) 4 5 : ℤ) - (esymmSub (refFam 14) 3 5 : ℤ)) = 0 := by
  rw [refFam_peakStep 14]; norm_num


/-- **The threshold criterion, without division.**

For a sequence of length `k+3`, the peak is at the top (`e_{k+1} ≤ e_{k+2}`) exactly when

    w (k+2) · Σ  ≥  −Δ

where `Δ` is the top margin of the length-`k+2` prefix and `Σ` its peak step. Dividing by `Σ` gives
the threshold `w ≥ −Δ/Σ`; keeping it in this form avoids both the division and the sign case, and
makes the condition checkable by linear arithmetic alone.

`von-e-228` computes `−Δ/Σ` for four families: it is increasing in the length and converges. The
ladder's value is `3, 38/9, 1244892/294821 → 4.2225…`, far below its next weight. -/
public theorem esymmSub_peak_at_top_iff (w : ℕ → ℕ) (k : ℕ) :
    (esymmSub w (k + 1) (k + 3) ≤ esymmSub w (k + 2) (k + 3))
      ↔ -((esymmSub w (k + 2) (k + 2) : ℤ) - (esymmSub w (k + 1) (k + 2) : ℤ))
          ≤ (w (k + 2) : ℤ)
              * ((esymmSub w (k + 1) (k + 2) : ℤ) - (esymmSub w k (k + 2) : ℤ)) := by
  have h := esymmSub_peakStep_succ w k
  have key : (esymmSub w (k + 1) (k + 3) ≤ esymmSub w (k + 2) (k + 3))
      ↔ (0 : ℤ) ≤ (esymmSub w (k + 2) (k + 3) : ℤ) - (esymmSub w (k + 1) (k + 3) : ℤ) := by
    constructor <;> intro hh <;> omega
  rw [key, h]
  constructor <;> intro hh <;> linarith

/-- **Once the peak step turns negative it never turns back**, so the peak is permanently one rung
below the top.

If the top margin `Δ` is negative (the top rung is below the one beneath it — the usual case, and
always the case for the ladder weights) and the peak step `Σ` is negative, then the next peak step
is `Δ + w·Σ`, a sum of two negative terms. No choice of last weight can repair it.

This is why the geometric sequence `1, 1, 2, 4, 8, …` fails at *every* length from five on rather
than at isolated lengths: its peak step first goes negative at length five and is then trapped. It
also means the gap hypothesis cannot be weakened to a bound on the *last* weight alone — the failure
is absorbing. -/
public theorem esymmSub_peakStep_neg_persists (w : ℕ → ℕ) (k : ℕ)
    (hD : (esymmSub w (k + 2) (k + 2) : ℤ) < (esymmSub w (k + 1) (k + 2) : ℤ))
    (hS : (esymmSub w (k + 1) (k + 2) : ℤ) < (esymmSub w k (k + 2) : ℤ)) :
    (esymmSub w (k + 2) (k + 3) : ℤ) < (esymmSub w (k + 1) (k + 3) : ℤ) := by
  have h' : (esymmSub w (k + 2) (k + 3) : ℤ) - (esymmSub w (k + 1) (k + 3) : ℤ) < 0 := by
    rw [esymmSub_peakStep_succ w k]
    nlinarith
  omega

/-- The geometric sequence `1, 1, 2, 4, 8, 16`, the boundary case of the super-increasing family. -/
public def geoW : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 16
  | _ => 0

public theorem geoW_e_three_five : (esymmSub geoW 3 5 : ℤ) = 190 := by decide

public theorem geoW_e_four_five : (esymmSub geoW 4 5 : ℤ) = 184 := by decide

public theorem geoW_e_five_five : (esymmSub geoW 5 5 : ℤ) = 64 := by decide

/-- **The geometric failure is absorbing.** At length five the peak step is `184 − 190 = −6 < 0`
and the top margin is `64 − 184 = −120 < 0`, so by `esymmSub_peakStep_neg_persists` the peak step is
still negative at length six — and therefore at every length after. The sequence `1, 1, 2, 4, 8, 16`
does not have its peak at the top at *any* length from five on, which is a stronger statement than
the single-length refutation of `-000495`. -/
public theorem geoW_peak_drops_at_six :
    (esymmSub geoW 5 6 : ℤ) < (esymmSub geoW 4 6 : ℤ) := by
  have hD : (esymmSub geoW 5 5 : ℤ) < (esymmSub geoW 4 5 : ℤ) := by
    rw [geoW_e_five_five, geoW_e_four_five]
    norm_num
  have hS : (esymmSub geoW 4 5 : ℤ) < (esymmSub geoW 3 5 : ℤ) := by
    rw [geoW_e_four_five, geoW_e_three_five]
    norm_num
  exact esymmSub_peakStep_neg_persists geoW 3 hD hS

/-- `geoW` is the length-six member of the same geometric family as `refW`, which is its first five
terms. Proved so the overlap is machine-checked. There are now four geometric witnesses in the
library (`refW`, `refW14`, `refFam x`, `geoW`); consolidating them into `refFam` is recorded as debt
in `VON-C-000497` rather than done here, because it rewrites audited declarations and paper citations
without changing any statement. -/
public theorem refW_agrees_geoW (j : ℕ) (hj : j < 5) : refW j = geoW j := by
  interval_cases j <;> simp [refW, geoW]


/-- The **top margin** of the length-`k+2` prefix of a weight sequence: the top rung minus the one
below it. Negative for the ladder weights, where the top always drops (`esymm_drop_iff_recip`). -/
@[expose] public noncomputable def topMargin (w : ℕ → ℕ) (k : ℕ) : ℤ :=
  (esymmSub w (k + 2) (k + 2) : ℤ) - (esymmSub w (k + 1) (k + 2) : ℤ)

/-- The **peak step** of the length-`k+2` prefix: the rung below the top minus the one below that.
Positive exactly when the peak is still rising towards the top. -/
@[expose] public noncomputable def peakStep (w : ℕ → ℕ) (k : ℕ) : ℤ :=
  (esymmSub w (k + 1) (k + 2) : ℤ) - (esymmSub w k (k + 2) : ℤ)

/-- The margin recursion in the `topMargin` vocabulary: the margin of the length-`k+3` prefix is the
last weight times the previous margin, minus the product of the length-`k+2` prefix. -/
public theorem topMargin_succ (w : ℕ → ℕ) (k : ℕ) :
    topMargin w (k + 1) = (w (k + 2) : ℤ) * topMargin w k - (esymmSub w (k + 2) (k + 2) : ℤ) := by
  have h := esymmSub_topMargin_succ w (k + 1)
  have e1 : k + 1 + 1 = k + 2 := by omega
  have e2 : k + 1 + 2 = k + 3 := by omega
  simp only [topMargin]
  rw [e1, e2] at h ⊢
  exact h

/-- The affine recursion in the `peakStep` vocabulary. Note the parameter: the underlying theorem at
`k` already relates length `k+3` to length `k+2`, so passing `k` — not `k+1` — is what puts
`peakStep w (k+1)` on the left. Passing `k+1` shifts both indices and the types do not meet; that
was the first form tried here. -/
public theorem peakStep_succ (w : ℕ → ℕ) (k : ℕ) :
    peakStep w (k + 1) = topMargin w k + (w (k + 2) : ℤ) * peakStep w k := by
  have h := esymmSub_peakStep_succ w k
  have e1 : k + 1 + 1 = k + 2 := by omega
  have e2 : k + 1 + 2 = k + 3 := by omega
  simp only [peakStep, topMargin]
  rw [e1, e2] at h ⊢
  exact h

/-- **The monotonicity identity.** The cross product `t_k · s_{k+1} − t_{k+1} · s_k` of consecutive
margin/step pairs collapses to `t_k² + P_k · s_k`, where `P_k` is the product of the prefix.

Every term with the last weight cancels: substituting `t_{k+1} = w t_k − P` and
`s_{k+1} = t_k + w s_k` leaves `t_k² + P s_k` with no `w` in it. So the threshold `x* = −t/s` is
nondecreasing as soon as the peak step is nonnegative, and the size of the weight has no bearing on
monotonicity at all — it only decides the eventual value. -/
public theorem margin_step_cross (w : ℕ → ℕ) (k : ℕ) :
    topMargin w k * peakStep w (k + 1) - topMargin w (k + 1) * peakStep w k
      = topMargin w k ^ 2 + (esymmSub w (k + 2) (k + 2) : ℤ) * peakStep w k := by
  rw [topMargin_succ, peakStep_succ]
  ring

/-- **The threshold is nondecreasing** while the peak is still rising. -/
public theorem xstar_cross_mono (w : ℕ → ℕ) (k : ℕ) (hs : 0 ≤ peakStep w k) :
    0 ≤ topMargin w k * peakStep w (k + 1) - topMargin w (k + 1) * peakStep w k := by
  rw [margin_step_cross]
  have hP : (0 : ℤ) ≤ (esymmSub w (k + 2) (k + 2) : ℤ) := Int.natCast_nonneg _
  nlinarith

/-- **The threshold `x*_k = −t_k / s_k` increases with `k`**, whenever both peak steps are positive.

This is the monotonicity that `von-e-228` measured over six families and could not explain. It is a
cancellation, not an estimate: the weight drops out of the cross product entirely. -/
public theorem xstar_mono_rat (w : ℕ → ℕ) (k : ℕ)
    (hs : 0 < peakStep w k) (hs' : 0 < peakStep w (k + 1)) :
    -(topMargin w k : ℚ) / (peakStep w k : ℚ)
      ≤ -(topMargin w (k + 1) : ℚ) / (peakStep w (k + 1) : ℚ) := by
  have h1 : (0 : ℚ) < (peakStep w k : ℚ) := by exact_mod_cast hs
  have h2 : (0 : ℚ) < (peakStep w (k + 1) : ℚ) := by exact_mod_cast hs'
  have key : (0 : ℚ) ≤ (topMargin w k : ℚ) * (peakStep w (k + 1) : ℚ)
      - (topMargin w (k + 1) : ℚ) * (peakStep w k : ℚ) := by
    exact_mod_cast xstar_cross_mono w k (le_of_lt hs)
  rw [div_le_iff₀ h1]
  have hrw : (-(topMargin w (k + 1) : ℚ) / (peakStep w (k + 1) : ℚ)) * (peakStep w k : ℚ)
      = (-(topMargin w (k + 1) : ℚ) * (peakStep w k : ℚ)) / (peakStep w (k + 1) : ℚ) := by
    ring
  rw [hrw, le_div_iff₀ h2]
  linarith

/-- The same statement in the multiplied form that a proof about limits would use: no division, so
no case analysis on signs. -/
public theorem xstar_le_iff_cross (w : ℕ → ℕ) (k : ℕ)
    (hs : 0 < peakStep w k) (_hs' : 0 < peakStep w (k + 1)) :
    -topMargin w (k + 1) * peakStep w k ≥ -topMargin w k * peakStep w (k + 1) := by
  have h := xstar_cross_mono w k (le_of_lt hs)
  linarith


/-- **The positivity criterion**: the next peak step is positive as soon as the last weight beats the
threshold, `w (k+2) · s_k > −t_k`. This is `esymmSub_peak_at_top_iff` in the `topMargin`/`peakStep`
vocabulary, stated so that nothing needs to be divided. -/
public theorem peakStep_pos_succ (w : ℕ → ℕ) (k : ℕ)
    (h : -topMargin w k < (w (k + 2) : ℤ) * peakStep w k) : 0 < peakStep w (k + 1) := by
  rw [peakStep_succ]
  linarith

/-- `esymmSub` at the ladder's own weights is the ladder itself — the closed form of `VON-C-000484`
read as a subset sum. This is the bridge that lets every small ladder value be taken from
`ladder_row_five` instead of being recomputed. -/
public theorem esymmSub_ladder_eq_levelLadder (r h : ℕ) :
    esymmSub ladderWeight r h = levelLadder r h := by
  rw [esymmSub_eq_esymmSeq, ← ladderEsymm_eq_esymmSeq, ← levelLadder_eq_ladderEsymm]

/-- The sixth ladder weight is at least five: `2^65536 − 65536 ≥ 5`. Stated as a small bound on
purpose — the weight itself is never evaluated, and everything downstream uses only this. -/
public theorem ladderWeight_five_ge : (5 : ℤ) ≤ (ladderWeight 5 : ℤ) := by
  have hE5 : EncTower 5 = 65536 := by decide
  have hbig : (65541 : ℕ) ≤ 2 ^ 65536 := by
    have h17 : (65541 : ℕ) < 2 ^ 17 := by norm_num
    have hmono : (2 : ℕ) ^ 17 ≤ 2 ^ 65536 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hval : ladderWeight 5 = 2 ^ 65536 - 65536 := by
    rw [ladderWeight, EncTower_succ, hE5]
  have hnat : 5 ≤ ladderWeight 5 := by
    rw [hval]
    omega
  exact_mod_cast hnat

/-- The margin of the length-5 ladder prefix, read off the kernel-checked row. -/
public theorem ladder_topMargin_three : topMargin ladderWeight 3 = -2489784 := by
  unfold topMargin
  obtain ⟨_, _, _, _, h4, h5, _⟩ := ladder_row_five
  rw [esymmSub_ladder_eq_levelLadder, esymmSub_ladder_eq_levelLadder, h5, h4]
  norm_num

/-- The peak step of the length-5 ladder prefix, read off the kernel-checked row. -/
public theorem ladder_peakStep_three : peakStep ladderWeight 3 = 589642 := by
  unfold peakStep
  obtain ⟨_, _, _, h3, h4, _, _⟩ := ladder_row_five
  rw [esymmSub_ladder_eq_levelLadder, esymmSub_ladder_eq_levelLadder, h4, h3]
  norm_num

/-- **The ladder's peak is at the top for six weights — a length no evaluation could reach.**

The peak step at length six is `t_3 + w_5 · s_3 = −2489784 + w_5 · 589642`. The weight `w_5` is
`2^65536 − 65536`, which cannot be evaluated, and the coefficients `t_3, s_3` are the kernel-checked
small values above. Positivity therefore reduces to `5 · 589642 > 2489784`, i.e. `2948210 > 2489784`,
together with `w_5 ≥ 5`.

That is the point of the criterion: **the enormous weight enters the proof only through a small
bound**, so the peak stays checkable at every length rather than only at the lengths where the
coefficients fit in a machine word. `ladder_peak_five` reached length five by enumeration; this
reaches six, and the same step repeats at any length whose ratios admit a bound of this shape. -/
public theorem ladder_peakStep_four_pos : 0 < peakStep ladderWeight 4 := by
  refine peakStep_pos_succ ladderWeight 3 ?_
  rw [ladder_topMargin_three, ladder_peakStep_three]
  have := ladderWeight_five_ge
  nlinarith

/-- The same content with no auxiliary vocabulary: the fourth rung of the six-weight ladder does not
exceed the fifth. -/
public theorem ladder_rung_four_le_five :
    esymmSub ladderWeight 4 6 ≤ esymmSub ladderWeight 5 6 := by
  have h := ladder_peakStep_four_pos
  unfold peakStep at h
  have e1 : (4 + 1 : ℕ) = 5 := rfl
  have e2 : (4 + 2 : ℕ) = 6 := rfl
  rw [e1, e2] at h
  omega


/-- **The top margin in reciprocal form**: `−t_k / P = Σ_{j<k+2} 1/w_j − 1`.

This is the complement identity `e_{m−1} = e_m · Σ 1/w_j` divided by the product, with `m = k+2`: the margin is
`P − e_{m−1} = P(1 − Σ 1/w_j)`. It is the first half of the threshold's reciprocal form, and it needed no new machinery
because `esymmComp_rat_eq` already contained it. The second half — the peak step as `P(Σ 1/w_j − e_2(1/w))` — is the
duality at index two and is not yet available. -/
public theorem topMargin_rat_eq (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ) :
    (-topMargin w k : ℚ) / (((Finset.range (k + 2)).prod w : ℕ) : ℚ)
      = (Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) - 1 := by
  have hsub : esymmSub w (k + 1) (k + 2) = esymmComp w (k + 2) := by
    rw [esymmSub_eq_esymmSeq, show k + 2 = k + 1 + 1 from by omega, ← esymmComp_eq w (k + 1)]
  have htop : topMargin w k
      = (esymmSub w (k + 2) (k + 2) : ℤ) - (esymmComp w (k + 2) : ℤ) := by
    unfold topMargin
    rw [hsub]
  have hP : esymmSub w (k + 2) (k + 2) = (Finset.range (k + 2)).prod w := by
    rw [esymmSub_eq_esymmSeq, esymmSeq_self]
  have hPq : (((Finset.range (k + 2)).prod w : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast hw j)
  have hnum : (-topMargin w k : ℚ)
      = (esymmComp w (k + 2) : ℚ) - (((Finset.range (k + 2)).prod w : ℕ) : ℚ) := by
    rw [htop, hP]
    push_cast
    ring
  have hcomp := esymmComp_rat_eq w hw (k + 2)
  rw [hnum, sub_div, hcomp, div_self hPq]


/-- **The second complement sum**: `e_{m−2}` of `m` weights, the rung two below the top.

Recursion read off Pascal's step `e_{m-2}^{(m)} = e_{m-2}^{(m-1)} + w_{m-1}·e_{m-3}^{(m-1)}`, where the first term is
`esymmComp w (m-1)` — the rung below the top of the shorter sequence — and the second is this quantity one length down.
The base `e_0^{(2)} = 1` is what `esymmComp w 1 = 1` supplies. -/
@[expose] public def esymmComp2 (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | (h + 2) => esymmComp w (h + 1) + w (h + 1) * esymmComp2 w (h + 1)

public theorem esymmComp2_zero (w : ℕ → ℕ) : esymmComp2 w 0 = 0 := rfl

public theorem esymmComp2_one (w : ℕ → ℕ) : esymmComp2 w 1 = 0 := rfl

public theorem esymmComp2_succ (w : ℕ → ℕ) (h : ℕ) :
    esymmComp2 w (h + 2) = esymmComp w (h + 1) + w (h + 1) * esymmComp2 w (h + 1) := rfl

/-- **The pair sum** `τ_m = Σ_{i<j<m} 1/(w_i w_j)`, written by its recursion `τ_{m+1} = τ_m + σ_m/w_m`. That identity *is*
the pair sum: the pairs over `m+1` elements are the pairs over `m`, together with the pairs formed by the new element. -/
@[expose] public noncomputable def recipPair (w : ℕ → ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | (m + 2) =>
      recipPair w (m + 1)
        + (1 / (w (m + 1) : ℚ)) * ((Finset.range (m + 1)).sum (fun j => 1 / (w j : ℚ)))

/-- The rung below the top in `esymmSub` form, so both inductions below use one vocabulary. -/
public theorem esymmComp_eq_esymmSub (w : ℕ → ℕ) (k : ℕ) :
    esymmComp w (k + 1) = esymmSub w k (k + 1) := by
  rw [esymmComp_eq, esymmSub_eq_esymmSeq]

/-- **The second complement sum is the rung two below the top.** -/
public theorem esymmComp2_eq (w : ℕ → ℕ) (h : ℕ) :
    esymmComp2 w (h + 2) = esymmSub w h (h + 2) := by
  induction h with
  | zero =>
    rw [esymmComp2_succ, esymmComp2_one, Nat.mul_zero, Nat.add_zero, esymmComp_eq_esymmSub]
    rw [show (2 : ℕ) = 0 + 2 from rfl, esymmSub_zero, esymmSub_zero]
  | succ k ih =>
    rw [esymmComp2_succ, esymmComp_eq_esymmSub, ih]
    conv_rhs =>
      rw [esymmSub_succ_right (w := w) (r := k) (h := k + 1 + 1)]

/-- **The base of the ratio identity**: at `m = 2` the second complement is `1` and `P_2 = w_0 w_1`, so
`e_0/P_2 = 1/(w_0 w_1)`, which is exactly `τ_2`. -/
public theorem esymmComp2_rat_eq_two (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) :
    (esymmComp2 w 2 : ℚ) / (((Finset.range 2).prod w : ℕ) : ℚ) = recipPair w 2 := by
  rw [esymmComp2_succ, esymmComp2_one, Nat.mul_zero, Nat.add_zero, esymmComp_eq_esymmSub,
    esymmSub_zero, recipPair, recipPair, Finset.sum_range_one, Finset.prod_range_succ,
    Finset.prod_range_one, Nat.cast_one, Nat.cast_mul, show (0 : ℕ) + 1 = 1 from rfl]
  have h0 : (w 0 : ℚ) ≠ 0 := by exact_mod_cast hw 0
  have h1 : (w 1 : ℚ) ≠ 0 := by exact_mod_cast hw 1
  field_simp
  ring


/-- **The second complement ratio is the pair sum, multiplied through**: `e_{m−2} = τ_m · P_m`.

Stated multiplied rather than divided: dividing is what makes the recursion awkward, and the step becomes pure algebra.
The left side is `e_{m−1} + w·e_{m−2}`; the right side expands to `τ_{m−1}·P_{m−1}·w + σ_{m−1}·P_{m−1}`; the induction
hypothesis handles `w·e_{m−2}` and the complement identity supplies `e_{m−1} = P_{m−1}·σ_{m−1}`. -/
public theorem esymmComp2_mul_eq (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (h : ℕ) :
    (esymmComp2 w (h + 2) : ℚ)
      = recipPair w (h + 2) * (((Finset.range (h + 2)).prod w : ℕ) : ℚ) := by
  induction h with
  | zero =>
    rw [esymmComp2_succ, esymmComp2_one, Nat.mul_zero, Nat.add_zero, esymmComp_eq_esymmSub,
      esymmSub_zero, recipPair, recipPair, Finset.sum_range_one, Finset.prod_range_succ,
      Finset.prod_range_one, Nat.cast_one, Nat.cast_mul, show (0 : ℕ) + 1 = 1 from rfl]
    have h0 : (w 0 : ℚ) ≠ 0 := by exact_mod_cast hw 0
    have h1 : (w 1 : ℚ) ≠ 0 := by exact_mod_cast hw 1
    field_simp
    ring
  | succ k ih =>
    have hcomp : (esymmComp w (k + 2) : ℚ)
        = (∏ j ∈ Finset.range (k + 2), (w j : ℚ))
            * (Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) := by
      have hh := esymmComp_rat_eq w hw (k + 2)
      rw [Nat.cast_prod] at hh
      have hP : (∏ j ∈ Finset.range (k + 2), (w j : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast hw j)
      field_simp at hh
      linarith [hh]
    -- canonicalise every index to the `k + 2` / `k + 3` shape: `Nat.add` recurses on its
    -- second argument, so `k + 2` reduces but `2 + k` does not, and the two are not defeq.
    rw [esymmComp2_succ, show k + 1 + 1 = k + 2 from rfl, Nat.cast_add, Nat.cast_mul, ih]
    rw [show k + 1 + 2 = k + 3 from rfl, Finset.prod_range_succ (n := k + 2), Nat.cast_mul]
    conv_rhs =>
      rw [show k + 3 = (k + 1) + 2 from by omega, recipPair]
    push_cast at hcomp ⊢
    simp only [one_div, show k + 1 + 1 = k + 2 from by omega]
    rw [hcomp]
    ring_nf
    have hw2 : (w (2 + k) : ℚ) ≠ 0 := by exact_mod_cast hw (2 + k)
    field_simp [hw2]


/-- **The peak step factors through the reciprocals**: `s_k = P_m·(σ_m − τ_m)`.

The rung below the top is `esymmComp` and the rung two below is `esymmComp2`, so the step between them is their
difference; dividing by the product splits it into `σ − τ` by the two complement identities. -/
public theorem peakStep_rat_eq (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ) :
    (peakStep w k : ℚ) / (((Finset.range (k + 2)).prod w : ℕ) : ℚ)
      = (Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) - recipPair w (k + 2) := by
  have hsub : peakStep w k
      = (esymmComp w (k + 2) : ℤ) - (esymmComp2 w (k + 2) : ℤ) := by
    unfold peakStep
    rw [esymmSub_eq_esymmSeq, show k + 1 + 1 = k + 2 from rfl, ← esymmComp_eq w (k + 1),
      ← esymmComp2_eq w k]
  have hPq : (((Finset.range (k + 2)).prod w : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast hw j)
  have hc := esymmComp_rat_eq w hw (k + 2)
  have hc2 := esymmComp2_mul_eq w hw k
  have hc2d : (esymmComp2 w (k + 2) : ℚ) / (((Finset.range (k + 2)).prod w : ℕ) : ℚ)
      = recipPair w (k + 2) := by
    rw [hc2]
    field_simp
  push_cast at hc hc2d
  rw [hsub]
  push_cast
  rw [sub_div, hc, hc2d]

/-- **The threshold is a ratio of reciprocal invariants**: `x*_k = (σ − 1)/(σ − τ)`, wherever the denominator is positive.

Both factors are now proved: the margin is `P(σ − 1)` (`topMargin_rat_eq`) and the peak step is `P(σ − τ)`
(`peakStep_rat_eq`), so the threshold is their ratio. -/
public theorem xstar_rat_eq (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ)
    (hs : 0 < peakStep w k) :
    -(topMargin w k : ℚ) / (peakStep w k : ℚ)
      = ((Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) - 1)
        / ((Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) - recipPair w (k + 2)) := by
  have hPq : (((Finset.range (k + 2)).prod w : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast hw j)
  have h1 : (-topMargin w k : ℚ) = (((Finset.range (k + 2)).prod w : ℕ) : ℚ)
      * ((Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) - 1) := by
    have ht := topMargin_rat_eq w hw k
    field_simp at ht
    linarith [ht]
  have h2 : (peakStep w k : ℚ) = (((Finset.range (k + 2)).prod w : ℕ) : ℚ)
      * ((Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) - recipPair w (k + 2)) := by
    have ht := peakStep_rat_eq w hw k
    field_simp at ht
    linarith [ht]
  rw [h1, h2]
  have hs' : ((Finset.range (k + 2)).sum (fun j => 1 / (w j : ℚ)) - recipPair w (k + 2)) ≠ 0 := by
    intro hzero
    have hs'' : (0 : ℚ) < (peakStep w k : ℚ) := by exact_mod_cast hs
    rw [h2, hzero, mul_zero] at hs''
    exact lt_irrefl _ hs''
  field_simp


/-- The reciprocal sum `σ_m = Σ_{j<m} 1/w_j`. -/
@[expose] public noncomputable def recipSum (w : ℕ → ℕ) (m : ℕ) : ℚ :=
  (Finset.range m).sum (fun j => 1 / (w j : ℚ))

public theorem recipSum_succ (w : ℕ → ℕ) (m : ℕ) :
    recipSum w (m + 1) = recipSum w m + 1 / (w m : ℚ) :=
  Finset.sum_range_succ _ _

public theorem recipSum_zero (w : ℕ → ℕ) : recipSum w 0 = 0 := by
  simp [recipSum]

/-- **The exact characterisation of the peak-step sign.**

With `w 0 = w 1 = 1`, so `σ_1 = 1` and the `j = 1` term of the correction vanishes,

    σ_m − τ_m  =  1 − Σ_{j=2}^{m−1} u_j·(σ_j − 1),        u_j = 1/w_j

so `σ > τ` holds exactly when the correction sum is below `1`. This is not a sufficient condition but an identity: the
peak-step sign is *equal* to a deficit, and the deficit is where the early weights enter. The step of the induction
contributes `u_m − u_m·σ_m + u_m(σ_m − 1) = 0`, so the quantity is constant in `m` and the identity is a telescoping.

Contrast with the crude bound `(σ−1)·Σ_{j≥2}u_j < 1`, which is sufficient but not necessary: `von-e-230` finds a family
with that product equal to `1.03` whose deficit is still positive, because bounding every `σ_j − 1` by `σ − 1` discards
the fact that late coefficients are tiny. -/
public theorem recip_margin_identity (w : ℕ → ℕ) (hw0 : w 0 = 1) (hw1 : w 1 = 1) (m : ℕ) :
    recipSum w (m + 2) - recipPair w (m + 2)
      = 1 - (Finset.Ico 2 (m + 2)).sum (fun j => (1 / (w j : ℚ)) * (recipSum w j - 1)) := by
  induction m with
  | zero =>
    have h2 : recipSum w 2 = 1 / (w 0 : ℚ) + 1 / (w 1 : ℚ) := by
      rw [recipSum_succ, recipSum_succ, recipSum_zero]
      ring
    have hp2 : recipPair w 2 = (1 / (w 1 : ℚ)) * (1 / (w 0 : ℚ)) := by
      rw [recipPair, recipPair, show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
      ring
    rw [h2, hp2, hw0, hw1]
    norm_num
  | succ k ih =>
    have hstep : recipSum w (k + 1 + 2) - recipPair w (k + 1 + 2)
        = (recipSum w (k + 2) - recipPair w (k + 2))
          + ((1 / (w (k + 2) : ℚ)) - (1 / (w (k + 2) : ℚ)) * recipSum w (k + 2)) := by
      rw [recipPair, show k + 1 + 2 = (k + 2) + 1 from rfl, recipSum_succ (w := w) (m := k + 2)]
      simp only [recipSum]
      ring
    have hIco : (Finset.Ico 2 (k + 1 + 2)).sum
        (fun j => (1 / (w j : ℚ)) * (recipSum w j - 1))
        = (Finset.Ico 2 (k + 2)).sum (fun j => (1 / (w j : ℚ)) * (recipSum w j - 1))
          + (1 / (w (k + 2) : ℚ)) * (recipSum w (k + 2) - 1) := by
      rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Finset.sum_Ico_succ_top (by omega)]
    rw [hstep, hIco, ih]
    simp only [recipSum]
    ring


/-- **The peak-step sign is exactly the deficit.** Combining `peakStep_rat_eq` with the identity: the peak step is
positive precisely when the correction sum is below `1`. This is the form in which the gap hypothesis has to be
attacked — one inequality between a decaying reciprocal sequence and `1`. -/
public theorem peakStep_pos_iff_margin (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (hw0 : w 0 = 1) (hw1 : w 1 = 1)
    (k : ℕ) :
    0 < peakStep w k
      ↔ (Finset.Ico 2 (k + 2)).sum (fun j => (1 / (w j : ℚ)) * (recipSum w j - 1)) < 1 := by
  have hP : (0 : ℚ) < (((Finset.range (k + 2)).prod w : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_pos (fun j _ => by
      have := hw j
      exact_mod_cast Nat.pos_of_ne_zero this)
  have hsplit : (peakStep w k : ℚ) / (((Finset.range (k + 2)).prod w : ℕ) : ℚ)
      = recipSum w (k + 2) - recipPair w (k + 2) := by
    rw [peakStep_rat_eq w hw k]
    rfl
  have hid := recip_margin_identity w hw0 hw1 k
  have hk : (0 : ℚ) < (peakStep w k : ℚ)
      ↔ 0 < recipSum w (k + 2) - recipPair w (k + 2) := by
    rw [← hsplit, div_pos_iff_of_pos_right hP]
  constructor
  · intro h
    have hq : (0 : ℚ) < (peakStep w k : ℚ) := by exact_mod_cast h
    rw [hk, hid] at hq
    linarith
  · intro h
    have hq : (0 : ℚ) < (peakStep w k : ℚ) := by
      rw [hk, hid]
      linarith
    exact_mod_cast hq


/-- **Geometric tail bound.** A nonnegative sequence decaying by a factor `ρ ≤ 1` has its partial sums bounded by
`u_0/(1−ρ)`, stated multiplied through so no division and no positivity of `1−ρ` as a hypothesis on a quotient is
needed:

    (1 − ρ) · Σ_{k<n} u_k  ≤  u_0

This is the piece that turns the peak-step identity of `VON-C-000503` into a *finite* check plus a tail: the identity
says the sign is decided by `Σ_{j≥2} u_j(σ_j−1)`, and `σ_j − 1` is itself bounded by the total `σ`, so the tail of that
sum is bounded by `σ · (tail of u)`, which is this lemma. -/
public theorem geom_tail_bound (u : ℕ → ℚ) (ρ : ℚ) (hu : ∀ k, 0 ≤ u k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hdec : ∀ k, u (k + 1) ≤ ρ * u k) (n : ℕ) :
    (1 - ρ) * (Finset.range n).sum u ≤ u 0 := by
  have hpow : ∀ k, u k ≤ u 0 * ρ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have h1 : u (j + 1) ≤ ρ * u j := hdec j
      have h2 : ρ * u j ≤ ρ * (u 0 * ρ ^ j) := by nlinarith [hu j, hρ0, ih]
      calc u (j + 1) ≤ ρ * u j := h1
        _ ≤ ρ * (u 0 * ρ ^ j) := h2
        _ = u 0 * ρ ^ (j + 1) := by ring
  have hsum : (Finset.range n).sum u ≤ (Finset.range n).sum (fun k => u 0 * ρ ^ k) :=
    Finset.sum_le_sum (fun k _ => hpow k)
  have h1m : (0 : ℚ) ≤ 1 - ρ := by linarith
  have hmul := geom_sum_mul_neg ρ n
  have hb : (1 - ρ) * (Finset.range n).sum (fun k => u 0 * ρ ^ k) ≤ u 0 := by
    have hstep : (1 - ρ) * (Finset.range n).sum (fun k => u 0 * ρ ^ k)
        = u 0 * (1 - ρ ^ n) := by
      rw [← Finset.mul_sum]
      calc (1 - ρ) * (u 0 * (Finset.range n).sum (fun k => ρ ^ k))
          = u 0 * ((Finset.range n).sum (fun k => ρ ^ k) * (1 - ρ)) := by ring
        _ = u 0 * (1 - ρ ^ n) := by rw [hmul]
    rw [hstep]
    have hp : (0 : ℚ) ≤ u 0 * ρ ^ n := by
      have h1 := hu 0
      have h2 : (0 : ℚ) ≤ ρ ^ n := pow_nonneg hρ0 n
      exact mul_nonneg h1 h2
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hsum h1m) hb


/-- `2n ≤ 2^n` for `n ≥ 1`, the only power bound the ladder instance needs. -/
public theorem two_mul_le_two_pow (n : ℕ) (h : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hk : 1 ≤ k + 1 := by omega
      have ih' := ih hk
      have h2 : (2 : ℕ) ≤ 2 ^ (k + 1) := by
        have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using h1
      calc 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by ring
        _ ≤ 2 ^ (k + 1) + 2 := by omega
        _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
        _ = 2 ^ (k + 1 + 1) := by ring

/-- The sixth ladder weight is at least nine: `2^65536 − 65536 ≥ 9`. Small on purpose — the weight is
never evaluated. -/
public theorem ladderWeight_five_ge_nine : (9 : ℤ) ≤ (ladderWeight 5 : ℤ) := by
  have hE5 : EncTower 5 = 65536 := by decide
  have hbig : (65545 : ℕ) ≤ 2 ^ 65536 := by
    have h17 : (65545 : ℕ) < 2 ^ 17 := by norm_num
    have hmono : (2 : ℕ) ^ 17 ≤ 2 ^ 65536 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hval : ladderWeight 5 = 2 ^ 65536 - 65536 := by
    rw [ladderWeight, EncTower_succ, hE5]
  have hnat : 9 ≤ ladderWeight 5 := by
    rw [hval]
    omega
  exact_mod_cast hnat

/-- The ladder weights do not decrease across the gap: `w 5 ≤ w 6`, i.e. `2^E − E ≥ E − 65536` for
`E = 2^65536`, which follows from `2E ≤ 2^E`. This is the *only* bound on `w 6` the instance needs. -/
public theorem ladderWeight_five_le_six : ladderWeight 5 ≤ ladderWeight 6 := by
  have hE5 : EncTower 5 = 65536 := by decide
  have hv5 : ladderWeight 5 = 2 ^ 65536 - 65536 := by
    rw [ladderWeight, EncTower_succ, hE5]
  have hE6 : EncTower 6 = 2 ^ 65536 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, EncTower_succ, hE5]
  have hv6 : ladderWeight 6 = 2 ^ (2 ^ 65536) - 2 ^ 65536 := by
    rw [ladderWeight, EncTower_succ, hE6]
  -- `omega` normalises its atoms, and `2 ^ (2 ^ 65536)` cannot be normalised: it panics with
  -- "Nat.pow exponent is too big" during the build (not in a file that merely elaborates). Replacing
  -- the tower by an opaque variable keeps the arithmetic linear.
  generalize hA : 2 ^ 65536 = A at hv5 hv6 ⊢
  have hE : (1 : ℕ) ≤ A := by rw [← hA]; exact Nat.one_le_two_pow
  have h2E : 2 * A ≤ 2 ^ A := two_mul_le_two_pow A hE
  omega

/-- The margin of the length-6 prefix, in terms of `w 5` alone. -/
public theorem ladder_topMargin_four :
    topMargin ladderWeight 4 = -2489784 * (ladderWeight 5 : ℤ) - 1572480 := by
  have h := topMargin_succ ladderWeight 3
  rw [ladder_topMargin_three] at h
  have hP : (esymmSub ladderWeight 5 5 : ℤ) = 1572480 := by
    have hr := ladder_row_five
    obtain ⟨_, _, _, _, _, h5, _⟩ := hr
    rw [esymmSub_ladder_eq_levelLadder, h5]
    norm_num
  rw [hP] at h
  linarith [h]

/-- The peak step of the length-6 prefix, in terms of `w 5` alone. -/
public theorem ladder_peakStep_four_eq :
    peakStep ladderWeight 4 = -2489784 + 589642 * (ladderWeight 5 : ℤ) := by
  have h := peakStep_succ ladderWeight 3
  rw [ladder_topMargin_three, ladder_peakStep_three] at h
  linarith [h]

/-- **The ladder's peak is at the top for seven weights.**

    s_5 = t_4 + w_6 · s_4 = (−2489784·w_5 − 1572480) + w_6·(589642·w_5 − 2489784)

With `w_5 ≥ 9` and the single bound `w_6 ≥ w_5`, the right side is at least
`9·(589642·9 − 4979568) − 1572480 = 1372410 > 0`. Neither `w_5 = 2^65536 − 65536` nor
`w_6 = 2^(2^65536) − 2^65536` is ever evaluated; Lean reports that the exponentiation was skipped. -/
public theorem ladder_peakStep_five_pos : 0 < peakStep ladderWeight 5 := by
  have h := peakStep_succ ladderWeight 4
  rw [ladder_topMargin_four, ladder_peakStep_four_eq] at h
  have h9 := ladderWeight_five_ge_nine
  have hle := ladderWeight_five_le_six
  have hle' : (ladderWeight 5 : ℤ) ≤ (ladderWeight 6 : ℤ) := by exact_mod_cast hle
  have hnn : (0 : ℤ) ≤ (ladderWeight 5 : ℤ) := by linarith
  rw [h]
  nlinarith [sq_nonneg ((ladderWeight 5 : ℤ) - 9)]


/-- **The exact increment of the threshold.** Between consecutive indices,

    x*_{k+1} − x*_k  =  (t_k² + P_k · s_k) / (s_k · s_{k+1})

with `P_k` the product of the length-`k+2` prefix. `xstar_cross_mono` records the *sign* of this; the
point here is the value, because a propagation argument needs to know how much the threshold moves,
not merely that it does not fall. -/
public theorem xstar_succ_diff (w : ℕ → ℕ) (k : ℕ)
    (hs : 0 < peakStep w k) (hs' : 0 < peakStep w (k + 1)) :
    (-(topMargin w (k + 1) : ℚ) / (peakStep w (k + 1) : ℚ))
        - (-(topMargin w k : ℚ) / (peakStep w k : ℚ))
      = ((topMargin w k : ℚ) ^ 2 + (esymmSub w (k + 2) (k + 2) : ℚ) * (peakStep w k : ℚ))
        / ((peakStep w k : ℚ) * (peakStep w (k + 1) : ℚ)) := by
  have h1 : (0 : ℚ) < (peakStep w k : ℚ) := by exact_mod_cast hs
  have h2 : (0 : ℚ) < (peakStep w (k + 1) : ℚ) := by exact_mod_cast hs'
  have hne1 : (peakStep w k : ℚ) ≠ 0 := ne_of_gt h1
  have hne2 : (peakStep w (k + 1) : ℚ) ≠ 0 := ne_of_gt h2
  have hc : (topMargin w k : ℚ) * (peakStep w (k + 1) : ℚ)
      - (topMargin w (k + 1) : ℚ) * (peakStep w k : ℚ)
      = (topMargin w k : ℚ) ^ 2 + (esymmSub w (k + 2) (k + 2) : ℚ) * (peakStep w k : ℚ) := by
    exact_mod_cast margin_step_cross w k
  have hcomb : (-(topMargin w (k + 1) : ℚ) / (peakStep w (k + 1) : ℚ))
      - (-(topMargin w k : ℚ) / (peakStep w k : ℚ))
      = ((-(topMargin w (k + 1) : ℚ) * (peakStep w k : ℚ))
          + (topMargin w k : ℚ) * (peakStep w (k + 1) : ℚ))
        / ((peakStep w k : ℚ) * (peakStep w (k + 1) : ℚ)) := by
    field_simp
    ring
  rw [hcomb]
  congr 1
  linarith [hc]

/-- **The threshold is beaten at the next weight as soon as the weight gap covers the threshold's
increase.** This is the propagation step: it converts a check at one index into a check at the next,
with no division and no sign case split.

The condition is `(w_{k+3} − w_{k+2}) · s_k · s_{k+1} ≥ t_k² + P_k · s_k` — the same expression that
appears in `xstar_succ_diff`, multiplied up. -/
public theorem peakStep_pos_propagates (w : ℕ → ℕ) (k : ℕ)
    (hs : 0 < peakStep w k)
    (hk : -topMargin w k < (w (k + 2) : ℤ) * peakStep w k)
    (hgrow : topMargin w k ^ 2 + (esymmSub w (k + 2) (k + 2) : ℤ) * peakStep w k
        ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * peakStep w (k + 1)) :
    -topMargin w (k + 1) < (w (k + 3) : ℤ) * peakStep w (k + 1) := by
  have hs' : 0 < peakStep w (k + 1) := peakStep_pos_succ w k hk
  have hc := margin_step_cross w k
  -- `hc`:  t_k · s_{k+1} − t_{k+1} · s_k = t_k² + P · s_k
  -- `hk`:  −t_k < w_{k+2} · s_k,  so  s_k · (w_{k+3} − w_{k+2}) < s_k · w_{k+3} + t_k
  have hP : (0 : ℤ) ≤ (esymmSub w (k + 2) (k + 2) : ℤ) := Int.natCast_nonneg _
  have hsq : (0 : ℤ) ≤ topMargin w k ^ 2 := sq_nonneg _
  -- the growth hypothesis forces the weight difference to be nonnegatively scaled
  have hdiff : (0 : ℤ) ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k := by
    nlinarith [hgrow, hP, hsq, hs, hs']
  have hsum : (0 : ℤ) < (w (k + 2) : ℤ) * peakStep w k + topMargin w k := by linarith [hk]
  -- hence the *next* weight also beats the margin on its own
  have hbig : (0 : ℤ) < (w (k + 3) : ℤ) * peakStep w k + topMargin w k := by
    have hid : ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k
        + ((w (k + 2) : ℤ) * peakStep w k + topMargin w k)
        = (w (k + 3) : ℤ) * peakStep w k + topMargin w k := by ring
    linarith [hdiff, hsum, hid]
  have hsplit : peakStep w (k + 1) * ((w (k + 3) : ℤ) * peakStep w k + topMargin w k)
      = ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * peakStep w (k + 1)
        + peakStep w (k + 1) * ((w (k + 2) : ℤ) * peakStep w k + topMargin w k) := by ring
  have hlt : ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * peakStep w (k + 1)
      < peakStep w (k + 1) * ((w (k + 3) : ℤ) * peakStep w k + topMargin w k) := by
    nlinarith [hsplit, hsum, hs']
  have htarget : topMargin w k ^ 2 + (esymmSub w (k + 2) (k + 2) : ℤ) * peakStep w k
      < peakStep w (k + 1) * ((w (k + 3) : ℤ) * peakStep w k + topMargin w k) := by
    linarith [hgrow, hlt]
  nlinarith [hc, htarget, hs]

/-- **The propagation, iterated.** One verified index plus a growth condition at every index gives the
peak step positive for every index above it. The growth condition is the whole hypothesis; the
`x*` monotonicity of `VON-C-000498` is no longer needed separately, because its value is folded into
`peakStep_pos_propagates`. -/
public theorem peakStep_pos_of_growth (w : ℕ → ℕ) (k0 : ℕ)
    (hbase : 0 < peakStep w k0)
    (hcrit : -topMargin w k0 < (w (k0 + 2) : ℤ) * peakStep w k0)
    (hstep : ∀ j, k0 ≤ j →
      topMargin w j ^ 2 + (esymmSub w (j + 2) (j + 2) : ℤ) * peakStep w j
        ≤ ((w (j + 3) : ℤ) - (w (j + 2) : ℤ)) * peakStep w j * peakStep w (j + 1)) :
    ∀ n, k0 ≤ n → 0 < peakStep w n := by
  have key : ∀ m, k0 ≤ m →
      0 < peakStep w m ∧ -topMargin w m < (w (m + 2) : ℤ) * peakStep w m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hbase, hcrit⟩
    | succ j hj ih =>
      exact ⟨peakStep_pos_succ w j ih.2,
             peakStep_pos_propagates w j ih.1 ih.2 (hstep j hj)⟩
  intro n hn
  exact (key n hn).1


/-- The product of the first `m` weights. Named with a fixed `ℕ` return type so that a cast to `ℚ`
cannot be misread as a product taken in `ℚ` — `Finset.prod` is polymorphic in its codomain, so
`((Finset.range m).prod w : ℚ)` elaborates as `w : ℕ → ℚ` and fails.

`@[expose]` is required across modules even though the `@[expose] public section` covering this definition makes
the attribute look redundant: without it the body is opaque to kernel reduction from any importing module, and
`simp only [prefixProd]` fails with "Expected a definition with an exposed body". The `expose-audit` instrument does
not catch this, because it looks for `rfl`-stated lemmas mentioning the name and this is a `simp` use. -/
@[expose] public def prefixProd (w : ℕ → ℕ) (m : ℕ) : ℕ :=
  (Finset.range m).prod w

/-- The top rung of the subset sum is the product: the only `h`-subset of `range h` is `range h`. -/
public theorem esymmSub_self (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w h h = (Finset.range h).prod w := by
  have hself := Finset.powersetCard_self (Finset.range h)
  rw [Finset.card_range] at hself
  simp only [esymmSub, hself, Finset.sum_singleton]

/-- **The margin is the reciprocal sum's deficit, scaled by the prefix product.**

    topMargin w k  =  prefixProd w (k+2) · (1 − σ_{k+2}),     σ_m = Σ_{j<m} 1/w_j

This is the exact identity `#798` wanted: the top margin carries no information beyond the reciprocal
sum and the product. Its sign is `1 − σ` (the characterisation of `VON-C-000492`), and its *size* is
that deficit times the product — so a bound on the margin is a bound on `σ`, and conversely. -/
public theorem topMargin_eq_prod_mul_recip (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ) :
    (topMargin w k : ℚ) = (prefixProd w (k + 2) : ℚ) * (1 - recipSum w (k + 2)) := by
  have hne : prefixProd w (k + 2) ≠ 0 := by
    simp only [prefixProd]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hw j)
  have hP0 : (((Finset.range (k + 2)).prod w : ℕ) : ℚ) ≠ 0 := by
    simp only [prefixProd] at hne
    exact_mod_cast hne
  have hcomp := esymmComp_rat_eq w hw (k + 2)
  rw [div_eq_iff hP0] at hcomp
  have hcomp2 : (esymmSub w (k + 1) (k + 2) : ℚ)
      = recipSum w (k + 2) * (prefixProd w (k + 2) : ℚ) := by
    rw [← esymmComp_eq_esymmSub w (k + 1)]
    simp only [prefixProd]
    exact hcomp
  have hself : (esymmSub w (k + 2) (k + 2) : ℚ) = (prefixProd w (k + 2) : ℚ) := by
    rw [esymmSub_self]
    simp only [prefixProd]
  simp only [topMargin, recipSum]
  push_cast
  rw [hcomp2, hself]
  simp only [recipSum, one_div]
  ring

/-- **A bound on the reciprocal sum bounds the margin.** `1 ≤ σ_{k+2} ≤ C` gives `|t_k| ≤ P·(C−1)`.

The hypothesis `1 ≤ σ` is not decoration: below it the margin is positive and the absolute value is not
`P·(σ−1)`. It is exactly the condition that the ladder is past its top rung — the same `1 ≤ Σ 1/w_j` that
`VON-C-000492` identified as the drop condition. -/
public theorem abs_topMargin_le_of_recipSum_le (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ) (C : ℚ)
    (hlo : 1 ≤ recipSum w (k + 2)) (hσ : recipSum w (k + 2) ≤ C) :
    |(topMargin w k : ℚ)| ≤ (prefixProd w (k + 2) : ℚ) * (C - 1) := by
  rw [topMargin_eq_prod_mul_recip w hw k]
  have hne : prefixProd w (k + 2) ≠ 0 := by
    simp only [prefixProd]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hw j)
  have hP : (0 : ℚ) < (prefixProd w (k + 2) : ℚ) := by
    have h : (0 : ℕ) < prefixProd w (k + 2) := Nat.pos_of_ne_zero hne
    exact_mod_cast h
  rw [abs_mul, abs_of_pos hP]
  rw [abs_of_nonpos (by linarith : (1 : ℚ) - recipSum w (k + 2) ≤ 0)]
  nlinarith

/-- **The arithmetic bridge to the propagation step.** With the margin bounded by `C·P` and the weight
jump beating `C²P² + P`, the growth hypothesis of `peakStep_pos_propagates` holds.

Together with `neg_topMargin_le_of_recipSum_le` this makes the propagation rest on two checkable
facts: `σ_{k+2} ≤ C`, and `C²P² + P ≤ w_{k+3} − w_{k+2}`. -/
public theorem growth_condition_of_margin_bound (w : ℕ → ℕ) (k : ℕ) (C : ℕ)
    (ht : |topMargin w k| ≤ (C : ℤ) * (esymmSub w (k + 2) (k + 2) : ℤ))
    (hs : 1 ≤ peakStep w k) (hs' : 1 ≤ peakStep w (k + 1))
    (hjump : (C : ℤ) ^ 2 * (esymmSub w (k + 2) (k + 2) : ℤ) ^ 2
        + (esymmSub w (k + 2) (k + 2) : ℤ)
        ≤ (w (k + 3) : ℤ) - (w (k + 2) : ℤ)) :
    topMargin w k ^ 2 + (esymmSub w (k + 2) (k + 2) : ℤ) * peakStep w k
      ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * peakStep w (k + 1) := by
  generalize hPdef : (esymmSub w (k + 2) (k + 2) : ℤ) = P at ht hjump ⊢
  have hP0 : (0 : ℤ) ≤ P := by
    rw [← hPdef]
    exact Int.natCast_nonneg _
  have hs1 : (1 : ℤ) ≤ peakStep w k := hs
  have hss : (1 : ℤ) ≤ peakStep w k * peakStep w (k + 1) := by nlinarith [hs, hs']
  have hsq : topMargin w k ^ 2 ≤ (C : ℤ) ^ 2 * P ^ 2 := by
    have h1 : topMargin w k ≤ (C : ℤ) * P := le_of_abs_le ht
    have h2 : -((C : ℤ) * P) ≤ topMargin w k := neg_le_of_abs_le ht
    nlinarith [h1, h2]
  have hsum : topMargin w k ^ 2 + P * peakStep w k
      ≤ ((C : ℤ) ^ 2 * P ^ 2 + P) * peakStep w k := by
    nlinarith [hsq, hs1, hP0]
  have hnn : (0 : ℤ) ≤ peakStep w k := by linarith
  have hj0 : (0 : ℤ) ≤ (w (k + 3) : ℤ) - (w (k + 2) : ℤ) := by
    have h1 : (0 : ℤ) ≤ (C : ℤ) ^ 2 * P ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [hjump]
  have hjump' : ((C : ℤ) ^ 2 * P ^ 2 + P) * peakStep w k
      ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * peakStep w (k + 1) := by
    have h1 : ((C : ℤ) ^ 2 * P ^ 2 + P) * peakStep w k
        ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k :=
      mul_le_mul_of_nonneg_right hjump hnn
    have hprod : (0 : ℤ) ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k :=
      mul_nonneg hj0 hnn
    have h2 : ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k
        ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * peakStep w (k + 1) := by
      calc ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k
          = ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * 1 := by ring
        _ ≤ ((w (k + 3) : ℤ) - (w (k + 2) : ℤ)) * peakStep w k * peakStep w (k + 1) :=
            mul_le_mul_of_nonneg_left hs' hprod
    linarith [h1, h2]
  linarith [hsum, hjump']


/-- The fourth and fifth ladder weights, needed to evaluate the reciprocal sum. -/
public theorem ladderWeight_three : ladderWeight 3 = 12 := by decide

public theorem ladderWeight_four : ladderWeight 4 = 65520 := by decide

/-- **The encoding tower dominates `2^j` from height five on.** `EncTower 5 = 65536 ≥ 32`, and each step
at least doubles, so the tower outruns the exponential. This is what makes the reciprocal tail geometric. -/
public theorem EncTower_ge_two_pow (j : ℕ) (h : 5 ≤ j) : 2 ^ j ≤ EncTower j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hmono : EncTower 5 ≤ EncTower k := EncTower_mono hk
    have hfive : EncTower 5 = 65536 := EncTower_five
    have hpos : (1 : ℕ) ≤ EncTower k := by omega
    have h2 : 2 * EncTower k ≤ 2 ^ EncTower k := two_mul_le_two_pow (EncTower k) hpos
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      _ ≤ 2 * EncTower k := by omega
      _ ≤ 2 ^ EncTower k := h2
      _ = EncTower (k + 1) := (EncTower_succ k).symm

/-- **The ladder weights dominate `2^j` from index five on.** `w_j = 2^E − E` with `E = EncTower j ≥ 2^j`,
and `E ≤ 2^(E−1)`, so `w_j ≥ 2^E − 2^(E−1) = 2^(E−1) ≥ 2^j`. -/
public theorem ladderWeight_ge_two_pow (j : ℕ) (h : 5 ≤ j) : 2 ^ j ≤ ladderWeight j := by
  have hE : 2 ^ j ≤ EncTower j := EncTower_ge_two_pow j h
  have hpow : (0 : ℕ) < 2 ^ j := by positivity
  -- write `EncTower j = E' + 1` so that no subtraction appears in the exponent
  obtain ⟨E', hE'⟩ : ∃ E', EncTower j = E' + 1 := ⟨EncTower j - 1, by omega⟩
  have hval : ladderWeight j = 2 ^ (E' + 1) - (E' + 1) := by
    rw [ladderWeight, EncTower_succ, hE']
  rw [hval]
  have hjbig : j + 1 ≤ 2 ^ j := by
    have := Nat.lt_two_pow_self (n := j)
    omega
  have hjE : j ≤ E' := by omega
  have hE'pos : (1 : ℕ) ≤ E' + 1 := by omega
  have h2 : 2 * (E' + 1) ≤ 2 ^ (E' + 1) := two_mul_le_two_pow (E' + 1) hE'pos
  have hE'le : E' + 1 ≤ 2 ^ E' := by
    have hsplit : (2 : ℕ) ^ (E' + 1) = 2 * 2 ^ E' := by rw [pow_succ]; ring
    omega
  have htarget : 2 ^ j ≤ 2 ^ E' := Nat.pow_le_pow_right (by norm_num) hjE
  have hbound : 2 ^ E' ≤ 2 ^ (E' + 1) - (E' + 1) := by
    have hsplit : (2 : ℕ) ^ (E' + 1) = 2 ^ E' + 2 ^ E' := by rw [pow_succ]; ring
    omega
  omega

/-- The reciprocal sum is monotone in the number of terms. -/
public theorem recipSum_mono (w : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : recipSum w a ≤ recipSum w b := by
  simp only [recipSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun j _ _ => by positivity)

/-- The geometric series `Σ_{j<n} 2^{-j}` never exceeds `2`. This is the tail bound that makes the
ladder's reciprocal sum converge to something below `3`. -/
public theorem sum_half_pow_le (n : ℕ) : (Finset.range n).sum (fun j => (1 / 2 : ℚ) ^ j) ≤ 2 := by
  have hexact : (Finset.range n).sum (fun j => (1 / 2 : ℚ) ^ j) = 2 - 2 * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hpos : (0 : ℚ) ≤ 2 * (1 / 2) ^ n := by positivity
  rw [hexact]
  linarith

/-- **The ladder's reciprocal sum is at most `169261/65520 + 1/16 < 3`.** The first five reciprocals are
evaluated exactly; every later one is dominated by a power of `2`, and the whole tail by a geometric
series. -/
public theorem recipSum_ladderWeight_le (m : ℕ) : recipSum ladderWeight m ≤ 173356 / 65520 := by
  have hfive : recipSum ladderWeight 5 = 169261 / 65520 := by
    simp only [recipSum, Finset.sum_range_succ, Finset.sum_range_zero, ladderWeight_zero,
      ladderWeight_one, ladderWeight_two, ladderWeight_three, ladderWeight_four]
    norm_num
  rcases Nat.lt_or_ge m 5 with hm | hm
  · have := recipSum_mono ladderWeight (le_of_lt hm)
    rw [hfive] at this
    have : (173356 : ℚ) / 65520 = 169261 / 65520 + 1 / 16 := by norm_num
    linarith
  · -- split at five
    have hsplit : recipSum ladderWeight m
        = recipSum ladderWeight 5 + (Finset.range (m - 5)).sum (fun j => 1 / (ladderWeight (5 + j) : ℚ)) := by
      simp only [recipSum]
      have hdecomp : m = 5 + (m - 5) := by omega
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_range_add]
    rw [hsplit, hfive]
    have htail : (Finset.range (m - 5)).sum (fun j => 1 / (ladderWeight (5 + j) : ℚ))
        ≤ (Finset.range (m - 5)).sum (fun j => (1 / 2 : ℚ) ^ (5 + j)) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hw : (2 : ℕ) ^ (5 + j) ≤ ladderWeight (5 + j) := ladderWeight_ge_two_pow (5 + j) (by omega)
      have hwq : (2 : ℚ) ^ (5 + j) ≤ (ladderWeight (5 + j) : ℚ) := by exact_mod_cast hw
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (5 + j) := by positivity
      have hinv : (1 : ℚ) / (ladderWeight (5 + j) : ℚ) ≤ 1 / (2 : ℚ) ^ (5 + j) := by
        exact one_div_le_one_div_of_le hpos hwq
      have hpow : (1 / 2 : ℚ) ^ (5 + j) = 1 / (2 : ℚ) ^ (5 + j) := by
        rw [div_pow, one_pow]
      rw [hpow]
      exact hinv
    have hgeom : (Finset.range (m - 5)).sum (fun j => (1 / 2 : ℚ) ^ (5 + j)) ≤ 1 / 16 := by
      have hfac : (Finset.range (m - 5)).sum (fun j => (1 / 2 : ℚ) ^ (5 + j))
          = (1 / 2 : ℚ) ^ 5 * (Finset.range (m - 5)).sum (fun j => (1 / 2 : ℚ) ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← pow_add]
      rw [hfac]
      have hb := sum_half_pow_le (m - 5)
      have hpos : (0 : ℚ) ≤ (1 / 2) ^ 5 := by positivity
      calc (1 / 2 : ℚ) ^ 5 * (Finset.range (m - 5)).sum (fun j => (1 / 2 : ℚ) ^ j)
          ≤ (1 / 2 : ℚ) ^ 5 * 2 := by
            have := mul_le_mul_of_nonneg_left hb hpos
            linarith
        _ = 1 / 16 := by norm_num
    have : (173356 : ℚ) / 65520 = 169261 / 65520 + 1 / 16 := by norm_num
    linarith

/-- **The reciprocal sum of the ladder is at most three**, which is the `(H1)` side of the peak
criterion with `C = 3`. -/
public theorem recipSum_ladderWeight_le_three (m : ℕ) : recipSum ladderWeight m ≤ 3 := by
  have := recipSum_ladderWeight_le m
  have : (173356 : ℚ) / 65520 ≤ 3 := by norm_num
  linarith


/-- `EncTower` at least doubles from height one on: `2·E_j ≤ E_{j+1}`. This is `two_mul_le_two_pow`
read through `EncTower_succ`, and it is the engine behind every estimate below. -/
public theorem EncTower_double (j : ℕ) (h : 1 ≤ j) : 2 * EncTower j ≤ EncTower (j + 1) := by
  rw [EncTower_succ]
  have hpos : (1 : ℕ) ≤ EncTower j := by
    have h1 : EncTower 1 ≤ EncTower j := EncTower_mono h
    have h2 : EncTower 1 = 1 := EncTower_one
    omega
  exact two_mul_le_two_pow (EncTower j) hpos

/-- **The tower's partial sums are dominated by twice the last term**, from `m = 2` on. The doubling
property makes the series geometric with ratio one half. Stated with `Nat.le_induction` so that the
induction hypothesis and the goal share the same index shape — with `Nat.add` recursing on its second
argument, `k + 1 + 1` and `k + 2` are not interchangeable inside an `EncTower` application. -/
public theorem sum_EncTower_le_ge (n : ℕ) (h : 2 ≤ n) :
    (Finset.range n).sum EncTower ≤ 2 * EncTower n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hd : 2 * EncTower k ≤ EncTower (k + 1) := EncTower_double k (by omega)
    have hmono : EncTower k ≤ EncTower (k + 1) := (EncTower_lt_succ k).le
    rw [Finset.sum_range_succ]
    linarith [ih, hd, hmono]

public theorem sum_EncTower_le (m : ℕ) : (Finset.range m).sum EncTower ≤ 2 * EncTower m := by
  rcases m with _ | _ | k
  · simp [EncTower_zero]
  · rw [Finset.sum_range_one, EncTower_zero]
    exact Nat.zero_le _
  · exact sum_EncTower_le_ge (k + 2) (by omega)

/-- Each ladder weight is below the tower value it is built from: `w_j = 2^E − E ≤ 2^E`. -/
public theorem ladderWeight_le_two_pow_EncTower (j : ℕ) : ladderWeight j ≤ 2 ^ EncTower j := by
  rw [ladderWeight, EncTower_succ]
  have := Nat.lt_two_pow_self (n := EncTower j)
  omega

/-- A product of powers of two adds exponents. -/
public theorem prod_two_pow (m : ℕ) :
    (Finset.range m).prod (fun j => (2 : ℕ) ^ EncTower j)
      = 2 ^ ((Finset.range m).sum EncTower) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, pow_add]

/-- **The prefix product of the ladder is at most `2^(2·E_m)`.** Each factor is below `2^{E_j}`, the
exponents sum to at most twice the last, and the product collapses into one power. -/
public theorem prod_ladderWeight_le (m : ℕ) :
    (Finset.range m).prod ladderWeight ≤ 2 ^ (2 * EncTower m) := by
  have step : ∀ j ∈ Finset.range m, ladderWeight j ≤ (2 : ℕ) ^ EncTower j :=
    fun j _ => ladderWeight_le_two_pow_EncTower j
  have hle := Finset.prod_le_prod step
  rw [prod_two_pow] at hle
  have hsum := sum_EncTower_le m
  exact le_trans hle (Nat.pow_le_pow_right (by norm_num) hsum)

/-- `4E + 6 ≤ 2^E` from `E = 5` on. The only inequality here that is about numbers rather than towers. -/
public theorem four_mul_add_le_two_pow (E : ℕ) (h : 5 ≤ E) : 4 * E + 6 ≤ 2 ^ E := by
  induction E, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : (4 : ℕ) ≤ 2 ^ k := by
      have h5 : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc 4 * (k + 1) + 6 = 4 * k + 6 + 4 := by ring
      _ ≤ 2 ^ k + 4 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring


/-- Every ladder weight is positive. `w_0 = 1`, and for `j = k+1` we have `w_j = 2^E − E` with `E = EncTower (k+1)`,
so `E + 1 ≤ 2^E` gives the result. -/
public theorem ladderWeight_pos (j : ℕ) : 0 < ladderWeight j := by
  rcases j with _ | k
  · rw [ladderWeight_zero]; norm_num
  · have hlt : EncTower (k + 1) < 2 ^ EncTower (k + 1) := Nat.lt_two_pow_self (n := EncTower (k + 1))
    have hval : ladderWeight (k + 1) = 2 ^ EncTower (k + 1) - EncTower (k + 1) := by
      rw [ladderWeight, EncTower_succ]
    rw [hval]
    omega

public theorem ladderWeight_ge_one (j : ℕ) : 1 ≤ ladderWeight j := ladderWeight_pos j

/-- **The weight jump covers the margin term, from index five on.**

    9·P_n² + P_n  ≤  w_{n+1} − w_n,        P_n = ∏_{j<n} w_j

With `E = EncTower n` the exact values are `w_n = 2^E − E` and `w_{n+1} = 2^(2^E) − 2^E`, so the jump is
`2^(2^E) − 2^{E+1} + E ≥ 2^(2^E − 1)`. And `P_n ≤ 2^(2E)` (`VON-C-000510`), so `9P² + P ≤ 10P² ≤ 2^(4E+4)`.
The two meet because `2^E − 1 ≥ 4E + 4`, which is `four_mul_add_le_two_pow`.

Everything is done in `ℤ` on purpose: the composition involves differences of tower values, and `ℕ` subtraction
would truncate at every intermediate step. -/
public theorem ladder_jump_condition (n : ℕ) (hn : 5 ≤ n) :
    9 * (esymmSub ladderWeight n n : ℤ) ^ 2 + (esymmSub ladderWeight n n : ℤ)
      ≤ (ladderWeight (n + 1) : ℤ) - (ladderWeight n : ℤ) := by
  set E : ℕ := EncTower n with hEdef
  have hEn : EncTower n = E := hEdef.symm
  have hE5 : 5 ≤ E := by
    rw [hEdef]
    have h1 : EncTower 5 ≤ EncTower n := EncTower_mono hn
    rw [EncTower_five] at h1
    omega
  -- exact values
  have hwn : ladderWeight n = 2 ^ E - E := by
    rw [ladderWeight, EncTower_succ, ← hEdef]
  have hwn1 : ladderWeight (n + 1) = 2 ^ (2 ^ E) - 2 ^ E := by
    rw [ladderWeight, EncTower_succ (n + 1), EncTower_succ, ← hEdef]
  have hEz : (2 : ℤ) ^ E ≤ (2 : ℤ) ^ (2 ^ E) :=
    pow_le_pow_right₀ (by norm_num) (by
      have := Nat.lt_two_pow_self (n := E)
      omega)
  have hcastn : (ladderWeight n : ℤ) = (2 : ℤ) ^ E - (E : ℤ) := by
    rw [hwn, Nat.cast_sub (le_of_lt (Nat.lt_two_pow_self (n := E)))]
    push_cast
    ring
  have hcastn1 : (ladderWeight (n + 1) : ℤ) = (2 : ℤ) ^ (2 ^ E) - (2 : ℤ) ^ E := by
    have hle : 2 ^ E ≤ 2 ^ (2 ^ E) := by
      have := Nat.lt_two_pow_self (n := (2:ℕ) ^ E)
      omega
    rw [hwn1, Nat.cast_sub hle]
    push_cast
    ring
  -- the product bound
  have hPnat : esymmSub ladderWeight n n ≤ 2 ^ (2 * E) := by
    rw [esymmSub_self]
    simpa using prod_ladderWeight_le n
  have hPz : (esymmSub ladderWeight n n : ℤ) ≤ (2 : ℤ) ^ (2 * E) := by exact_mod_cast hPnat
  have hP1 : (1 : ℤ) ≤ (esymmSub ladderWeight n n : ℤ) := by
    have h : 1 ≤ esymmSub ladderWeight n n := by
      rw [esymmSub_self]
      exact Finset.one_le_prod (fun j _ => ladderWeight_ge_one j)
    exact_mod_cast h
  -- `9P² + P ≤ 10P²`
  have hquad : 9 * (esymmSub ladderWeight n n : ℤ) ^ 2 + (esymmSub ladderWeight n n : ℤ)
      ≤ 10 * ((2 : ℤ) ^ (2 * E)) ^ 2 := by
    have h0 : (0 : ℤ) ≤ (esymmSub ladderWeight n n : ℤ) := by linarith
    have hsq : (esymmSub ladderWeight n n : ℤ) ^ 2 ≤ ((2 : ℤ) ^ (2 * E)) ^ 2 :=
      pow_le_pow_left₀ h0 hPz 2
    nlinarith [hsq, hP1, h0]
  -- `10·(2^(2E))² ≤ 2^(4+4E)`
  have h10 : 10 * ((2 : ℤ) ^ (2 * E)) ^ 2 ≤ (2 : ℤ) ^ (4 + 4 * E) := by
    have hsq : ((2 : ℤ) ^ (2 * E)) ^ 2 = (2 : ℤ) ^ (4 * E) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hsq]
    have h16 : (10 : ℤ) ≤ 2 ^ 4 := by norm_num
    calc (10 : ℤ) * 2 ^ (4 * E) ≤ 2 ^ 4 * 2 ^ (4 * E) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = 2 ^ (4 + 4 * E) := by rw [pow_add]
  -- `2^(4+4E) ≤ 2^(2^E − 1)`
  have hexp : 4 + 4 * E ≤ 2 ^ E - 1 := by
    have h := four_mul_add_le_two_pow E hE5
    have hpos : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    omega
  have hstep1 : (2 : ℤ) ^ (4 + 4 * E) ≤ (2 : ℤ) ^ (2 ^ E - 1) :=
    pow_le_pow_right₀ (by norm_num) hexp
  -- `2^(2^E − 1) ≤ 2^(2^E) − 2^(E+1) + E`, the jump's value
  have hstep2 : (2 : ℤ) ^ (2 ^ E - 1) ≤ (2 : ℤ) ^ (2 ^ E) - (2 : ℤ) ^ E - ((2 : ℤ) ^ E - (E : ℤ)) := by
    have hsplit : (2 : ℤ) ^ (2 ^ E) = 2 * (2 : ℤ) ^ (2 ^ E - 1) := by
      have h1 : 2 ^ E = (2 ^ E - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [pow_succ]
      ring
    -- `2^(E+1) = 2·2^E`, so the right side is `2^(2^E) − 2·2^E + E`
    have hE1 : (2 : ℤ) ^ (E + 1) = 2 * (2 : ℤ) ^ E := by rw [pow_succ]; ring
    have hle : (2 : ℤ) ^ (E + 1) ≤ (2 : ℤ) ^ (2 ^ E - 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    linarith [hsplit, hE1, hle]
  rw [hcastn, hcastn1]
  linarith [hquad, h10, hstep1, hstep2]


/-- **The propagation step with the margin bound supplied.** `peakStep_pos_propagates` wants the raw growth
inequality, which mentions `s_{k+1}`; `growth_condition_of_margin_bound` produces it from `|t_k| ≤ C·P` but needs
`s_k ≥ 1` and `s_{k+1} ≥ 1`. Those are not extra hypotheses: `s_k ≥ 1` follows from `0 < s_k`, and `s_{k+1} > 0`
follows from the criterion at `k` by `peakStep_pos_succ`. So the composition derives what it needs and the caller
supplies only the margin bound and the jump. -/
public theorem peakStep_pos_propagates_of_margin (w : ℕ → ℕ) (k : ℕ) (C : ℕ)
    (hs : 0 < peakStep w k)
    (hk : -topMargin w k < (w (k + 2) : ℤ) * peakStep w k)
    (ht : |topMargin w k| ≤ (C : ℤ) * (esymmSub w (k + 2) (k + 2) : ℤ))
    (hjump : (C : ℤ) ^ 2 * (esymmSub w (k + 2) (k + 2) : ℤ) ^ 2
        + (esymmSub w (k + 2) (k + 2) : ℤ)
        ≤ (w (k + 3) : ℤ) - (w (k + 2) : ℤ)) :
    -topMargin w (k + 1) < (w (k + 3) : ℤ) * peakStep w (k + 1) := by
  have hs' : 0 < peakStep w (k + 1) := peakStep_pos_succ w k hk
  have h1 : (1 : ℤ) ≤ peakStep w k := hs
  have h2 : (1 : ℤ) ≤ peakStep w (k + 1) := hs'
  have hgrow := growth_condition_of_margin_bound w k C ht h1 h2 hjump
  exact peakStep_pos_propagates w k hs hk hgrow

/-- **The margin bound and the jump, iterated.** One verified index with the criterion, plus the margin bound and the
jump inequality at every index above it, gives the peak step positive for every later index.

Unlike `peakStep_pos_of_growth`, the hypotheses here mention only quantities that do not depend on the conclusion:
`|t_j| ≤ C·P_j` and `C²P_j² + P_j ≤` the jump. The positivity of `s_j` and its criterion are carried by the
induction, not assumed. -/
public theorem peakStep_pos_all_of_margin (w : ℕ → ℕ) (k0 : ℕ) (C : ℕ)
    (hbase : 0 < peakStep w k0)
    (hcrit : -topMargin w k0 < (w (k0 + 2) : ℤ) * peakStep w k0)
    (ht : ∀ j, k0 ≤ j → |topMargin w j| ≤ (C : ℤ) * (esymmSub w (j + 2) (j + 2) : ℤ))
    (hjump : ∀ j, k0 ≤ j →
      (C : ℤ) ^ 2 * (esymmSub w (j + 2) (j + 2) : ℤ) ^ 2 + (esymmSub w (j + 2) (j + 2) : ℤ)
        ≤ (w (j + 3) : ℤ) - (w (j + 2) : ℤ)) :
    ∀ n, k0 ≤ n → 0 < peakStep w n := by
  have key : ∀ m, k0 ≤ m →
      0 < peakStep w m ∧ -topMargin w m < (w (m + 2) : ℤ) * peakStep w m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hbase, hcrit⟩
    | succ j hj ih =>
      exact ⟨peakStep_pos_succ w j ih.2,
             peakStep_pos_propagates_of_margin w j C ih.1 ih.2 (ht j hj) (hjump j hj)⟩
  intro n hn
  exact (key n hn).1


/-- `w_0 = 1`, so the reciprocal sum is at least `1`. -/
public theorem ladder_recipSum_ge_one (m : ℕ) (hm : 1 ≤ m) : 1 ≤ recipSum ladderWeight m := by
  have h0 : ladderWeight 0 = 1 := ladderWeight_zero
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range m := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_range.mpr hm
  have hle : (∑ j ∈ ({0} : Finset ℕ), 1 / (ladderWeight j : ℚ)) ≤ recipSum ladderWeight m := by
    simp only [recipSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
  simpa [h0] using hle

/-- The ladder's reciprocal sum is at least one from two terms on — the `2 ≤ m` instance of
`ladder_recipSum_ge_one`, which covers `m = 1` as well. -/
public theorem one_le_recipSum_ladderWeight (m : ℕ) (hm : 2 ≤ m) : (1 : ℚ) ≤ recipSum ladderWeight m :=
  ladder_recipSum_ge_one m (by omega)

/-- **The ladder's top margin is bounded by three times the prefix product.** This is the `ℤ` form of
`abs_topMargin_le_of_recipSum_le`, and it is what `growth_condition_of_margin_bound` consumes. -/
public theorem abs_topMargin_ladderWeight_le (k : ℕ) :
    |topMargin ladderWeight k| ≤ 3 * (esymmSub ladderWeight (k + 2) (k + 2) : ℤ) := by
  have hw : ∀ j, ladderWeight j ≠ 0 := fun j => ne_of_gt (ladderWeight_pos j)
  have hlo : (1 : ℚ) ≤ recipSum ladderWeight (k + 2) := one_le_recipSum_ladderWeight (k + 2) (by omega)
  have hhi : recipSum ladderWeight (k + 2) ≤ (3 : ℚ) := recipSum_ladderWeight_le_three (k + 2)
  have h := abs_topMargin_le_of_recipSum_le ladderWeight hw k (C := 3) hlo hhi
  -- `h : |↑(topMargin w k)| ≤ ↑(prefixProd w (k+2)) * (3 - 1)`
  rw [← Int.cast_abs] at h
  have hP : ((prefixProd ladderWeight (k + 2) : ℕ) : ℚ)
      = (esymmSub ladderWeight (k + 2) (k + 2) : ℚ) := by
    simp only [prefixProd, esymmSub_self]
  rw [hP] at h
  have h2 : ((|topMargin ladderWeight k| : ℤ) : ℚ) ≤ 3 * (esymmSub ladderWeight (k + 2) (k + 2) : ℚ) := by
    have hnonneg : (0 : ℚ) ≤ (esymmSub ladderWeight (k + 2) (k + 2) : ℚ) := by positivity
    nlinarith [h]
  exact_mod_cast h2

/-- The ladder's jump inequality in the exact shape `peakStep_pos_all_of_margin` wants, reindexed from
`ladder_jump_condition`. -/
public theorem ladder_jump_condition_at (k : ℕ) (hk : 3 ≤ k) :
    9 * (esymmSub ladderWeight (k + 2) (k + 2) : ℤ) ^ 2 + (esymmSub ladderWeight (k + 2) (k + 2) : ℤ)
      ≤ (ladderWeight (k + 3) : ℤ) - (ladderWeight (k + 2) : ℤ) := by
  have h := ladder_jump_condition (k + 2) (by omega)
  rwa [show k + 2 + 1 = k + 3 from by omega] at h

/-- The ladder's peak step at index three is positive. -/
public theorem ladder_peakStep_three_pos : 0 < peakStep ladderWeight 3 := by
  rw [ladder_peakStep_three]; norm_num

/-- **The ladder's criterion holds at index three.** `−t_3 = 2489784` and the product is `w_5 · 589642`, which
exceeds it by a factor of nine. -/
public theorem ladder_criterion_three :
    -topMargin ladderWeight 3 < (ladderWeight 5 : ℤ) * peakStep ladderWeight 3 := by
  rw [ladder_topMargin_three, ladder_peakStep_three]
  have h5 : (9 : ℤ) ≤ (ladderWeight 5 : ℤ) := ladderWeight_five_ge_nine
  nlinarith

/-- **The ladder's peak is at the top at every length from four on.**

`esymmSub ladderWeight (h − 1) h` is the rung below the top of the length-`h` prefix, and `esymmSub ladderWeight h h` is
the top; the theorem says the rung below the top does not exceed the one below *that* on the way up, i.e. the peak of
the share rises all the way to the top of the ladder. -/
public theorem ladder_peak_at_top_all (n : ℕ) (hn : 3 ≤ n) : 0 < peakStep ladderWeight n := by
  exact peakStep_pos_all_of_margin ladderWeight 3 3 ladder_peakStep_three_pos ladder_criterion_three
    (fun j _ => abs_topMargin_ladderWeight_le j)
    (fun j hj => ladder_jump_condition_at j hj) n hn


/-- The elementary symmetric function of an arbitrary finite set of indices. `esymmSub w r h` is the special case
`s = range h`; generalising to an arbitrary `s` is what lets a single weight be isolated, because
`range h = insert j (range h \ {j})` and a `Finset.erase` needs no deletion map on `ℕ → ℕ`.

`@[expose]` is required: in the `module` system a `public def` body is opaque to kernel reduction even in its own
defining file, so `esymmFin_range`'s `rfl` fails at build time while the same declaration elaborates fine in a
standalone attempt file. Lean still warns that the attribute "has no effect" — the warning is wrong for `module`
files, which is the ninth time this trap has cost an iteration. -/
@[expose] public def esymmFin (w : ℕ → ℕ) (r : ℕ) (s : Finset ℕ) : ℕ :=
  (Finset.powersetCard r s).sum (fun t => t.prod w)

/-- `esymmSub` is `esymmFin` at `range h` — definitionally. -/
public theorem esymmFin_range (w : ℕ → ℕ) (r h : ℕ) :
    esymmFin w r (Finset.range h) = esymmSub w r h := rfl

/-- The subset sum only sees the weights at the indices in `s`. -/
public theorem esymmFin_congr (w v : ℕ → ℕ) (r : ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, w i = v i) :
    esymmFin w r s = esymmFin v r s := by
  refine Finset.sum_congr rfl (fun t ht => ?_)
  refine Finset.prod_congr rfl (fun i hi => ?_)
  exact h i ((Finset.mem_powersetCard.mp ht).1 hi)

/-- **The Pascal step at an arbitrary index.** Adding one weight to the index set adds the `r`-subsets of the old set,
weighted by the new weight. This is `esymmSub_succ_right` with an arbitrary finite set in place of `range h`. -/
public theorem esymmFin_insert (w : ℕ → ℕ) (r : ℕ) (s : Finset ℕ) (x : ℕ) (hx : x ∉ s) :
    esymmFin w (r + 1) (insert x s) = esymmFin w (r + 1) s + w x * esymmFin w r s := by
  have hdisj : Disjoint (Finset.powersetCard (r + 1) s)
      (Finset.image (insert x) (Finset.powersetCard r s)) := by
    refine Finset.disjoint_left.mpr (fun t ht hti => ?_)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hti
    have hx' : x ∈ insert x u := Finset.mem_insert_self x u
    have : x ∈ s := (Finset.mem_powersetCard.mp ht).1 hx'
    exact hx this
  have hinj : ∀ u ∈ Finset.powersetCard r s, ∀ v ∈ Finset.powersetCard r s,
      insert x u = insert x v → u = v := by
    intro u hu v hv huv
    have hxu : x ∉ u := fun h => hx ((Finset.mem_powersetCard.mp hu).1 h)
    have hxv : x ∉ v := fun h => hx ((Finset.mem_powersetCard.mp hv).1 h)
    have h1 : (insert x u).erase x = (insert x v).erase x := by rw [huv]
    rwa [Finset.erase_insert hxu, Finset.erase_insert hxv] at h1
  simp only [esymmFin]
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union hdisj, Finset.sum_image]
  · rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hxu : x ∉ u := fun h => hx ((Finset.mem_powersetCard.mp hu).1 h)
    rw [Finset.prod_insert hxu]
  · exact fun u hu v hv huv => hinj u hu v hv huv

/-- **The affine decomposition in a single weight.** Isolating index `j` from `range h`:

    e_r = (the `r`-subsets of `range h` avoiding `j`)  +  w_j · (the `(r−1)`-subsets avoiding `j`)

Both remaining sums live on `(range h).erase j`, a `Finset` that does not mention `j`. -/
public theorem esymmSub_affine_in_weight (w : ℕ → ℕ) (j h r : ℕ) (hj : j < h) :
    esymmSub w (r + 1) h
      = esymmFin w (r + 1) ((Finset.range h).erase j) + w j * esymmFin w r ((Finset.range h).erase j) := by
  have hmem : j ∈ Finset.range h := Finset.mem_range.mpr hj
  have hnot : j ∉ (Finset.range h).erase j := Finset.notMem_erase j _
  have hins : insert j ((Finset.range h).erase j) = Finset.range h := Finset.insert_erase hmem
  have hgoal := esymmFin_insert w r ((Finset.range h).erase j) j hnot
  rw [hins, esymmFin_range] at hgoal
  exact hgoal

/-- **Raising one weight adds a known amount.** Replacing `w j` by `w j + d` increases `e_{r+1}` by exactly
`d` times the `r`-th elementary symmetric function of the indices *other than* `j`.

This is the interior-weight analogue of `esymmSub_peakStep_succ`, which handles the last weight by a different route
(`range h` excludes `h`, so no isolation is needed there). -/
public theorem esymmSub_shift_in_weight (w : ℕ → ℕ) (j h r d : ℕ) (hj : j < h) :
    esymmSub (fun i => if i = j then w j + d else w i) (r + 1) h
      = esymmSub w (r + 1) h + d * esymmFin w r ((Finset.range h).erase j) := by
  have hnot : j ∉ (Finset.range h).erase j := Finset.notMem_erase j _
  have hcongr : ∀ i ∈ (Finset.range h).erase j,
      (fun i => if i = j then w j + d else w i) i = w i := by
    intro i hi
    have hne : i ≠ j := fun h => hnot (h ▸ hi)
    simp only [hne, ite_false]
  rw [esymmSub_affine_in_weight _ j h r hj, esymmSub_affine_in_weight w j h r hj,
    esymmFin_congr _ w (r + 1) _ hcongr, esymmFin_congr _ w r _ hcongr]
  have hself : (if j = j then w j + d else w j) = w j + d := by simp
  rw [hself]
  ring

/-- **The peak step's derivative in an interior weight.** The peak step `e_{r+1} − e_r` of `range h` increases by `d`
times the peak step of the sequence with index `j` **deleted**, evaluated at `r`. So raising a weight moves the peak in
the direction of the shorter sequence's own peak.

The hypothesis `1 ≤ r` is not decoration. At `r = 0` the deleted sequence's "step at `−1`" should contribute `e_0 = 1`,
because it is `e_0 − e_{−1}` with the empty elementary symmetric function `e_{−1} = 0`; `Nat` subtraction gives `r − 1 = 0`
instead, so the identity is false there by exactly `d`. Stating the theorem where it is true is the same lesson as
`VON-C-000511`, one index down. -/
public theorem esymmSub_peakStep_shift_in_weight (w : ℕ → ℕ) (j h r d : ℕ) (hj : j < h) (hr : 1 ≤ r) :
    ((esymmSub (fun i => if i = j then w j + d else w i) (r + 1) h : ℤ)
        - (esymmSub (fun i => if i = j then w j + d else w i) r h : ℤ))
      = ((esymmSub w (r + 1) h : ℤ) - (esymmSub w r h : ℤ))
        + (d : ℤ) * ((esymmFin w r ((Finset.range h).erase j) : ℤ)
            - (esymmFin w (r - 1) ((Finset.range h).erase j) : ℤ)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [esymmSub_shift_in_weight w j h (r' + 1) d hj, esymmSub_shift_in_weight w j h r' d hj]
  have hr' : r' + 1 - 1 = r' := by omega
  rw [hr']
  push_cast
  ring

/-- **The interior monotonicity law.** If the sequence with index `j` deleted has a nonnegative peak step at `r`, then
raising `w j` does not decrease the peak step of the full sequence at `r + 1`. So the peak of the full sequence cannot
move down when a weight is raised above the deleted sequence's own peak.

This is the interior-weight counterpart of `esymmSub_peakStep_succ` (the last-weight case), and it is `von-e-235`'s
measured law in the direction the measurement supports: the reduction from the full sequence to a shorter one that
`esymmSub_mono` gives at the top, available at an interior rung. -/
public theorem esymmSub_peakStep_shift_mono (w : ℕ → ℕ) (j h r d : ℕ) (hj : j < h) (hr : 1 ≤ r)
    (hdel : esymmFin w (r - 1) ((Finset.range h).erase j) ≤ esymmFin w r ((Finset.range h).erase j)) :
    ((esymmSub (fun i => if i = j then w j + d else w i) (r + 1) h : ℤ)
        - (esymmSub (fun i => if i = j then w j + d else w i) r h : ℤ))
      ≥ ((esymmSub w (r + 1) h : ℤ) - (esymmSub w r h : ℤ)) := by
  rw [esymmSub_peakStep_shift_in_weight w j h r d hj hr]
  have hz : (0 : ℤ) ≤ (esymmFin w r ((Finset.range h).erase j) : ℤ)
      - (esymmFin w (r - 1) ((Finset.range h).erase j) : ℤ) := by
    have hc : (esymmFin w (r - 1) ((Finset.range h).erase j) : ℤ)
        ≤ (esymmFin w r ((Finset.range h).erase j) : ℤ) := by exact_mod_cast hdel
    linarith
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  nlinarith [hz, hd0]


/-- **The interior threshold criterion.** Raising `w j` by `d` makes the rung `r+1` reach the rung `r` exactly when
`d` times the *deleted* sequence's peak step at `r` covers the full sequence's deficit at `r+1`.

Written multiplied, never divided: `d · (e_r − e_{r−1})(del) ≥ (e_r − e_{r+1})(w)`. This is the interior analogue of the
top-rung criterion `VON-C-000492`, and it says the threshold for an interior weight is the peak step of the sequence with
that weight removed. -/
public theorem esymmSub_interior_peak_iff (w : ℕ → ℕ) (j h r d : ℕ) (hj : j < h) (hr : 1 ≤ r) :
    esymmSub (fun i => if i = j then w j + d else w i) r h
        ≤ esymmSub (fun i => if i = j then w j + d else w i) (r + 1) h
      ↔ (d : ℤ) * ((esymmFin w r ((Finset.range h).erase j) : ℤ)
            - (esymmFin w (r - 1) ((Finset.range h).erase j) : ℤ))
          ≥ (esymmSub w r h : ℤ) - (esymmSub w (r + 1) h : ℤ) := by
  have hiff : (esymmSub (fun i => if i = j then w j + d else w i) r h
        ≤ esymmSub (fun i => if i = j then w j + d else w i) (r + 1) h)
      ↔ ((esymmSub (fun i => if i = j then w j + d else w i) r h : ℤ)
          ≤ (esymmSub (fun i => if i = j then w j + d else w i) (r + 1) h : ℤ)) := by
    constructor
    · intro hle; exact_mod_cast hle
    · intro hle; exact_mod_cast hle
  rw [hiff]
  have hkey := esymmSub_peakStep_shift_in_weight w j h r d hj hr
  constructor
  · intro hle; linarith
  · intro hle; linarith

/-- **The direction is decided by the deleted sequence.** With `d > 0`, raising `w j` strictly increases the peak step at
`r+1` exactly when the sequence with index `j` removed has a strictly positive peak step at `r`, and strictly decreases it
exactly when that step is strictly negative.

So a weight increase moves the rung `r+1` in the direction of the **shorter** sequence's peak: it helps the rung when the
shorter sequence is still ascending there, and hurts it when the shorter sequence has already turned. This is the sharp
form of `von-e-235`'s measured law. -/
public theorem esymmSub_peakStep_shift_iff (w : ℕ → ℕ) (j h r d : ℕ) (hj : j < h) (hr : 1 ≤ r) (hd : 0 < d) :
    (0 < (esymmFin w r ((Finset.range h).erase j) : ℤ)
          - (esymmFin w (r - 1) ((Finset.range h).erase j) : ℤ))
      ↔ ((esymmSub w (r + 1) h : ℤ) - (esymmSub w r h : ℤ))
          < ((esymmSub (fun i => if i = j then w j + d else w i) (r + 1) h : ℤ)
              - (esymmSub (fun i => if i = j then w j + d else w i) r h : ℤ)) := by
  have hkey := esymmSub_peakStep_shift_in_weight w j h r d hj hr
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  constructor
  · intro hpos
    nlinarith [hkey, hdpos]
  · intro hlt
    by_contra hle
    push Not at hle
    nlinarith [hkey, hdpos, hle]


/-- **A negative margin plus a negative peak step stays negative.** The recursion `peakStep w (k+1) = topMargin w k +
w (k+2) · peakStep w k` has both terms negative, so the sign cannot recover. Three lines, and it is the structural
reason the elementary symmetric coefficients are unimodal: once the share starts to descend, it keeps descending. -/
public theorem peakStep_neg_step (w : ℕ → ℕ) (k : ℕ)
    (ht : topMargin w k < 0) (hs : peakStep w k < 0) : peakStep w (k + 1) < 0 := by
  rw [peakStep_succ]
  have hw : (0 : ℤ) ≤ (w (k + 2) : ℤ) := Int.natCast_nonneg _
  have hprod : (w (k + 2) : ℤ) * peakStep w k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw (le_of_lt hs)
  linarith

/-- **The margin is negative exactly when the reciprocal sum exceeds one.** This is `topMargin_eq_prod_mul_recip` with
the sign read off, and it connects the unimodality below to `VON-C-000492`'s drop condition: the same inequality
`1 < Σ 1/w_j` that makes the top rung fall is what makes the descent irreversible. -/
public theorem topMargin_neg_of_one_lt_recipSum (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (k : ℕ)
    (hσ : 1 < recipSum w (k + 2)) : (topMargin w k : ℚ) < 0 := by
  rw [topMargin_eq_prod_mul_recip w hw k]
  have hne : prefixProd w (k + 2) ≠ 0 := by
    simp only [prefixProd]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hw j)
  have hP : (0 : ℚ) < (prefixProd w (k + 2) : ℚ) := by
    have h : (0 : ℕ) < prefixProd w (k + 2) := Nat.pos_of_ne_zero hne
    exact_mod_cast h
  nlinarith

/-- **Once the peak step is negative it stays negative** — the unimodality of the coefficients, stated as the
irreversibility of the descent. Requires the margin to be negative throughout the range, which
`topMargin_neg_of_one_lt_recipSum` supplies wherever the reciprocal sum exceeds one. -/
public theorem peakStep_neg_all (w : ℕ → ℕ) (j : ℕ)
    (ht : ∀ m, j ≤ m → topMargin w m < 0) :
    ∀ n, j ≤ n → peakStep w j < 0 → peakStep w n < 0 := by
  intro n hjn h
  induction n, hjn using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact peakStep_neg_step w m (ht m hm) ih

/-- The ladder's reciprocal sum is at least two, from two terms on: `1/w_0 + 1/w_1 = 2`. -/
public theorem two_le_recipSum_ladderWeight (m : ℕ) (hm : 2 ≤ m) : (2 : ℚ) ≤ recipSum ladderWeight m := by
  have hsplit : recipSum ladderWeight 2
      = 1 / (ladderWeight 0 : ℚ) + 1 / (ladderWeight 1 : ℚ) := by
    simp only [recipSum, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have h2 : recipSum ladderWeight 2 = 2 := by
    rw [hsplit, ladderWeight_zero, ladderWeight_one]
    norm_num
  calc (2 : ℚ) = recipSum ladderWeight 2 := h2.symm
    _ ≤ recipSum ladderWeight m := recipSum_mono ladderWeight hm

/-- **The ladder's top margin is negative at every index** — its reciprocal sum exceeds one, so the top rung always
falls. -/
public theorem ladder_topMargin_neg (k : ℕ) : topMargin ladderWeight k < 0 := by
  have hw : ∀ j, ladderWeight j ≠ 0 := fun j => ne_of_gt (ladderWeight_pos j)
  have hσ : (1 : ℚ) < recipSum ladderWeight (k + 2) := by
    have h := two_le_recipSum_ladderWeight (k + 2) (by omega)
    linarith
  have h := topMargin_neg_of_one_lt_recipSum ladderWeight hw k hσ
  exact_mod_cast h

/-- **The ladder's elementary symmetric coefficients are unimodal, with the descent irreversible.** Once the peak step
is negative at any index, it is negative at every later index. Combined with `ladder_peak_at_top_all` — which says the
steps are positive up to the top — this says the ladder's share rises monotonically to the top and then descends: exactly
one sign change, and it is the reason the peak cannot move more than one rung under a weight increase (`von-e-237`).

Note that this needs nothing about the tower's growth: it is a consequence of `1 < Σ 1/w_j` alone, i.e. of the top rung's
drop condition holding at every prefix. -/
public theorem ladder_peakStep_neg_stays (j n : ℕ) (hjn : j ≤ n) (h : peakStep ladderWeight j < 0) :
    peakStep ladderWeight n < 0 :=
  peakStep_neg_all ladderWeight j (fun m _ => ladder_topMargin_neg m) n hjn h


/-- **The full share rises wherever the deleted share rises.** With `j` isolated in `range h`, the rung difference of the
full family is a positive combination of two rung differences of the family with `j` removed:

    e_r − e_{r−1}  =  (E_r − E_{r−1})  +  w_j · (E_{r−1} − E_{r−2})

so if the deleted family's share is still rising at both `r−1` and `r`, the full family's share is still rising at `r`.

**This is the mechanism behind the measured law that deleting one weight lowers the peak by at most one rung**
(`von-e-239`: `p − q ∈ {0,1}` over 52,353 single-weight deletions, never outside). Since the deleted sequence is unimodal
(`VON-C-000516`), it rises at every rung up to its own peak, so the full family rises at every rung up to that peak too —
its peak is never lower. -/
public theorem esymmSub_step_of_deletion (w : ℕ → ℕ) (j h r : ℕ) (hj : j < h) (hr : 2 ≤ r)
    (h1 : esymmFin w (r - 1) ((Finset.range h).erase j) ≤ esymmFin w r ((Finset.range h).erase j))
    (h2 : esymmFin w (r - 2) ((Finset.range h).erase j)
      ≤ esymmFin w (r - 1) ((Finset.range h).erase j)) :
    esymmSub w (r - 1) h ≤ esymmSub w r h := by
  have e1 : esymmSub w r h
      = esymmFin w r ((Finset.range h).erase j) + w j * esymmFin w (r - 1) ((Finset.range h).erase j) := by
    have h := esymmSub_affine_in_weight w j h (r - 1) hj
    rwa [show r - 1 + 1 = r from by omega] at h
  have e2 : esymmSub w (r - 1) h
      = esymmFin w (r - 1) ((Finset.range h).erase j)
        + w j * esymmFin w (r - 2) ((Finset.range h).erase j) := by
    have h := esymmSub_affine_in_weight w j h (r - 2) hj
    rwa [show r - 2 + 1 = r - 1 from by omega] at h
  rw [e1, e2]
  nlinarith [h1, h2]

/-- The first rung: `e_1 ≥ e_0` whenever the deleted family's `E_1` is at least `E_0 = 1`. The `r = 1` case of
`esymmSub_step_of_deletion`, handled separately because it has no `E_{r−2}`. -/
public theorem esymmSub_step_one_of_deletion (w : ℕ → ℕ) (j h : ℕ) (hj : j < h)
    (h1 : esymmFin w 0 ((Finset.range h).erase j) ≤ esymmFin w 1 ((Finset.range h).erase j)) :
    esymmSub w 0 h ≤ esymmSub w 1 h := by
  have e1 : esymmSub w 1 h
      = esymmFin w 1 ((Finset.range h).erase j) + w j * esymmFin w 0 ((Finset.range h).erase j) := by
    have h := esymmSub_affine_in_weight w j h 0 hj
    rwa [show 0 + 1 = 1 from rfl] at h
  have hE0 : esymmFin w 0 ((Finset.range h).erase j) = 1 := by simp [esymmFin]
  have hzero : esymmSub w 0 h = 1 := by simp [esymmSub]
  rw [hE0] at h1
  rw [e1, hzero, hE0]
  omega

/-- **Deletion lowers every rung.** The `r`-subsets of `range h` avoiding `j` are a subfamily of all `r`-subsets, so
`E_r ≤ e_r` for every `r`. -/
public theorem esymmFin_erase_le (w : ℕ → ℕ) (j h r : ℕ) (_hj : j < h) :
    esymmFin w r ((Finset.range h).erase j) ≤ esymmSub w r h := by
  have hsub : (Finset.range h).erase j ⊆ Finset.range h := Finset.erase_subset _ _
  have hmain : (Finset.powersetCard r ((Finset.range h).erase j)).sum (fun t => t.prod w)
      ≤ (Finset.powersetCard r (Finset.range h)).sum (fun t => t.prod w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (n := r) hsub)
      (fun t _ _ => Nat.zero_le _)
  simpa only [esymmFin, esymmSub] using hmain


/-- Adding a weight to the index set preserves a rising pair of rungs at `r ≥ 2`:

    E_r(insert j s) − E_{r−1}(insert j s)
      = (E_r(s) − E_{r−1}(s)) + w_j · (E_{r−1}(s) − E_{r−2}(s))

the same positive combination as `VON-C-000518`, with `insert j s` in place of `range h` — which is what lets it iterate
over any number of deleted weights. -/
public theorem esymmFin_rise_insert (w : ℕ → ℕ) (s : Finset ℕ) (j r : ℕ) (hj : j ∉ s) (hr : 2 ≤ r)
    (h1 : esymmFin w (r - 1) s ≤ esymmFin w r s)
    (h2 : esymmFin w (r - 2) s ≤ esymmFin w (r - 1) s) :
    esymmFin w (r - 1) (insert j s) ≤ esymmFin w r (insert j s) := by
  have e1 : esymmFin w r (insert j s) = esymmFin w r s + w j * esymmFin w (r - 1) s := by
    have h := esymmFin_insert w (r - 1) s j hj
    rwa [show r - 1 + 1 = r from by omega] at h
  have e2 : esymmFin w (r - 1) (insert j s) = esymmFin w (r - 1) s + w j * esymmFin w (r - 2) s := by
    have h := esymmFin_insert w (r - 2) s j hj
    rwa [show r - 2 + 1 = r - 1 from by omega] at h
  rw [e1, e2]
  nlinarith [h1, h2]

/-- The first rung has no `E_{r−2}`, so it is handled separately: `E_0 = 1` for every index set, and the added weight
supplies the `1` needed at rung one. **The positivity of the added weight is required** — with `w j = 0` and every weight
in `s` zero, `E_1 = 0 < 1 = E_0` and the first rung descends. -/
public theorem esymmFin_rise_one (w : ℕ → ℕ) (s : Finset ℕ) (j : ℕ) (hj : j ∉ s) (hpos : 1 ≤ w j) :
    esymmFin w 0 (insert j s) ≤ esymmFin w 1 (insert j s) := by
  have e0 : esymmFin w 0 s = 1 := by simp [esymmFin]
  have e0' : esymmFin w 0 (insert j s) = 1 := by simp [esymmFin]
  have e1 : esymmFin w 1 (insert j s) = esymmFin w 1 s + w j * esymmFin w 0 s := esymmFin_insert w 0 s j hj
  rw [e0', e1, e0]
  have : (1 : ℕ) * 1 ≤ w j * 1 := by
    exact Nat.mul_le_mul_right 1 hpos
  omega

/-- **Rising runs are monotone under adding weights to the index set.** If the share on `core` is rising at every rung up to
`r`, then so is the share on any `core ∪ t`.

Combined with `VON-C-000516`'s unimodality this places a family's peak at or above every sub-family's: a sub-family rises
at every rung up to its own peak, so any larger family does too. Iterated over deleted weights it gives the measured law
that deleting `m` weights lowers the peak by at most `m` (`von-e-240`: 52,093 deletions, `p − q ∈ [0, m]` throughout, and
`p − q = m` in the typical case). -/
public theorem esymmFin_rise_mono (w : ℕ → ℕ) (r : ℕ) (core : Finset ℕ) (t : Finset ℕ)
    (hw : ∀ i, 1 ≤ w i) (hd : Disjoint core t)
    (h : ∀ s, 1 ≤ s → s ≤ r → esymmFin w (s - 1) core ≤ esymmFin w s core) :
    ∀ s, 1 ≤ s → s ≤ r → esymmFin w (s - 1) (core ∪ t) ≤ esymmFin w s (core ∪ t) := by
  induction t using Finset.induction with
  | empty => simpa using h
  | insert j t' hjt ih =>
    have hdisj := Finset.disjoint_insert_right.mp hd
    have hdj : Disjoint core t' := hdisj.2
    have hjcore : j ∉ core := hdisj.1
    have ih' := ih hdj
    have hj : j ∉ core ∪ t' := by
      simp only [Finset.mem_union]
      rintro (h' | h')
      · exact hjcore h'
      · exact hjt h'
    have hgoal : core ∪ (insert j t') = insert j (core ∪ t') := by
      rw [Finset.insert_eq, Finset.insert_eq]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton]
      tauto
    intro s hs1 hsr
    rw [hgoal]
    rcases Nat.lt_or_ge s 2 with hs | hs
    · interval_cases s
      exact esymmFin_rise_one w (core ∪ t') j hj (hw j)
    · exact esymmFin_rise_insert w (core ∪ t') j s hj hs
        (ih' s (by omega) hsr) (ih' (s - 1) (by omega) (by omega))


/-- **A share rises up to rung `r`.** The elementary symmetric coefficients of a family, read as a sequence, rise at every
rung from `1` to `r`. This is the `argmax`-free way to say "the peak has not been passed by rung `r`", and it is the form
in which the rise theorems of `VON-C-000519` are stated — which is why the peak comparison below needs no `argmax`. -/
public def shareRises (e : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ r → e (s - 1) ≤ e s

/-- A rising run can be truncated. -/
public theorem shareRises_mono (e : ℕ → ℕ) {r q : ℕ} (h : shareRises e q) (hrq : r ≤ q) :
    shareRises e r :=
  fun s hs1 hsr => h s hs1 (le_trans hsr hrq)

/-- **The sub-family's rising run is never longer than the larger family's.** If the share on `core` rises all the way to
rung `q` and the share on `core ∪ t` fails to rise past rung `p`, then `q ≤ p`.

This is `VON-C-000519`'s `esymmFin_rise_mono` read contrapositively, and it is the peak-position statement the earlier slope
theorems were missing: **the larger family's peak is never below the smaller one's**, stated without an `argmax` and hence
without the definitional work `argmax` would require. -/
public theorem sub_rise_le (w : ℕ → ℕ) (core t : Finset ℕ) (p q : ℕ)
    (hw : ∀ i, 1 ≤ w i) (hd : Disjoint core t)
    (hfull : ¬ shareRises (fun k => esymmFin w k (core ∪ t)) (p + 1))
    (hcore : shareRises (fun k => esymmFin w k core) q) :
    q ≤ p := by
  by_contra hlt
  push Not at hlt
  have h1 : shareRises (fun k => esymmFin w k core) (p + 1) := shareRises_mono _ hcore hlt
  exact hfull (esymmFin_rise_mono w (p + 1) core t hw hd h1)

/-- **Deleting weights never lengthens the rising run.** The special case of `sub_rise_le` where the sub-family is the
larger one with some indices removed — the form a peak-position statement takes for `esymmSub`, since
`esymmSub w k h = esymmFin w k (range h)`. -/
public theorem shareRises_sdiff_le (w : ℕ → ℕ) (p q : ℕ) (del keep : Finset ℕ)
    (hdel : del ⊆ keep) (hw : ∀ i, 1 ≤ w i)
    (hfull : ¬ shareRises (fun k => esymmFin w k keep) (p + 1))
    (hsub : shareRises (fun k => esymmFin w k del) q) :
    q ≤ p := by
  have hd : Disjoint del (keep \ del) := Finset.disjoint_sdiff
  have hunion : del ∪ (keep \ del) = keep := Finset.union_sdiff_of_subset hdel
  have hfull' : ¬ shareRises (fun k => esymmFin w k (del ∪ (keep \ del))) (p + 1) := by
    rwa [hunion]
  exact sub_rise_le w del (keep \ del) p q hw hd hfull' hsub


/-- **The ladder's top rung does not exceed the one beneath it.** Since `Σ_{j<h} 1/w_j > 1` for `h ≥ 2`, the drop condition
of `VON-C-000492` — read at the ladder — says the top rung `e_h` is at most `e_{h−1}`.

This is the half of the peak's position that `VON-C-000512` does not give. Without it the phrase "the peak is at the top"
is **false**: the top rung is `e_h`, and it sits below `e_{h−1}`. See `VON-C-000521`. -/
public theorem ladder_top_rung_le (h : ℕ) (hh : 2 ≤ h) :
    esymmSub ladderWeight h h ≤ esymmSub ladderWeight (h - 1) h := by
  have hw : ∀ j, ladderWeight j ≠ 0 := fun j => ne_of_gt (ladderWeight_pos j)
  have hσ : (1 : ℚ) ≤ recipSum ladderWeight h := by
    have h2 := two_le_recipSum_ladderWeight h hh
    linarith
  have hmain := (esymmComp_ge_prod_iff_recip ladderWeight hw (h - 1)).mpr (by
    rw [show h - 1 + 1 = h from by omega]
    exact hσ)
  rw [show h - 1 + 1 = h from by omega] at hmain
  have hcomp : esymmComp ladderWeight h = esymmSub ladderWeight (h - 1) h := by
    have := esymmComp_eq_esymmSub ladderWeight (h - 1)
    rwa [show h - 1 + 1 = h from by omega] at this
  rw [hcomp, ← esymmSub_self] at hmain
  omega

/-- **Rung `h−1` of the ladder's share is a strict local maximum**, for `h ≥ 5`: it exceeds the rung below it
(`VON-C-000512`) and the rung above it (`ladder_top_rung_le`).

**What this does and does not say.** It is a *local* statement about two neighbouring comparisons. It is not "the peak is at
`h−1`", because that is a statement about all rungs, and `VON-C-000512` gives rung comparisons on prefixes of increasing
length rather than on a fixed prefix. Unimodality (`VON-C-000517`, Newton) is what upgrades local to global, and until that
is formalised the global claim is measured (`von-e-241`) and not proved. -/
public theorem ladder_rung_pred_strict_max (h : ℕ) (hh : 5 ≤ h) :
    esymmSub ladderWeight (h - 1) h > esymmSub ladderWeight (h - 2) h
      ∧ esymmSub ladderWeight (h - 1) h ≥ esymmSub ladderWeight h h := by
  refine ⟨?_, ladder_top_rung_le h (by omega)⟩
  have h1 : 0 < peakStep ladderWeight (h - 2) := ladder_peak_at_top_all (h - 2) (by omega)
  have hidx : h - 2 + 1 = h - 1 := by omega
  have hidx2 : h - 2 + 2 = h := by omega
  simp only [peakStep, hidx, hidx2] at h1
  linarith


/-! **The top two interior rungs rise whenever the reciprocal sum is at most `2`.**

`esymmComp2_mul_eq` gives `e_{m−2} = τ_m · P` and `esymmComp_rat_eq` gives `e_{m−1} = σ_m · P`, where
`τ` is the pairwise reciprocal sum and `σ` the reciprocal sum. So `e_{m−2} ≤ e_{m−1}` reduces to
`τ_m ≤ σ_m`. The route is `2τ ≤ σ²` by induction, then `σ²/2 ≤ σ` because `σ ≤ 2`.

This is the general form of what `VON-C-000512` proved for the ladder alone. -/

/-- `(1/2)^j = 1/2^j` in `ℚ`. -/
public theorem half_pow_eq_one_div (j : ℕ) : (1 / 2 : ℚ) ^ j = 1 / (2 : ℚ) ^ j := by
  induction j with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; ring

/-- **If every weight is at least a power of two, the reciprocal sum is at most `2`.** -/
public theorem recipSum_le_two_of_two_pow_le (w : ℕ → ℕ) (n : ℕ) (h : ∀ j, j < n → 2 ^ j ≤ w j) :
    recipSum w n ≤ 2 := by
  have hterm : ∀ j ∈ Finset.range n, (1 / (w j : ℚ)) ≤ (1 / 2 : ℚ) ^ j := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    have hw : (2 : ℚ) ^ j ≤ (w j : ℚ) := by exact_mod_cast h j hj'
    have hpos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
    have hle : (1 : ℚ) / (w j : ℚ) ≤ 1 / (2 : ℚ) ^ j := one_div_le_one_div_of_le hpos hw
    rw [half_pow_eq_one_div j]
    exact hle
  have hsum : recipSum w n ≤ (Finset.range n).sum (fun j => (1 / 2 : ℚ) ^ j) := by
    simp only [recipSum]
    exact Finset.sum_le_sum hterm
  exact le_trans hsum (sum_half_pow_le n)

/-- **`2τ ≤ σ²`.** The pairwise reciprocal sum is at most half the square of the reciprocal sum — the
elementary identity `2τ = σ² − Σ 1/w_j²` with the square dropped. Proved by induction on the length:
appending one term adds `2·a·σ` to the left and `2·a·σ + a²` to the right. No hypothesis on the
weights is needed: the bound is algebraic. -/
public theorem two_mul_recipPair_le_sq (w : ℕ → ℕ) (m : ℕ) :
    2 * recipPair w m ≤ (recipSum w m) ^ 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => rw [recipPair, recipSum_zero]; norm_num
    | 1 =>
      rw [recipPair, recipSum_succ, recipSum_zero]
      have : (0 : ℚ) ≤ 1 / (w 0 : ℚ) := by positivity
      nlinarith
    | (k + 2) =>
      have hσ : recipSum w (k + 2) = recipSum w (k + 1) + 1 / (w (k + 1) : ℚ) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, recipSum_succ]
      have hih := ih (k + 1) (by omega)
      have ha : (0 : ℚ) ≤ 1 / (w (k + 1) : ℚ) := by positivity
      have hpair : recipPair w (k + 2)
          = recipPair w (k + 1) + (1 / (w (k + 1) : ℚ)) * recipSum w (k + 1) := by
        rw [recipPair]
        simp only [recipSum]
      rw [hpair, hσ]
      nlinarith [hih, ha, sq_nonneg (1 / (w (k + 1) : ℚ))]

/-- **If the reciprocal sum is at most `2`, the pairwise reciprocal sum is at most it.** -/
public theorem recipPair_le_recipSum_of_le_two (w : ℕ → ℕ) (m : ℕ)
    (h : recipSum w m ≤ 2) : recipPair w m ≤ recipSum w m := by
  have h2 := two_mul_recipPair_le_sq w m
  have hσ0 : (0 : ℚ) ≤ recipSum w m := by
    simp only [recipSum]
    positivity
  nlinarith [h2, hσ0, h]

/-- **The two rungs below the top rise whenever the reciprocal sum is at most `2`.**

`e_{m−2} = τ·P` (`esymmComp2_mul_eq`) and `e_{m−1} = σ·P` (`esymmComp_rat_eq`), so `τ ≤ σ` gives the
comparison. This is the general form of `ladder_peak_at_top_all`, which proves the same comparison for the
ladder alone by a propagation argument over five exact threshold values. -/
public theorem esymmSub_rise_of_recipSum_le_two (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (m : ℕ)
    (hσ : recipSum w (m + 2) ≤ 2) :
    esymmSub w m (m + 2) ≤ esymmSub w (m + 1) (m + 2) := by
  have hPnn : (0 : ℚ) ≤ (((Finset.range (m + 2)).prod w : ℕ) : ℚ) := by positivity
  have hPne : (((Finset.range (m + 2)).prod w : ℕ) : ℚ) ≠ 0 := by
    have : (Finset.range (m + 2)).prod w ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _; exact hw j
    exact_mod_cast this
  have hτ : recipPair w (m + 2) ≤ recipSum w (m + 2) := recipPair_le_recipSum_of_le_two w (m + 2) hσ
  have hcomp2 : ((esymmComp2 w (m + 2) : ℕ) : ℚ)
      = recipPair w (m + 2) * (((Finset.range (m + 2)).prod w : ℕ) : ℚ) := esymmComp2_mul_eq w hw m
  have hcomp : ((esymmComp w (m + 2) : ℕ) : ℚ)
      = recipSum w (m + 2) * (((Finset.range (m + 2)).prod w : ℕ) : ℚ) :=
    (div_eq_iff hPne).mp (esymmComp_rat_eq w hw (m + 2))
  have hle : ((esymmComp2 w (m + 2) : ℕ) : ℚ) ≤ ((esymmComp w (m + 2) : ℕ) : ℚ) := by
    rw [hcomp2, hcomp]
    exact mul_le_mul_of_nonneg_right hτ hPnn
  rw [← esymmComp2_eq w m, ← esymmComp_eq_esymmSub w (m + 1)]
  exact_mod_cast hle


/-! **The ladder satisfies the exact criterion, so its two rungs below the top rise by a general route.**

`VON-C-000526` needed `σ ≤ 2`; the ladder's `σ ≈ 2.6459` excluded it. Using the exact identity instead — `τ ≤ σ ⟺
σ² − 2σ ≤ Σ a_j²` — the ladder qualifies, because `Σ a_j² ≥ 1 + 1 + 1/4 = 9/4` while `σ² − 2σ < 1.71`. -/

/-- `Σ_{j<m} (1/w_j)²`. -/
@[expose] public noncomputable def recipSq (w : ℕ → ℕ) (m : ℕ) : ℚ :=
  (Finset.range m).sum (fun j => (1 / (w j : ℚ)) ^ 2)

public theorem recipSq_succ (w : ℕ → ℕ) (m : ℕ) :
    recipSq w (m + 1) = recipSq w m + (1 / (w m : ℚ)) ^ 2 := by
  simp only [recipSq, Finset.sum_range_succ]

public theorem recipSq_zero (w : ℕ → ℕ) : recipSq w 0 = 0 := by
  simp only [recipSq, Finset.sum_range_zero]

public theorem recipSq_nonneg (w : ℕ → ℕ) (m : ℕ) : 0 ≤ recipSq w m := by
  simp only [recipSq]
  positivity

/-- **`2τ = σ² − Σ a²`** — the exact identity `2τ ≤ σ²` throws a term away from. -/
public theorem two_mul_recipPair_eq_sq_sub_recipSq (w : ℕ → ℕ) (m : ℕ) :
    2 * recipPair w m = (recipSum w m) ^ 2 - recipSq w m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => rw [recipPair, recipSum_zero, recipSq_zero]; norm_num
    | 1 => rw [recipPair, recipSum_succ, recipSum_zero, recipSq_succ, recipSq_zero]; norm_num
    | (k + 2) =>
      have hpair : recipPair w (k + 2)
          = recipPair w (k + 1) + (1 / (w (k + 1) : ℚ)) * recipSum w (k + 1) := by
        rw [recipPair]
        simp only [recipSum]
      have hσ : recipSum w (k + 2) = recipSum w (k + 1) + 1 / (w (k + 1) : ℚ) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, recipSum_succ]
      have hQ : recipSq w (k + 2) = recipSq w (k + 1) + (1 / (w (k + 1) : ℚ)) ^ 2 := by
        rw [show k + 2 = (k + 1) + 1 from rfl, recipSq_succ]
      have hih := ih (k + 1) (by omega)
      rw [hpair, hσ, hQ]
      nlinarith [hih]

/-- **`τ ≤ σ` follows from the exact criterion.** -/
public theorem recipPair_le_recipSum_of_sq_le (w : ℕ → ℕ) (m : ℕ)
    (h : (recipSum w m) ^ 2 - 2 * recipSum w m ≤ recipSq w m) : recipPair w m ≤ recipSum w m := by
  have hid := two_mul_recipPair_eq_sq_sub_recipSq w m
  nlinarith [hid, h]

/-- `t² − 2t` is increasing on `t ≥ 1`. -/
public theorem sq_sub_two_mono {a c : ℚ} (h1 : 1 ≤ a) (h2 : a ≤ c) : a ^ 2 - 2 * a ≤ c ^ 2 - 2 * c := by
  have ha : (0 : ℚ) ≤ a - 1 := by linarith
  have hc : a - 1 ≤ c - 1 := by linarith
  have hsq : (a - 1) ^ 2 ≤ (c - 1) ^ 2 := by nlinarith
  nlinarith [hsq]


/-- **The ladder's `Σ a_j²` is at least `9/4`**, from `w_0 = w_1 = 1` and `w_2 = 2`. -/
public theorem ladder_recipSq_ge (m : ℕ) (hm : 3 ≤ m) : (9 : ℚ) / 4 ≤ recipSq ladderWeight m := by
  have h0 : ladderWeight 0 = 1 := ladderWeight_zero
  have h1 : ladderWeight 1 = 1 := by decide
  have h2 : ladderWeight 2 = 2 := by decide
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range m := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle : (∑ j ∈ ({0, 1, 2} : Finset ℕ), (1 / (ladderWeight j : ℚ)) ^ 2) ≤ recipSq ladderWeight m := by
    simp only [recipSq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
  have hval : (∑ j ∈ ({0, 1, 2} : Finset ℕ), (1 / (ladderWeight j : ℚ)) ^ 2) = 9 / 4 := by
    simp [h0, h1, h2]
    norm_num
  rw [hval] at hle
  exact hle

/-- **The ladder's `τ ≤ σ`.** The exact criterion, with `σ ≤ 173356/65520` and `Σ a_j² ≥ 9/4`. -/
public theorem ladder_recipPair_le_recipSum (m : ℕ) (hm : 3 ≤ m) :
    recipPair ladderWeight m ≤ recipSum ladderWeight m := by
  refine recipPair_le_recipSum_of_sq_le ladderWeight m ?_
  have hσ1 : 1 ≤ recipSum ladderWeight m := ladder_recipSum_ge_one m (by omega)
  have hσc : recipSum ladderWeight m ≤ 173356 / 65520 := recipSum_ladderWeight_le m
  have hmono := sq_sub_two_mono hσ1 hσc
  have hcc : (173356 : ℚ) / 65520 ^ 2 - 2 * (173356 / 65520) ≤ 9 / 4 := by norm_num
  have hsq := ladder_recipSq_ge m hm
  nlinarith [hmono, hcc, hsq]

/-- **The ladder's two rungs below the top rise** — `e_{k} ≤ e_{k+1}` on the prefix of length `k+2`.

Same comparison as `ladder_peak_at_top_all`, obtained without the five-value propagation: the exact criterion is
satisfied because `Σ a_j² ≥ 9/4 > σ² − 2σ`. -/
public theorem ladder_rung_two_below_top_le (k : ℕ) (hk : 1 ≤ k) :
    esymmSub ladderWeight k (k + 2) ≤ esymmSub ladderWeight (k + 1) (k + 2) := by
  have hw : ∀ j, ladderWeight j ≠ 0 := fun j => ne_of_gt (ladderWeight_pos j)
  have hPnn : (0 : ℚ) ≤ (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) := by positivity
  have hPne : (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) ≠ 0 := by
    have : (Finset.range (k + 2)).prod ladderWeight ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _; exact hw j
    exact_mod_cast this
  have hτ : recipPair ladderWeight (k + 2) ≤ recipSum ladderWeight (k + 2) :=
    ladder_recipPair_le_recipSum (k + 2) (by omega)
  have hcomp2 : ((esymmComp2 ladderWeight (k + 2) : ℕ) : ℚ)
      = recipPair ladderWeight (k + 2) * (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) :=
    esymmComp2_mul_eq ladderWeight hw k
  have hcomp : ((esymmComp ladderWeight (k + 2) : ℕ) : ℚ)
      = recipSum ladderWeight (k + 2) * (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) :=
    (div_eq_iff hPne).mp (esymmComp_rat_eq ladderWeight hw (k + 2))
  have hle : ((esymmComp2 ladderWeight (k + 2) : ℕ) : ℚ)
      ≤ ((esymmComp ladderWeight (k + 2) : ℕ) : ℚ) := by
    rw [hcomp2, hcomp]
    exact mul_le_mul_of_nonneg_right hτ hPnn
  rw [← esymmComp2_eq ladderWeight k, ← esymmComp_eq_esymmSub ladderWeight (k + 1)]
  exact_mod_cast hle


/-! **Strictness: the ladder's rungs below the top rise strictly, at every index from `1`.**

`VON-C-000527` proved `e_k ≤ e_{k+1}` on the prefix of length `k+2` for `k ≥ 1`. The margin is not tight: `Σ a_j² ≥ 9/4`
while `σ² − 2σ ≤ 458483281/268304400 ≈ 1.70882 ≤ 7/4`, so the comparison is strict.

`ladder_peak_at_top_all` (`VON-C-000512`) proves `0 < peakStep ladderWeight k` for `k ≥ 3`; the strict form here gives it
from `k ≥ 1`, so this is not merely a second proof of the same statement but a slightly wider one. -/

/-- **`τ < σ` from the strict criterion.** -/
public theorem recipPair_lt_recipSum_of_sq_lt (w : ℕ → ℕ) (m : ℕ)
    (h : (recipSum w m) ^ 2 - 2 * recipSum w m < recipSq w m) : recipPair w m < recipSum w m := by
  have hid := two_mul_recipPair_eq_sq_sub_recipSq w m
  nlinarith [hid, h]

/-- `(173356/65520)² − 2·(173356/65520) ≤ 7/4`. -/
public theorem ladder_margin_le_seven_quarters :
    (173356 : ℚ) / 65520 ^ 2 - 2 * (173356 / 65520) ≤ 7 / 4 := by
  norm_num

/-- **The ladder's `τ < σ`.** `σ² − 2σ ≤ 7/4 < 9/4 ≤ Σ a_j²`. -/
public theorem ladder_recipPair_lt_recipSum (m : ℕ) (hm : 3 ≤ m) :
    recipPair ladderWeight m < recipSum ladderWeight m := by
  refine recipPair_lt_recipSum_of_sq_lt ladderWeight m ?_
  have hσ1 : 1 ≤ recipSum ladderWeight m := ladder_recipSum_ge_one m (by omega)
  have hσc : recipSum ladderWeight m ≤ 173356 / 65520 := recipSum_ladderWeight_le m
  have hmono := sq_sub_two_mono hσ1 hσc
  have hc7 := ladder_margin_le_seven_quarters
  have hsq := ladder_recipSq_ge m hm
  linarith

/-- **The ladder's two rungs below the top rise strictly**, on the prefix of length `k+2`, for `k ≥ 1`. -/
public theorem ladder_rung_two_below_top_lt (k : ℕ) (hk : 1 ≤ k) :
    esymmSub ladderWeight k (k + 2) < esymmSub ladderWeight (k + 1) (k + 2) := by
  have hw : ∀ j, ladderWeight j ≠ 0 := fun j => ne_of_gt (ladderWeight_pos j)
  have hPnn : (0 : ℚ) ≤ (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) := by positivity
  have hPpos : (0 : ℚ) < (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) := by
    have : (Finset.range (k + 2)).prod ladderWeight ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _; exact hw j
    exact_mod_cast Nat.pos_of_ne_zero this
  have hPne : (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) ≠ 0 := ne_of_gt hPpos
  have hτ : recipPair ladderWeight (k + 2) < recipSum ladderWeight (k + 2) :=
    ladder_recipPair_lt_recipSum (k + 2) (by omega)
  have hcomp2 : ((esymmComp2 ladderWeight (k + 2) : ℕ) : ℚ)
      = recipPair ladderWeight (k + 2) * (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) :=
    esymmComp2_mul_eq ladderWeight hw k
  have hcomp : ((esymmComp ladderWeight (k + 2) : ℕ) : ℚ)
      = recipSum ladderWeight (k + 2) * (((Finset.range (k + 2)).prod ladderWeight : ℕ) : ℚ) :=
    (div_eq_iff hPne).mp (esymmComp_rat_eq ladderWeight hw (k + 2))
  have hlt : ((esymmComp2 ladderWeight (k + 2) : ℕ) : ℚ)
      < ((esymmComp ladderWeight (k + 2) : ℕ) : ℚ) := by
    rw [hcomp2, hcomp]
    exact mul_lt_mul_of_pos_right hτ hPpos
  rw [← esymmComp2_eq ladderWeight k, ← esymmComp_eq_esymmSub ladderWeight (k + 1)]
  exact_mod_cast hlt

/-- **`0 < peakStep ladderWeight k` for every `k ≥ 1`**, widening `ladder_peak_at_top_all`'s `k ≥ 3`. -/
public theorem ladder_peakStep_pos_from_one (k : ℕ) (hk : 1 ≤ k) : 0 < peakStep ladderWeight k := by
  have h := ladder_rung_two_below_top_lt k hk
  simp only [peakStep]
  omega

/-- `peakStep` is positive at `k = 0` too, by direct computation, so the strict result covers every index. -/
public theorem ladder_peakStep_zero_pos : 0 < peakStep ladderWeight 0 := by
  decide

/-- **`0 < peakStep ladderWeight k` for every `k`.** `ladder_peak_at_top_all` gives `k ≥ 3`; this gives all of them. -/
public theorem ladder_peakStep_pos_all (k : ℕ) : 0 < peakStep ladderWeight k := by
  match k with
  | 0 => exact ladder_peakStep_zero_pos
  | (j + 1) => exact ladder_peakStep_pos_from_one (j + 1) (by omega)


/-! **`τ ≤ σ` *is* the rung comparison, and at length `3` it always holds.**

`esymmComp2_mul_eq` gives `e_{m-2} = τ_m · P` and `esymmComp_rat_eq` gives `e_{m-1} = σ_m · P`. Dividing by the positive
product turns the rung comparison into `τ_m ≤ σ_m` — an **equivalence**, not an implication. So the criterion
`σ² − 2σ ≤ Σ a²` of `VON-C-000527` is a *sufficient* condition for the rung comparison, and any threshold stated in `σ`
is a threshold for that sufficient condition rather than for the property itself.

`von-e-245` confirms this matters: at length `5`, `σ = 11/4` admits both `(1,1,2,6,12)` (rising) and `(1,2,2,2,4)` (falling),
so no function of `σ` alone can decide the comparison. What does decide it at length `3` is that every pair product
dominates its two factors. -/

/-- **`τ ≤ σ` iff the two rungs below the top do not fall.** -/
public theorem recipPair_le_recipSum_iff_rung (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (m : ℕ) :
    recipPair w (m + 2) ≤ recipSum w (m + 2) ↔
      esymmSub w m (m + 2) ≤ esymmSub w (m + 1) (m + 2) := by
  have hPpos : (0 : ℚ) < (((Finset.range (m + 2)).prod w : ℕ) : ℚ) := by
    have hne : (Finset.range (m + 2)).prod w ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _; exact hw j
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hPne : (((Finset.range (m + 2)).prod w : ℕ) : ℚ) ≠ 0 := ne_of_gt hPpos
  have hcomp2 : ((esymmComp2 w (m + 2) : ℕ) : ℚ)
      = recipPair w (m + 2) * (((Finset.range (m + 2)).prod w : ℕ) : ℚ) := esymmComp2_mul_eq w hw m
  have hcomp : ((esymmComp w (m + 2) : ℕ) : ℚ)
      = recipSum w (m + 2) * (((Finset.range (m + 2)).prod w : ℕ) : ℚ) :=
    (div_eq_iff hPne).mp (esymmComp_rat_eq w hw (m + 2))
  have key : (recipPair w (m + 2) ≤ recipSum w (m + 2)) ↔
      ((esymmComp2 w (m + 2) : ℕ) : ℚ) ≤ ((esymmComp w (m + 2) : ℕ) : ℚ) := by
    rw [hcomp2, hcomp]
    constructor
    · intro h; exact mul_le_mul_of_nonneg_right h (le_of_lt hPpos)
    · intro h; exact le_of_mul_le_mul_right h hPpos
  rw [key, ← esymmComp2_eq w m, ← esymmComp_eq_esymmSub w (m + 1)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- **The integer core of the length-`3` case: the pair sum dominates the sum.**

`a·b + a·c + b·c ≥ a + b + c` for positive `a, b, c`, because each pair product dominates each of its two factors.

This is the arithmetic behind "no length-`3` family fails `τ ≤ σ`" — `von-e-245` found none among 5,832 — but it is **not
that statement**: converting it needs `esymmSub w 1 3 = w 0 + w 1 + w 2` and `esymmSub w 2 3 = w 0w 1 + w 0w 2 + w 1w 2`,
and those evaluations are not yet in the library. The name says what the lemma proves, not what it is a step towards. -/
public theorem three_weights_pair_sum_ge_sum (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * b + a * c + b * c ≥ a + b + c := by
  nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha),
             Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb),
             Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc),
             Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha))
               (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb))]


/-! **The criterion is exact, not merely sufficient — a correction to two records.**

`VON-C-000527` proved `σ² − 2σ ≤ Σ a² → τ ≤ σ` and called it a sufficient condition. `VON-C-000529` repeated that. Both
understate it. Since `2τ = σ² − Σ a²` exactly, multiplying by `2` and rearranging gives an **equivalence**:

    τ ≤ σ   ⟺   σ² − 2σ ≤ Σ a² .

`von-e-246` found no counterexample to the converse over 1,109,410 families, which is consistent with — and now explained
by — the algebra. The proof below adds the missing direction to the one `-000527` proved; together they characterize the
comparison exactly.

Composing with `recipPair_le_recipSum_iff_rung` gives the rung comparison in closed form:

    e_{m−2} ≤ e_{m−1}   ⟺   σ_m² − 2σ_m ≤ Σ_{j<m} a_j² . -/

/-- **The criterion is an equivalence.** `-000527` proved `←`; this is `→` as well. -/
public theorem recipPair_le_recipSum_iff_sq_le (w : ℕ → ℕ) (m : ℕ) :
    recipPair w m ≤ recipSum w m ↔ (recipSum w m) ^ 2 - 2 * recipSum w m ≤ recipSq w m := by
  have hid := two_mul_recipPair_eq_sq_sub_recipSq w m
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **The rung comparison in closed form**: the two rungs below the top do not fall exactly when
`σ² − 2σ ≤ Σ a²`. Both directions, so this is a characterisation rather than a test. -/
public theorem rung_iff_sq_le (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (m : ℕ) :
    esymmSub w m (m + 2) ≤ esymmSub w (m + 1) (m + 2) ↔
      (recipSum w (m + 2)) ^ 2 - 2 * recipSum w (m + 2) ≤ recipSq w (m + 2) := by
  rw [← recipPair_le_recipSum_iff_rung w hw m]
  exact recipPair_le_recipSum_iff_sq_le w (m + 2)


/-! **The smallest general rung statement: on any positive family of three weights, `e_1 ≤ e_2`.**

Every rung statement in this library before now was about the ladder. This is the first for an arbitrary family, and it is
the smallest instance of the general question: does `r ≤ e_r` rise all the way up? At length `3` the answer is yes, and the
reason is that every pair product dominates each of its two factors.

`recipPair_le_recipSum_iff_rung` reduces it to `τ_3 ≤ σ_3`, i.e. to
`1/(w_0w_1) + 1/(w_0w_2) + 1/(w_1w_2) ≤ 1/w_0 + 1/w_1 + 1/w_2`, which clears denominators to exactly
`three_weights_pair_sum_ge_sum`. -/

/-- **`τ_3 ≤ σ_3` for any positive three-weight family.** -/
public theorem recipPair_three_le_recipSum (w : ℕ → ℕ) (h0 : 0 < w 0) (h1 : 0 < w 1) (h2 : 0 < w 2) :
    recipPair w 3 ≤ recipSum w 3 := by
  have e0 : (0 : ℚ) < (w 0 : ℚ) := by exact_mod_cast h0
  have e1 : (0 : ℚ) < (w 1 : ℚ) := by exact_mod_cast h1
  have e2 : (0 : ℚ) < (w 2 : ℚ) := by exact_mod_cast h2
  have hkey : (w 0 : ℚ) + (w 1 : ℚ) + (w 2 : ℚ)
      ≤ (w 0 : ℚ) * (w 1 : ℚ) + (w 0 : ℚ) * (w 2 : ℚ) + (w 1 : ℚ) * (w 2 : ℚ) := by
    have h := three_weights_pair_sum_ge_sum (w 0) (w 1) (w 2) h0 h1 h2
    have : ((w 0) * (w 1) + (w 0) * (w 2) + (w 1) * (w 2) : ℕ) ≥ (w 0) + (w 1) + (w 2) := h
    exact_mod_cast this
  have hA : recipPair w 3
      = 1 / ((w 0 : ℚ) * (w 1 : ℚ)) + 1 / ((w 0 : ℚ) * (w 2 : ℚ)) + 1 / ((w 1 : ℚ) * (w 2 : ℚ)) := by
    rw [recipPair, recipPair, recipPair]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    field_simp
    ring
  have hB : recipSum w 3 = 1 / (w 0 : ℚ) + 1 / (w 1 : ℚ) + 1 / (w 2 : ℚ) := by
    simp only [recipSum, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hA, hB]
  have n0 : (w 0 : ℚ) ≠ 0 := ne_of_gt e0
  have n1 : (w 1 : ℚ) ≠ 0 := ne_of_gt e1
  have n2 : (w 2 : ℚ) ≠ 0 := ne_of_gt e2
  field_simp
  nlinarith [hkey]

/-- **On any positive family the two rungs below the top of the length-`3` prefix do not fall**: `e_1 ≤ e_2`.

The first rung statement in this library for a family that is not the ladder. `von-e-245` found no failing length-`3`
family among 5,832; this is why.

**The hypothesis is stronger than the statement needs.** `esymmSub w _ 3` reads only `w 0`, `w 1`, `w 2`, but the division
lemmas it routes through (`esymmComp_rat_eq`, `esymmComp2_mul_eq`) require every weight nonzero, because they divide by the
product over `range (m+2)` and state the hypothesis as `∀ j`. Weakening that hypothesis is a separate change to three
existing declarations; recorded as `#837` rather than done here. -/
public theorem esymmSub_one_le_two_of_three (w : ℕ → ℕ) (hw : ∀ j, 0 < w j) :
    esymmSub w 1 3 ≤ esymmSub w 2 3 := by
  have hpos : ∀ j, w j ≠ 0 := fun j => ne_of_gt (hw j)
  exact (recipPair_le_recipSum_iff_rung w hpos 1).mp
    (recipPair_three_le_recipSum w (hw 0) (hw 1) (hw 2))


/-! **A small `esymmSub` API, added because three separate proofs stalled re-deriving it.**

`esymmSub_succ_right` is the Pascal step, but every statement about *consecutive rungs* needs three more things: the
increments of `e_1` and `e_2` under appending a weight, the evaluation `e_1 h = Σ w`, and positivity of `e_1`. Each was
re-derived, badly, inside a different attempt.

The payoff is at the end: `e_1 ≤ e_2` for every prefix of length at least `3` (`VON-C-000533`), which reduces to an
induction once these are in place. -/

/-- `e_1` increments by the new weight. -/
public theorem esymmSub_one_succ (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w 1 (h + 1) = esymmSub w 1 h + w h := by
  have hs := esymmSub_succ_right w 0 h
  simpa [esymmSub_zero] using hs

/-- `e_2` increments by the new weight times `e_1` of the shorter prefix. -/
public theorem esymmSub_two_succ (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w 2 (h + 1) = esymmSub w 2 h + w h * esymmSub w 1 h := by
  have hs := esymmSub_succ_right w 1 h
  simpa using hs

/-- The empty prefix has no rung above `0`. -/
public theorem esymmSub_one_zero (w : ℕ → ℕ) : esymmSub w 1 0 = 0 := by
  simp only [esymmSub, Finset.range_zero]
  simp

/-- `e_1` is the plain sum of the weights. -/
public theorem esymmSub_one_eq_sum (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w 1 h = ∑ i ∈ Finset.range h, w i := by
  induction h with
  | zero => rw [esymmSub_one_zero, Finset.range_zero, Finset.sum_empty]
  | succ n ih => rw [esymmSub_one_succ, ih, Finset.sum_range_succ]

/-- `e_1` is monotone in the prefix length. -/
public theorem esymmSub_one_mono (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w 1 h ≤ esymmSub w 1 (h + 1) := by
  rw [esymmSub_one_succ]
  omega

/-- `e_1 ≥ 1` on any positive family of length at least one. -/
public theorem one_le_esymmSub_one (w : ℕ → ℕ) (h : ℕ) (hh : 1 ≤ h) (hw : ∀ j, 0 < w j) :
    1 ≤ esymmSub w 1 h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  clear hh
  induction k with
  | zero => rw [esymmSub_one_succ, esymmSub_one_zero, Nat.zero_add]; exact hw 0
  | succ n ih => exact le_trans ih (esymmSub_one_mono w (n + 1))

/-- **`e_1 ≤ e_2` for every positive family from length `3` up.**

The base case is `esymmSub_one_le_two_of_three`; the step grows the gap by `w_h·(e_1(h) − 1) ≥ 0`. `von-e-247` measured
that the comparison fails only at length `2`, where no base case exists. -/
public theorem esymmSub_one_le_two_of_three_le (w : ℕ → ℕ) (hw : ∀ j, 0 < w j) :
    ∀ h, 3 ≤ h → esymmSub w 1 h ≤ esymmSub w 2 h := by
  intro h hh
  obtain ⟨k, rfl⟩ : ∃ k, h = 3 + k := ⟨h - 3, by omega⟩
  induction k with
  | zero => simpa using esymmSub_one_le_two_of_three w hw
  | succ n ih =>
    have hgoal : 3 + Nat.succ n = 3 + n + 1 := rfl
    rw [hgoal]
    have h1 : esymmSub w 1 (3 + n + 1) = esymmSub w 1 (3 + n) + w (3 + n) :=
      esymmSub_one_succ w (3 + n)
    have h2 : esymmSub w 2 (3 + n + 1) = esymmSub w 2 (3 + n) + w (3 + n) * esymmSub w 1 (3 + n) :=
      esymmSub_two_succ w (3 + n)
    have hpos : 1 ≤ esymmSub w 1 (3 + n) := one_le_esymmSub_one w (3 + n) (by omega) hw
    have hmono : w (3 + n) ≤ w (3 + n) * esymmSub w 1 (3 + n) := by
      have hm := Nat.mul_le_mul_left (w (3 + n)) hpos
      simpa using hm
    rw [h1, h2]
    exact add_le_add (ih (by omega)) hmono


/-! **The reciprocal duality, by recursion.**

The previous two attempts defined `recipEsymm` from `powersetCard` and stalled on `sum_union`/`sum_image`/`prod_insert` —
the same subset algebra that blocked `esymmSub_one_eq_sum` until it was reproved *by induction on the recursion*
(`VON-C-000534`). This attempt takes that hint: define the object by its Pascal recursion, so the step is definitional.

    recipEsymm w 0 m = 1
    recipEsymm w (j+1) 0 = 0
    recipEsymm w (j+1) (m+1) = recipEsymm w (j+1) m + (1/w_m) · recipEsymm w j m

That is exactly the mirror of `esymmSub_succ_right`, so the duality's induction needs no combinatorics at all. -/

/-- The `j`-th elementary symmetric function of the reciprocal family, by its Pascal recursion.

`termination_by j + m`: both recursive calls decrease it, which makes this well-founded rather than structural — so the
three lemmas below are `simp only [recipEsymm]` rather than `rfl`. -/
@[expose] public noncomputable def recipEsymm (w : ℕ → ℕ) (j m : ℕ) : ℚ :=
  match j, m with
  | 0, _ => 1
  | (_ + 1), 0 => 0
  | (j + 1), (m + 1) =>
      recipEsymm w (j + 1) m + (1 / (w m : ℚ)) * recipEsymm w j m
  termination_by j + m

public theorem recipEsymm_zero (w : ℕ → ℕ) (m : ℕ) : recipEsymm w 0 m = 1 := by
  rw [recipEsymm]

public theorem recipEsymm_succ_zero (w : ℕ → ℕ) (j : ℕ) : recipEsymm w (j + 1) 0 = 0 := by
  rw [recipEsymm]

/-- The Pascal step. -/
public theorem recipEsymm_succ_succ (w : ℕ → ℕ) (j m : ℕ) :
    recipEsymm w (j + 1) (m + 1)
      = recipEsymm w (j + 1) m + (1 / (w m : ℚ)) * recipEsymm w j m := by
  conv_lhs => rw [recipEsymm]

/-- Nothing can be chosen from a shorter prefix. -/
public theorem recipEsymm_eq_zero_of_lt (w : ℕ → ℕ) :
    ∀ (j m : ℕ), m < j → recipEsymm w j m = 0 := by
  intro j
  induction j with
  | zero => intro m h; omega
  | succ k ih =>
    intro m
    induction m with
    | zero => intro _; exact recipEsymm_succ_zero w k
    | succ n ih2 =>
      intro hm
      rw [recipEsymm_succ_succ, ih2 (by omega), ih n (by omega)]
      ring

/-- `recipEsymm` at full index is the product of all reciprocals. -/
public theorem recipEsymm_self (w : ℕ → ℕ) (m : ℕ) :
    recipEsymm w m m = ∏ i ∈ Finset.range m, (1 / (w i : ℚ)) := by
  induction m with
  | zero => rw [recipEsymm_zero, Finset.range_zero, Finset.prod_empty]
  | succ k ih =>
    rw [recipEsymm_succ_succ, recipEsymm_eq_zero_of_lt w (k + 1) k (by omega), ih,
      Finset.prod_range_succ]
    ring


/-! **Newton's inequality at `k = 1` — the first real step into `#815`.**

Newton's inequality for positive reals says the normalised elementary symmetric functions are log-concave:

    (e_k / C(n,k))²  ≥  (e_{k-1} / C(n,k-1)) · (e_{k+1} / C(n,k+1)) .

At `k = 1` with `n = h` weights this reads

    (h − 1) · e_1²  ≥  2h · e_2 .

Two facts make it provable here without any theory of real-rooted polynomials:

* **the identity** `e_1² = Σ w_i² + 2·e_2`, which follows from the two increments in `VON-C-000534`;
* **Cauchy–Schwarz for finsets**, `(Σ w_i)² ≤ h · Σ w_i²`.

Together they give `2h·e_2 = h·e_1² − h·Σ w² ≤ h·e_1² − e_1² = (h−1)·e_1²`.

**This is the classical inequality, not a new one** — Newton 1707, and at `k = 1` it is the non-negativity of the variance.
What is new is that it is now kernel-checked in this library's vocabulary, which is the first instance of the
`VON-C-000519` claim that the general unimodality is Newton's. -/

/-- No rung above `0` exists on the empty prefix. -/
public theorem esymmSub_succ_zero (w : ℕ → ℕ) (r : ℕ) : esymmSub w (r + 1) 0 = 0 := by
  simp only [esymmSub, Finset.range_zero]
  simp

/-- **The identity `e_1² = Σ w_i² + 2·e_2`,** by induction on the prefix using the two increments. -/
public theorem esymmSub_sq_eq (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w 1 h ^ 2 = (∑ i ∈ Finset.range h, (w i) ^ 2) + 2 * esymmSub w 2 h := by
  induction h with
  | zero =>
    rw [esymmSub_one_zero, esymmSub_succ_zero, Finset.range_zero, Finset.sum_empty]
    norm_num
  | succ n ih =>
    have h1 : esymmSub w 1 (n + 1) = esymmSub w 1 n + w n := esymmSub_one_succ w n
    have h2 : esymmSub w 2 (n + 1) = esymmSub w 2 n + w n * esymmSub w 1 n := esymmSub_two_succ w n
    rw [h1, h2, Finset.sum_range_succ]
    nlinarith [ih]

/-- **Newton's inequality at `k = 1`**: `(h − 1)·e_1² ≥ 2h·e_2` for any family of `h` weights. -/
public theorem esymmSub_newton_one (w : ℕ → ℕ) (h : ℕ) :
    2 * h * esymmSub w 2 h ≤ (h - 1) * esymmSub w 1 h ^ 2 := by
  have hid := esymmSub_sq_eq w h
  have hcs : (esymmSub w 1 h) ^ 2 ≤ h * (∑ i ∈ Finset.range h, (w i) ^ 2) := by
    have hsum : esymmSub w 1 h = ∑ i ∈ Finset.range h, w i := esymmSub_one_eq_sum w h
    rw [hsum]
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range h) (f := w)
  -- `2h·e_2 = h·e_1² − h·Σw²`, so it suffices that `h·Σw² ≥ e_1²`.
  set S := ∑ i ∈ Finset.range h, (w i) ^ 2 with hS
  have hkey : 2 * h * esymmSub w 2 h = h * esymmSub w 1 h ^ 2 - h * S := by
    rw [hid]; ring_nf; omega
  have hmono : h * esymmSub w 1 h ^ 2 - h * S ≤ h * esymmSub w 1 h ^ 2 - esymmSub w 1 h ^ 2 := by
    omega
  have hfinal : (h - 1) * esymmSub w 1 h ^ 2 = h * esymmSub w 1 h ^ 2 - esymmSub w 1 h ^ 2 := by
    cases h with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, Nat.succ_mul]; exact (Nat.add_sub_cancel _ _).symm
  rw [hkey, hfinal]
  omega


/-! **Newton at `k = 2` for three weights, and why it is not Cauchy–Schwarz but is still elementary.**

Newton at `(h = 3, k = 2)` reads `(e_2/3)² ≥ (e_1/3)·(e_3/1)`, i.e.

    (ab + bc + ca)²  ≥  3abc(a + b + c) .

It is **not** an `L²` fact like the `k = 1` case (`VON-C-000536`), but it has the same shape one level up: put
`x = ab`, `y = bc`, `z = ca`. Then `x + y + z = e_2`, `xy + yz + zx = abc(a+b+c)`, and the statement becomes
`(x+y+z)² ≥ 3(xy+yz+zx)` — which is exactly Newton at `k = 1` for the three-element family `(x, y, z)`.

**So Newton at `(3, 2)` is Newton at `(3, 1)` applied to the product family.** That is the structural observation worth
having; the inequality below is its explicit form. -/

/-- `e_2` at length `3` in closed form. -/
public theorem esymmSub_two_three (w : ℕ → ℕ) :
    esymmSub w 2 3 = w 0 * w 1 + w 0 * w 2 + w 1 * w 2 := by
  have h0 : esymmSub w 1 0 = 0 := esymmSub_one_zero w
  have h2_1 : esymmSub w 2 1 = 0 := esymmSub_eq_zero_of_lt w (by omega)
  have h2_2 : esymmSub w 2 2 = w 1 * w 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, esymmSub_two_succ, h2_1,
      show esymmSub w 1 1 = w 0 from by
        rw [show (1 : ℕ) = 0 + 1 from rfl, esymmSub_one_succ, h0, Nat.zero_add]]
    ring
  rw [show (3 : ℕ) = 2 + 1 from rfl, esymmSub_two_succ, h2_2,
    show esymmSub w 1 2 = w 0 + w 1 from by
      rw [show (2 : ℕ) = 1 + 1 from rfl, esymmSub_one_succ,
        show esymmSub w 1 1 = w 0 from by
          rw [show (1 : ℕ) = 0 + 1 from rfl, esymmSub_one_succ, h0, Nat.zero_add]]]
  ring

/-- **Newton at `k = 2` for three weights**: `(ab+bc+ca)² ≥ 3abc(a+b+c)`.

Equivalently `x² + y² + z² ≥ xy + yz + zx` at `x = ab`, `y = bc`, `z = ca` — a sum of three squares. -/
public theorem newton_two_three (a b c : ℕ) :
    3 * (a * b * c * (a + b + c)) ≤ (a * b + b * c + c * a) ^ 2 := by
  have key : (3 : ℤ) * ((a : ℤ) * b * c * ((a : ℤ) + b + c))
      ≤ ((a : ℤ) * b + (b : ℤ) * c + (c : ℤ) * a) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) * b - (b : ℤ) * c), sq_nonneg ((b : ℤ) * c - (c : ℤ) * a),
      sq_nonneg ((c : ℤ) * a - (a : ℤ) * b)]
  exact_mod_cast key


/-! **The equality case of Newton at `(h=3, k=2)`: three weights are equal.**

`newton_two_three` (`VON-C-000537`) proved `3abc(a+b+c) ≤ (ab+bc+ca)²`. An inequality's characterisation is incomplete without
its equality case, and here the sum-of-squares form gives it exactly: with `x = ab`, `y = bc`, `z = ca`,

    (ab+bc+ca)² − 3abc(a+b+c)  =  x² + y² + z² − (xy + yz + zx)  =  ½[(x−y)² + (y−z)² + (z−x)²] ,

so equality forces `ab = bc = ca`, i.e. `a = b = c` once the weights are positive. **Equality at the uniform family** is the
classical statement, and it is what makes the inequality sharp rather than merely true. -/

/-- **At `h = 3`, `k = 2`, equality holds exactly at the uniform family.**

Zero weights give equality trivially (both sides vanish), so positivity is hypothesised rather than fought with. -/
public theorem newton_two_three_eq_iff (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a * b + b * c + c * a) ^ 2 = 3 * (a * b * c * (a + b + c)) ↔ a = b ∧ b = c := by
  have hkey : ∀ (x y z : ℤ), (x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)
      = (x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x) := by
    intro x y z; ring
  have hsq : ∀ (x y z : ℤ), 2 * ((x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x))
      = (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
    intro x y z; ring
  constructor
  · intro h
    -- the three difference squares sum to zero, hence each vanishes
    have hdiff : ((a : ℤ) * b - (b : ℤ) * c) ^ 2 + ((b : ℤ) * c - (c : ℤ) * a) ^ 2
        + ((c : ℤ) * a - (a : ℤ) * b) ^ 2 = 0 := by
      have hE : (((a : ℤ) * b + (b : ℤ) * c + (c : ℤ) * a) ^ 2
          = 3 * ((a : ℤ) * b * c * ((a : ℤ) + b + c))) := by exact_mod_cast h
      have := hsq ((a : ℤ) * b) ((b : ℤ) * c) ((c : ℤ) * a)
      have := hkey ((a : ℤ) * b) ((b : ℤ) * c) ((c : ℤ) * a)
      nlinarith [hE, ‹2 * (((a:ℤ)*b) ^ 2 + ((b:ℤ)*c) ^ 2 + ((c:ℤ)*a) ^ 2 - ((a:ℤ)*b*((b:ℤ)*c) + (b:ℤ)*c*((c:ℤ)*a) + (c:ℤ)*a*((a:ℤ)*b)))
        = ((a:ℤ)*b - (b:ℤ)*c) ^ 2 + ((b:ℤ)*c - (c:ℤ)*a) ^ 2 + ((c:ℤ)*a - (a:ℤ)*b) ^ 2›]
    have h1 : ((a : ℤ) * b - (b : ℤ) * c) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((b : ℤ) * c - (c : ℤ) * a), sq_nonneg ((c : ℤ) * a - (a : ℤ) * b)]
    have h2 : ((b : ℤ) * c - (c : ℤ) * a) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((a : ℤ) * b - (b : ℤ) * c), sq_nonneg ((c : ℤ) * a - (a : ℤ) * b)]
    have e1 : (a : ℤ) * b = (b : ℤ) * c := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linarith
    have e2 : (b : ℤ) * c = (c : ℤ) * a := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      linarith
    have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
    have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
    -- `a·b = b·c` and `b·c = c·a`, cancel the positive factors
    have hab : a * b = b * c := by exact_mod_cast e1
    have hbc : b * c = c * a := by exact_mod_cast e2
    have hac : a = c := by
      have h : a * b = c * b := by rw [hab, mul_comm c b]
      exact Nat.mul_right_cancel hb h
    have hba : b = a := by
      have h : c * b = c * a := by rw [mul_comm c b]; exact hbc
      exact Nat.mul_left_cancel hc h
    exact ⟨hba.symm, by rw [hba, hac]⟩
  · intro ⟨hab, hbc⟩
    subst hab; subst hbc; ring


/-! **Newton at `(h=3, k=2)` and its equality case, in the library's own vocabulary.**

`VON-C-000537`/`-000538` stated these for three named naturals `a b c`. Everything the programme actually computes lives in
`esymmSub`, so restating them there is what makes them apply to `ladderWeight` and to any other weight family rather than to
a hand-picked triple. The evaluation lemmas already existed (`esymmSub_one_eq_sum`, `esymmSub_self`, `esymmSub_two_three`);
these are the transport. -/

/-- `e_1` at length `3` in closed form. -/
public theorem esymmSub_one_three (w : ℕ → ℕ) : esymmSub w 1 3 = w 0 + w 1 + w 2 := by
  rw [esymmSub_one_eq_sum]
  simp [Finset.sum_range_succ]

/-- `e_3` at length `3` in closed form. -/
public theorem esymmSub_three_three (w : ℕ → ℕ) : esymmSub w 3 3 = w 0 * w 1 * w 2 := by
  rw [esymmSub_self]
  simp [Finset.prod_range_succ]

/-- **Newton at `k = 2` for an arbitrary weight family at length `3`.**

Any family satisfying the hypotheses of `newton_two_three` — including `ladderWeight` — therefore satisfies Newton's
inequality at `k = 2`. -/
public theorem esymmSub_newton_two_three (w : ℕ → ℕ) :
    3 * (esymmSub w 1 3 * esymmSub w 3 3) ≤ (esymmSub w 2 3) ^ 2 := by
  rw [esymmSub_two_three, esymmSub_one_three, esymmSub_three_three]
  nlinarith [newton_two_three (w 0) (w 1) (w 2)]

/-- **Equality at `k = 2`, length `3`, for an arbitrary positive weight family.** -/
public theorem esymmSub_newton_two_three_eq_iff (w : ℕ → ℕ)
    (h0 : 0 < w 0) (h1 : 0 < w 1) (h2 : 0 < w 2) :
    (esymmSub w 2 3) ^ 2 = 3 * (esymmSub w 1 3 * esymmSub w 3 3) ↔ w 0 = w 1 ∧ w 1 = w 2 := by
  rw [esymmSub_two_three, esymmSub_one_three, esymmSub_three_three]
  constructor
  · intro h
    have := newton_two_three_eq_iff (w 0) (w 1) (w 2) h0 h1 h2 |>.mp (by nlinarith [h])
    exact this
  · intro ⟨e1, e2⟩
    have := newton_two_three_eq_iff (w 0) (w 1) (w 2) h0 h1 h2 |>.mpr ⟨e1, e2⟩
    nlinarith [this]


/-! **The cofactor identity: `e_h` of `h+1` weights is the sum of the full products of the `h`-subsets.**

    esymmSub w h (h+1)  =  Σ_i  Π_{j ≠ i} w j

This is the single lemma `VON-C-000539` identified as the obstacle to Newton at `k = n−1` for every `n`. Its content is a
complement bijection — an `h`-subset of an `(h+1)`-set is the complement of a singleton — but the proof below avoids naming
the bijection: `esymmSub_succ_right` peels `w (n+1)` off the top, each of the `n+1` new cofactors acquires that same
factor, and the leftover term is exactly the full product. -/

/-- **The cofactor identity.** -/
public theorem esymmSub_eq_sum_prod_erase (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w h (h + 1)
      = ∑ i ∈ Finset.range (h + 1), ∏ j ∈ (Finset.range (h + 1)).erase i, w j := by
  induction h with
  | zero => simp [esymmSub_zero, Finset.range_one]
  | succ n ih =>
    have hstep : esymmSub w (n + 1) (n + 1 + 1)
        = (Finset.range (n + 1)).prod w + w (n + 1) * esymmSub w n (n + 1) := by
      rw [esymmSub_succ_right, esymmSub_self]
    rw [hstep, Finset.sum_range_succ]
    -- the term at `i = n+1` erases the top element, leaving the full product
    have hlast : (Finset.range (n + 1 + 1)).erase (n + 1) = Finset.range (n + 1) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    rw [hlast]
    -- every other term acquires the factor `w (n+1)`
    have hmid : ∀ i ∈ Finset.range (n + 1),
        ∏ j ∈ (Finset.range (n + 1 + 1)).erase i, w j
          = w (n + 1) * ∏ j ∈ (Finset.range (n + 1)).erase i, w j := by
      intro i hi
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      have he : (Finset.range (n + 1 + 1)).erase i
          = insert (n + 1) ((Finset.range (n + 1)).erase i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      rw [he, Finset.prod_insert (by simp)]
    rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum, ← ih]
    ring


/-! **`e_2` as a pairwise sum, for general `h`.**

    esymmSub w 2 h  =  Σ_{i < h} Σ_{j < h}  [i < j] · w i · w j

The library had only the length-3 instance (`esymmSub_two_three`, `VON-C-000537`). This is wanted twice over: by `#850`
(`e_r` in closed form) and by Newton at `k = n−1` (`VON-C-000539` §6, `#856`), where the cofactor family needs its `e_2`.

The proof is the same peel as the cofactor identity: `esymmSub_two_succ` adds `w n · e_1` on one side, and on the other the
new index contributes exactly the pairs `(i, n)` for `i < n`, whose total is `w n · e_1` by `esymmSub_one_eq_sum`. -/

/-- **`e_2` is the sum over ordered pairs `i < j`.** -/
public theorem esymmSub_two_eq_pairwise_sum (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w 2 h
      = ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, if i < j then w i * w j else 0 := by
  induction h with
  | zero =>
    rw [esymmSub_eq_zero_of_lt w (by omega), Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [esymmSub_two_succ, ih, Finset.sum_range_succ]
    -- for `i < n` the new column `j = n` contributes exactly `w i * w n`
    have hcol : ∀ i ∈ Finset.range n,
        (∑ j ∈ Finset.range (n + 1), if i < j then w i * w j else 0)
          = (∑ j ∈ Finset.range n, if i < j then w i * w j else 0) + w i * w n := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      rw [Finset.sum_range_succ]
      simp [hi']
    -- the row `i = n` is identically zero
    have hrow : (∑ j ∈ Finset.range (n + 1), if n < j then w n * w j else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      have hlt : ¬ (n < j) := by omega
      rw [if_neg hlt]
    rw [Finset.sum_congr rfl hcol, Finset.sum_add_distrib, hrow, Nat.add_zero,
      esymmSub_one_eq_sum, Finset.mul_sum]
    ring


/-! **The two-deletion complement identity.**

    esymmSub w h (h+2)  =  Σ_{a<b}  Π_{k ∉ {a,b}}  w k

The `h`-subsets of an `(h+2)`-set are the complements of the `2`-subsets. This is the last ingredient of Newton at
`k = n−1` (`VON-C-000539`/`-000540`/`-000541`), and the induction is forced by the pieces already proved:

* `esymmSub_succ_right` peels the top weight: `e_{(n+1)}(n+3) = e_{(n+1)}(n+2) + w(n+2)·e_n(n+2)`;
* the first summand is `esymmSub_eq_sum_prod_erase` at `n+1` — the **one**-deletion identity (`VON-C-000540`);
* the second is `w(n+2)` times this identity at `n`, because every pair `a<b` with `b < n+2` gains the factor `w(n+2)`
  when the index set grows, exactly as in the one-deletion case;
* the pairs with `b = n+2` are precisely the one-deletion terms.

So the two deletion layers compose. -/

/-- **Two-deletion complement identity.** -/
public theorem esymmSub_eq_sum_prod_erase_two (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w h (h + 2)
      = ∑ a ∈ Finset.range (h + 2), ∑ b ∈ Finset.range (h + 2),
          if a < b then ∏ k ∈ ((Finset.range (h + 2)).erase a).erase b, w k else 0 := by
  induction h with
  | zero =>
    rw [esymmSub_zero]
    have h2 : (Finset.range 2 : Finset ℕ) = {0, 1} := by decide
    rw [h2]
    simp
  | succ n ih =>
    have hstep : esymmSub w (n + 1) (n + 1 + 2)
        = esymmSub w (n + 1) (n + 2) + w (n + 2) * esymmSub w n (n + 2) := by
      have h := esymmSub_succ_right w n (n + 2)
      rw [show (n + 2) + 1 = n + 1 + 2 from by omega] at h
      exact h
    have hLHS : esymmSub w (n + 1) (n + 1 + 2)
        = (∑ i ∈ Finset.range (n + 2), ∏ j ∈ (Finset.range (n + 2)).erase i, w j)
          + w (n + 2) * esymmSub w n (n + 2) := by
      rw [hstep]
      congr 1
      simpa using esymmSub_eq_sum_prod_erase w (n + 1)
    rw [hLHS]
    -- everything below acts on the right-hand side only: `sum_range_succ` would otherwise
    -- fire on the left summand, splitting at the wrong index (the `Nat.add` shape trap)
    conv_rhs =>
      rw [show n + 1 + 2 = n + 2 + 1 from by omega]
      rw [Finset.sum_range_succ]
    -- the row `a = n+2` is identically zero: no index exceeds the last one
    have hrowzero : (∑ b ∈ Finset.range (n + 2 + 1),
        if n + 2 < b then ∏ k ∈ ((Finset.range (n + 2 + 1)).erase (n + 2)).erase b, w k else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro b hb
      have hb' : b < n + 2 + 1 := Finset.mem_range.mp hb
      have h : ¬ (n + 2 < b) := by omega
      rw [if_neg h]
    rw [hrowzero, Nat.add_zero]
    -- for `a < n+2` the column `b = n+2` is the one-deletion term; the rest gain `w (n+2)`
    have hinner : ∀ a ∈ Finset.range (n + 2),
        (∑ b ∈ Finset.range (n + 2 + 1),
            if a < b then ∏ k ∈ ((Finset.range (n + 2 + 1)).erase a).erase b, w k else 0)
          = w (n + 2) * (∑ b ∈ Finset.range (n + 2),
              if a < b then ∏ k ∈ ((Finset.range (n + 2)).erase a).erase b, w k else 0)
            + ∏ j ∈ (Finset.range (n + 2)).erase a, w j := by
      intro a ha
      have ha' : a < n + 2 := Finset.mem_range.mp ha
      rw [Finset.sum_range_succ, if_pos ha']
      have htop : ((Finset.range (n + 2 + 1)).erase a).erase (n + 2)
          = (Finset.range (n + 2)).erase a := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [htop, Finset.mul_sum]
      refine congrArg (· + ∏ j ∈ (Finset.range (n + 2)).erase a, w j) ?_
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb' : b < n + 2 := Finset.mem_range.mp hb
      have he : ((Finset.range (n + 2 + 1)).erase a).erase b
          = insert (n + 2) (((Finset.range (n + 2)).erase a).erase b) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      rw [he, Finset.prod_insert (by simp)]
      by_cases h : a < b
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, Nat.mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← ih]
    ring


/-! **The second cofactor identity, with the cofactors inlined.**

    e_h(w) · e_{h+2}(w)  =  Σ_{i<j}  (Π_{k≠i} w k) · (Π_{k≠j} w k)

Both sides are term-wise the same expression. With `X = Π_{k∉{i,j}} w k`:

* the product over the whole range splits as `P = X · w j · w i` (two `Finset.prod_erase` steps, using `i ≠ j`);
* `d_i = X · w j` and `d_j = X · w i`, because each cofactor splits at the *other* index;
* so `d_i · d_j = X²·w i·w j = X · P`.

That is the whole proof. The role of `VON-C-000542`'s two-deletion identity is to expand `e_h(w)` as `Σ_{i<j} X`,
after which `Finset.sum_mul` distributes `P` into every term and the term-wise identity applies.

This is the last missing piece of Newton at `k = n−1` (`VON-C-000539`). -/

/-- **The second cofactor identity.** -/
public theorem esymmSub_mul_eq_sum_cofactor_pair (w : ℕ → ℕ) (h : ℕ) :
    esymmSub w h (h + 2) * esymmSub w (h + 2) (h + 2)
      = ∑ i ∈ Finset.range (h + 2), ∑ j ∈ Finset.range (h + 2),
          if i < j then (∏ k ∈ (Finset.range (h + 2)).erase i, w k)
            * (∏ k ∈ (Finset.range (h + 2)).erase j, w k) else 0 := by
  rw [esymmSub_eq_sum_prod_erase_two, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hi' : i < h + 2 := Finset.mem_range.mp hi
  have hj' : j < h + 2 := Finset.mem_range.mp hj
  rw [esymmSub_self]
  -- `esymmSub_self` produces `Finset.prod … w` while the cofactors are written in binder
  -- notation; `rw` will not match across the eta difference, so convert once here
  rw [show (Finset.range (h + 2)).prod w = ∏ k ∈ Finset.range (h + 2), w k from rfl]
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij]
    have hji : j ≠ i := by omega
    -- split each cofactor at the other index
    have hjmem : j ∈ (Finset.range (h + 2)).erase i := by
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    have himem : i ∈ (Finset.range (h + 2)).erase j := by
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    -- `d_i = X · w j` and `d_j = X · w i`, with the same `X`
    have hdi : (∏ k ∈ (Finset.range (h + 2)).erase i, w k)
        = (∏ k ∈ ((Finset.range (h + 2)).erase i).erase j, w k) * w j :=
      (Finset.prod_erase_mul _ w hjmem).symm
    have hdj : (∏ k ∈ (Finset.range (h + 2)).erase j, w k)
        = (∏ k ∈ ((Finset.range (h + 2)).erase i).erase j, w k) * w i := by
      have h := (Finset.prod_erase_mul ((Finset.range (h + 2)).erase j) w himem).symm
      rwa [Finset.erase_right_comm] at h
    -- and the full product splits the same way
    have hP : (∏ k ∈ Finset.range (h + 2), w k)
        = (∏ k ∈ ((Finset.range (h + 2)).erase i).erase j, w k) * w j * w i := by
      have h1 := (Finset.prod_erase_mul (Finset.range (h + 2)) w (Finset.mem_range.mpr hi')).symm
      rw [h1, hdi]
    rw [hdi, hdj, hP]
    ring
  · rw [if_neg hij, if_neg hij, Nat.zero_mul]


/-! **Newton's inequality at the top index, for every length.**

    (n−1)·e_{n−1}²  ≥  2n·e_{n−2}·e_n        with  n = h+2

This is Newton at `k = n−1`, the last of his inequalities. `VON-C-000539` observed by arithmetic that it is Newton at
`k = 1` for the cofactor family; the four lemmas that make that formal are now all in the library, and this is the
assembly:

* `esymmSub_eq_sum_prod_erase` — `e_1` of the cofactors is `e_{h+1}` of `w`;
* `esymmSub_two_eq_pairwise_sum` — `e_2` of the cofactors is a pairwise sum;
* `esymmSub_mul_eq_sum_cofactor_pair` — that pairwise sum is `e_h·e_{h+2}`;
* `esymmSub_newton_one` — Newton at `k = 1`, applied to the cofactors.

No new mathematics: the composition is the proof. -/

/-- **Newton at `k = n−1`, all lengths.** -/
public theorem esymmSub_newton_pred (w : ℕ → ℕ) (h : ℕ) :
    2 * (h + 2) * (esymmSub w h (h + 2) * esymmSub w (h + 2) (h + 2))
      ≤ (h + 1) * (esymmSub w (h + 1) (h + 2)) ^ 2 := by
  -- the cofactor family: the product of all weights except the `i`-th
  let d : ℕ → ℕ := fun i => ∏ k ∈ (Finset.range (h + 2)).erase i, w k
  have h1 : esymmSub d 1 (h + 2) = esymmSub w (h + 1) (h + 2) := by
    rw [esymmSub_one_eq_sum, ← esymmSub_eq_sum_prod_erase w (h + 1)]
  have h2 : esymmSub d 2 (h + 2)
      = esymmSub w h (h + 2) * esymmSub w (h + 2) (h + 2) := by
    rw [esymmSub_two_eq_pairwise_sum, esymmSub_mul_eq_sum_cofactor_pair]
  have hk := esymmSub_newton_one d (h + 2)
  rw [h1, h2] at hk
  rw [show h + 2 - 1 = h + 1 from by omega] at hk
  exact hk


/-! **The sum-of-squares defect identity for `e_2`.**

    (n−1)·Σ w_i²  =  2·e_2  +  Σ_{i<j} (w_i − w_j)²

This is the identity behind Cauchy–Schwarz for `esymmSub`. It is worth proving separately because it converts an
inequality into an exact statement plus a nonnegative defect — the pattern `VON-C-000527` established as the productive one
(`2τ = σ² − Σa²` turned a sufficient condition into an equivalence).

Everything downstream follows from it:

* `esymmSub_newton_one` becomes "the defect is a sum of squares";
* its equality case is governed by the defect vanishing, which forces all weights to agree;
* the defect itself is a quantitative measure of how far a family is from uniform.

Stated over `ℤ` because `(w i − w j)²` must mean the true squared difference; in `ℕ` the truncated subtraction would make
`(1 − 3)² = 0`. -/

/-- **Sum-of-squares defect identity.** -/
public theorem esymmSub_two_sq_diff_identity (w : ℕ → ℕ) (h : ℕ) :
    ((h : ℤ) - 1) * (∑ i ∈ Finset.range h, ((w i : ℤ)) ^ 2)
      = 2 * (esymmSub w 2 h : ℤ)
        + ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
            if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0 := by
  induction h with
  | zero =>
    rw [esymmSub_eq_zero_of_lt w (by omega)]
    simp
  | succ n ih =>
    -- the three ingredient evaluations at `n+1`
    have hsq : (∑ i ∈ Finset.range (n + 1), ((w i : ℤ)) ^ 2)
        = (∑ i ∈ Finset.range n, ((w i : ℤ)) ^ 2) + ((w n : ℤ)) ^ 2 :=
      Finset.sum_range_succ _ _
    have htwo : esymmSub w 2 (n + 1) = esymmSub w 2 n + w n * esymmSub w 1 n :=
      esymmSub_two_succ w n
    have hone : esymmSub w 1 n = ∑ i ∈ Finset.range n, w i := esymmSub_one_eq_sum w n
    -- the new column of the double sum
    have hsplit : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0)
        = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0)
          + ∑ i ∈ Finset.range n, ((w i : ℤ) - (w n : ℤ)) ^ 2 := by
      rw [Finset.sum_range_succ]
      have hcol : ∀ i ∈ Finset.range n,
          (∑ j ∈ Finset.range (n + 1), if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0)
            = (∑ j ∈ Finset.range n, if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0)
              + ((w i : ℤ) - (w n : ℤ)) ^ 2 := by
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        rw [Finset.sum_range_succ, if_pos hi']
      have hrow : (∑ j ∈ Finset.range (n + 1),
          if n < j then ((w n : ℤ) - (w j : ℤ)) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        have hj' : j < n + 1 := Finset.mem_range.mp hj
        have hlt : ¬ (n < j) := by omega
        rw [if_neg hlt]
      rw [Finset.sum_congr rfl hcol, Finset.sum_add_distrib, hrow, add_zero]
    -- expanding the squared differences in the new column
    have hexp : (∑ i ∈ Finset.range n, ((w i : ℤ) - (w n : ℤ)) ^ 2)
        = (∑ i ∈ Finset.range n, ((w i : ℤ)) ^ 2)
          - 2 * (w n : ℤ) * (∑ i ∈ Finset.range n, (w i : ℤ))
          + (n : ℤ) * ((w n : ℤ)) ^ 2 := by
      have h1 : ∀ i ∈ Finset.range n,
          ((w i : ℤ) - (w n : ℤ)) ^ 2
            = ((w i : ℤ)) ^ 2 - 2 * (w n : ℤ) * (w i : ℤ) + ((w n : ℤ)) ^ 2 := by
        intro i _
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsq, htwo, hone, hsplit, hexp]
    push_cast
    linarith [ih]


/-! **The defect identity for Newton at `k = n−1`.**

    ((h:ℤ)+1)·e_{h+1}(w)²  −  2((h:ℤ)+2)·e_h·e_{h+2}  =  Σ_{i<j} (d_i − d_j)²

with `d_i = Π_{k ∈ (range (h+2)).erase i} w k` the cofactor family. An **equality** that subsumes three statements:

* Newton at `k = n−1` (`esymmSub_newton_pred`) — the right side is a sum of squares;
* its **equality case** — equality iff every cofactor is equal;
* a **quantitative defect**, which `VON-C-000543` could not state.

Algebra: with `S = Σd²`, `E = e_2(d)`, `Q = e_1(d)²`, one has `Q = S + 2E` (`esymmSub_sq_eq`) and
`(h+1)S = 2E + D` (`esymmSub_two_sq_diff_identity`), hence `(h+1)Q = 2(h+2)E + D`.

**Two formalisation traps, both handled explicitly here** (`VON-C-000544` §2):

1. `push_cast` descends into `Finset.prod`, rewriting `↑(Π w)` into `Π ↑w` and destroying the match with `↑(d i)`. So
   cast normalisation is applied only to the *scalar* factors, via `hE`/`hQ`.
2. `esymmSub_sq_eq` produces `Finset.prod s w` while `d i` is written in binder notation; `rw` will not match across the
   eta difference, so `hD` aligns the defect term by `rfl`. -/

/-- **The defect of Newton's inequality at the top index is a sum of squared cofactor differences.** -/
public theorem esymmSub_newton_pred_defect (w : ℕ → ℕ) (h : ℕ) :
    ((h : ℤ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℤ) ^ 2
        - 2 * ((h : ℤ) + 2) * (((esymmSub w h (h + 2)) : ℤ) * ((esymmSub w (h + 2) (h + 2)) : ℤ))
      = ∑ i ∈ Finset.range (h + 2), ∑ j ∈ Finset.range (h + 2),
          if i < j then ((((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)
            - ((((Finset.range (h + 2)).erase j).prod w : ℕ) : ℤ))) ^ 2 else 0 := by
  let d : ℕ → ℕ := fun i => ∏ k ∈ (Finset.range (h + 2)).erase i, w k
  -- the defect term, aligned with `d` (eta difference: `Finset.prod s w` vs `Finset.prod s (fun k => w k)`)
  have hD : (∑ i ∈ Finset.range (h + 2), ∑ j ∈ Finset.range (h + 2),
        if i < j then ((((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)
          - ((((Finset.range (h + 2)).erase j).prod w : ℕ) : ℤ))) ^ 2 else 0)
      = ∑ i ∈ Finset.range (h + 2), ∑ j ∈ Finset.range (h + 2),
          if i < j then ((d i : ℤ) - (d j : ℤ)) ^ 2 else 0 := rfl
  -- the two evaluations of the cofactor family
  have h1 : esymmSub d 1 (h + 2) = esymmSub w (h + 1) (h + 2) := by
    rw [esymmSub_one_eq_sum, ← esymmSub_eq_sum_prod_erase w (h + 1)]
  have h2 : esymmSub d 2 (h + 2)
      = esymmSub w h (h + 2) * esymmSub w (h + 2) (h + 2) := by
    rw [esymmSub_two_eq_pairwise_sum, esymmSub_mul_eq_sum_cofactor_pair]
  -- cast normalisation, confined to the scalar factors
  have hE : (((esymmSub w h (h + 2) * esymmSub w (h + 2) (h + 2) : ℕ) : ℤ))
      = ((esymmSub w h (h + 2)) : ℤ) * ((esymmSub w (h + 2) (h + 2)) : ℤ) := by
    push_cast
    ring
  -- `e_1(d)² = Σd² + 2e_2(d)`, cast to `ℤ`
  have hsqZ : (((esymmSub w (h + 1) (h + 2) : ℕ) : ℤ)) ^ 2
      = (∑ i ∈ Finset.range (h + 2), ((d i : ℤ)) ^ 2)
        + 2 * (((esymmSub w h (h + 2)) : ℤ) * ((esymmSub w (h + 2) (h + 2)) : ℤ)) := by
    have hcast : (((esymmSub d 1 (h + 2)) ^ 2 : ℕ) : ℤ)
        = (((∑ i ∈ Finset.range (h + 2), (d i) ^ 2) + 2 * esymmSub d 2 (h + 2) : ℕ) : ℤ) := by
      exact_mod_cast esymmSub_sq_eq d (h + 2)
    rw [h1, h2] at hcast
    push_cast at hcast
    rw [← hE]
    linarith [hcast]
  rw [hD]
  have hid := esymmSub_two_sq_diff_identity d (h + 2)
  rw [h2] at hid
  rw [show (((h + 2 : ℕ)) : ℤ) - 1 = (h : ℤ) + 1 from by push_cast; ring] at hid
  rw [hE] at hid
  nlinarith [hid, hsqZ]


/-! **The equality case of Newton at `k = n−1`.**

The defect identity (`VON-C-000545`) says

    ((h:ℤ)+1)·e_{h+1}² − 2((h:ℤ)+2)·e_h·e_{h+2}  =  Σ_{i<j} (A_i − A_j)²

with `A_i = Π_{k ∈ (range (h+2)).erase i} w k`. The right side is a sum of squares, so it vanishes exactly when every
`A_i` agrees. That is the equality case, and it is the statement that makes the identity informative rather than merely
strong: Newton at the top index is an equality **precisely** at families whose cofactors are all equal.

Formalisation is two applications of `Finset.sum_eq_zero_iff_of_nonneg` (a sum of nonnegative terms is zero iff each term
is) and then `(a − b)² = 0 → a = b`. -/

/-- **The defect vanishes iff the cofactors agree.** -/
public theorem esymmSub_newton_pred_defect_eq_zero_iff (w : ℕ → ℕ) (h : ℕ) :
    (∑ i ∈ Finset.range (h + 2), ∑ j ∈ Finset.range (h + 2),
        if i < j then (((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)
          - ((((Finset.range (h + 2)).erase j).prod w : ℕ) : ℤ)) ^ 2 else 0) = 0
      ↔ ∀ i ∈ Finset.range (h + 2), ∀ j ∈ Finset.range (h + 2), i < j →
          ((Finset.range (h + 2)).erase i).prod w = ((Finset.range (h + 2)).erase j).prod w := by
  constructor
  · intro hzero i hi j hj hij
    -- each row of the double sum is nonnegative, so each row vanishes
    have hrow : ∀ i ∈ Finset.range (h + 2),
        (∑ j ∈ Finset.range (h + 2), if i < j then
          (((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)
            - ((((Finset.range (h + 2)).erase j).prod w : ℕ) : ℤ)) ^ 2 else 0) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hzero
      intro i _
      refine Finset.sum_nonneg ?_
      intro j _
      split_ifs with _
      · exact sq_nonneg _
      · exact le_refl 0
    have hcellnn : ∀ jj ∈ Finset.range (h + 2), (0 : ℤ) ≤ (if i < jj then
        (((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)
          - ((((Finset.range (h + 2)).erase jj).prod w : ℕ) : ℤ)) ^ 2 else 0) := by
      intro jj _
      split_ifs with _
      · exact sq_nonneg _
      · exact le_refl 0
    have hcell : (if i < j then (((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)
        - ((((Finset.range (h + 2)).erase j).prod w : ℕ) : ℤ)) ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hcellnn).mp (hrow i hi) j hj
    rw [if_pos hij] at hcell
    have hsub : ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)
        - ((((Finset.range (h + 2)).erase j).prod w : ℕ) : ℤ) = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hcell
      exact this
    have := sub_eq_zero.mp hsub
    exact_mod_cast this
  · intro hall
    refine Finset.sum_eq_zero ?_
    intro i hi
    refine Finset.sum_eq_zero ?_
    intro j hj
    by_cases hij : i < j
    · rw [if_pos hij, hall i hi j hj hij]
      ring
    · rw [if_neg hij]


/-! **The equality case of Newton at `k = 1`, for every length.**

`VON-C-000544` proved the defect identity

    ((h:ℤ) − 1)·Σ w_i²  =  2·e_2  +  Σ_{i<j} (w_i − w_j)² ,

and `VON-C-000546` used its cofactor analogue to characterise when Newton at `k = n−1` is sharp. This is the same
characterisation at the **other** elementary end:

> Newton at `k = 1` holds with equality **iff** the family is uniform.

The algebra: `e_1² = Σw² + 2e_2`, so `2h·e_2 = (h−1)·e_1²` rearranges to `2·e_2 = (h−1)·Σw²`, and the defect identity says
`(h−1)·Σw² = 2·e_2 + D`. Hence equality iff `D = 0` iff every `w_i` agrees. No binomial coefficients and no division.

Positivity of `h ≥ 2` is needed for the rearrangement to be an equivalence rather than a one-way implication; the weight
positivity that `VON-C-000546` required is **not** needed here, because the statement is about the weights directly rather
than about vanishing cofactors. -/

/-- **Newton at `k = 1` is sharp exactly at uniform families.** -/
public theorem esymmSub_newton_one_eq_iff (w : ℕ → ℕ) (h : ℕ) (hh : 2 ≤ h) :
    2 * h * esymmSub w 2 h = (h - 1) * (esymmSub w 1 h) ^ 2
      ↔ ∀ i ∈ Finset.range h, ∀ j ∈ Finset.range h, w i = w j := by
  have hcast1 : (((h - 1 : ℕ)) : ℤ) = (h : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h)]
    norm_num
  -- the two ℤ identities at this family
  have hsqZ : ((esymmSub w 1 h : ℕ) : ℤ) ^ 2
      = (∑ i ∈ Finset.range h, ((w i : ℤ)) ^ 2) + 2 * ((esymmSub w 2 h : ℕ) : ℤ) := by
    have hcast : (((esymmSub w 1 h) ^ 2 : ℕ) : ℤ)
        = (((∑ i ∈ Finset.range h, (w i) ^ 2) + 2 * esymmSub w 2 h : ℕ) : ℤ) := by
      exact_mod_cast esymmSub_sq_eq w h
    push_cast at hcast
    linarith [hcast]
  have hdef := esymmSub_two_sq_diff_identity w h
  have hsucc : (((h : ℕ)) : ℤ) - 1 = (h : ℤ) - 1 := by push_cast; ring
  rw [hsucc] at hdef
  -- the defect: nonnegative term by term, so zero iff every term vanishes
  have hDnn : ∀ i ∈ Finset.range h, (0 : ℤ) ≤ ∑ j ∈ Finset.range h,
      if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0 := by
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    split_ifs with _
    · exact sq_nonneg _
    · exact le_refl 0
  constructor
  · -- equality forces the defect to vanish, hence all differences
    intro heq
    have hkey : (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
        if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0) = 0 := by
      have h2 : 2 * ((esymmSub w 2 h : ℕ) : ℤ)
          = ((h : ℤ) - 1) * (∑ i ∈ Finset.range h, ((w i : ℤ)) ^ 2) := by
        have heq' : 2 * (h : ℤ) * ((esymmSub w 2 h : ℕ) : ℤ)
            = ((h : ℤ) - 1) * (((esymmSub w 1 h : ℕ) : ℤ)) ^ 2 := by
          have hcz := congrArg (fun x : ℕ => (x : ℤ)) heq
          push_cast at hcz
          rwa [hcast1] at hcz
        nlinarith [heq', hsqZ]
      linarith [hdef, h2]
    intro i hi j hj
    have hrow : ∀ i ∈ Finset.range h,
        (∑ j ∈ Finset.range h, if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hDnn).mp hkey
    rcases lt_trichotomy i j with hij | hij | hji
    · -- `i < j`: read the cell off the row sum
      have hcellnn : ∀ jj ∈ Finset.range h, (0 : ℤ) ≤
          (if i < jj then ((w i : ℤ) - (w jj : ℤ)) ^ 2 else 0) := by
        intro jj _
        split_ifs with _
        · exact sq_nonneg _
        · exact le_refl 0
      have hcell := (Finset.sum_eq_zero_iff_of_nonneg hcellnn).mp (hrow i hi) j hj
      rw [if_pos hij] at hcell
      have hzero : (w i : ℤ) - (w j : ℤ) = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hcell
      omega
    · rw [hij]
    · -- `j < i`: the same cell, read from the other row
      have hcellnn : ∀ jj ∈ Finset.range h, (0 : ℤ) ≤
          (if j < jj then ((w j : ℤ) - (w jj : ℤ)) ^ 2 else 0) := by
        intro jj _
        split_ifs with _
        · exact sq_nonneg _
        · exact le_refl 0
      have hcell := (Finset.sum_eq_zero_iff_of_nonneg hcellnn).mp (hrow j hj) i hi
      rw [if_pos hji] at hcell
      have hzero : (w j : ℤ) - (w i : ℤ) = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hcell
      omega
  · -- uniform families make the defect vanish, which is exactly equality
    intro hall
    have hkey : (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
        if i < j then ((w i : ℤ) - (w j : ℤ)) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      refine Finset.sum_eq_zero ?_
      intro j hj
      by_cases hij : i < j
      · rw [if_pos hij, hall i hi j hj]
        ring
      · rw [if_neg hij]
    have h2 : 2 * ((esymmSub w 2 h : ℕ) : ℤ)
        = ((h : ℤ) - 1) * (∑ i ∈ Finset.range h, ((w i : ℤ)) ^ 2) := by
      linarith [hdef, hkey]
    have heq' : 2 * (h : ℤ) * ((esymmSub w 2 h : ℕ) : ℤ)
        = ((h : ℤ) - 1) * (((esymmSub w 1 h : ℕ) : ℤ)) ^ 2 := by
      nlinarith [h2, hsqZ]
    have hfin : ((2 * h * esymmSub w 2 h : ℕ) : ℤ)
        = (((h - 1) * (esymmSub w 1 h) ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [hcast1]
      exact heq'
    exact Nat.cast_injective hfin


/-! **The pair-sum identity (the variance identity in pair form).**

    Σ_{i<j} (x_i − x_j)²  =  n·Σ x_i²  −  (Σ x_i)²

This is the classical identity behind Cauchy–Schwarz, and the library did not have it in a form usable for *differences*:
`esymmSub_two_sq_diff_identity` (`VON-C-000544`) states the equivalent

    (n−1)·Σ x_i²  =  2·e_2  +  Σ_{i<j} (x_i − x_j)²

but only for `x : ℕ → ℕ` cast to `ℤ`, so the right-hand side is unavailable when the quantities of interest are themselves
differences. Stated here for an arbitrary `ℕ → ℤ` sequence, which is what the defect formulae need.

**Why it matters.** With this, a ratio built from squared differences can be rewritten as `n·Σx² − (Σx)²`, and the
`(Σx)²` term cancels against the `P²` in a normalised defect — which is how `VON-C-000548`'s closed form
`[n·S2 − S²]/((n−1)·S²)` becomes a *statement* rather than an arithmetic observation. It is also the standard step in every
elementary proof of Cauchy–Schwarz, so having it named is ordinary library stewardship. -/

/-- **Pair-sum identity.** -/
public theorem sum_pair_sq_diff (x : ℕ → ℤ) (h : ℕ) :
    (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, if i < j then (x i - x j) ^ 2 else 0)
      = (h : ℤ) * (∑ i ∈ Finset.range h, (x i) ^ 2) - (∑ i ∈ Finset.range h, x i) ^ 2 := by
  induction h with
  | zero => simp
  | succ n ih =>
    -- the new column of the double sum, and the two new scalar terms
    have hcol : ∀ i ∈ Finset.range n,
        (∑ j ∈ Finset.range (n + 1), if i < j then (x i - x j) ^ 2 else 0)
          = (∑ j ∈ Finset.range n, if i < j then (x i - x j) ^ 2 else 0) + (x i - x n) ^ 2 := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      rw [Finset.sum_range_succ, if_pos hi']
    have hrow : (∑ j ∈ Finset.range (n + 1),
        if n < j then (x n - x j) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      have hlt : ¬ (n < j) := by omega
      rw [if_neg hlt]
    have hsum : (∑ i ∈ Finset.range (n + 1), (x i) ^ 2)
        = (∑ i ∈ Finset.range n, (x i) ^ 2) + (x n) ^ 2 := Finset.sum_range_succ _ _
    have htot : (∑ i ∈ Finset.range (n + 1), x i)
        = (∑ i ∈ Finset.range n, x i) + x n := Finset.sum_range_succ _ _
    -- expand the new column: `Σ_{i<n} (x i − x n)² = S − 2·x n·T + n·(x n)²`
    have hexp : (∑ i ∈ Finset.range n, (x i - x n) ^ 2)
        = (∑ i ∈ Finset.range n, (x i) ^ 2) - 2 * x n * (∑ i ∈ Finset.range n, x i)
          + (n : ℤ) * (x n) ^ 2 := by
      have h1 : ∀ i ∈ Finset.range n,
          (x i - x n) ^ 2 = (x i) ^ 2 - 2 * x n * x i + (x n) ^ 2 := by
        intro i _
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hcol, Finset.sum_add_distrib, hrow,
      add_zero, hsum, htot, hexp]
    push_cast
    linarith [ih]

/-- **Cauchy–Schwarz with its defect.** The gap is exactly the pair sum, term for term. -/
public theorem sq_sum_eq_card_mul_sum_sq_sub_pair (x : ℕ → ℤ) (h : ℕ) :
    (∑ i ∈ Finset.range h, x i) ^ 2
      = (h : ℤ) * (∑ i ∈ Finset.range h, (x i) ^ 2)
        - ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
            if i < j then (x i - x j) ^ 2 else 0 := by
  have := sum_pair_sq_diff x h
  linarith

/-- **The pair sum is nonnegative**, so the defect form yields the inequality. -/
public theorem pair_sq_diff_nonneg (x : ℕ → ℤ) (h : ℕ) :
    (0 : ℤ) ≤ ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
      if i < j then (x i - x j) ^ 2 else 0 := by
  refine Finset.sum_nonneg ?_
  intro i _
  refine Finset.sum_nonneg ?_
  intro j _
  split_ifs with _
  · exact sq_nonneg _
  · exact le_refl 0

/-- **Cauchy–Schwarz for integers**, from the defect form. -/
public theorem sq_sum_le_card_mul_sum_sq_int (x : ℕ → ℤ) (h : ℕ) :
    (∑ i ∈ Finset.range h, x i) ^ 2 ≤ (h : ℤ) * (∑ i ∈ Finset.range h, (x i) ^ 2) := by
  have hd := sq_sum_eq_card_mul_sum_sq_sub_pair x h
  have hn := pair_sq_diff_nonneg x h
  linarith


/-! **The Newton defect is the variance of the cofactors.**

`VON-C-000545` proved

    (h+1)·e_{h+1}² − 2(h+2)·e_h·e_{h+2}  =  Σ_{i<j} (d_i − d_j)² ,      d_i = Π_{k ∈ (range (h+2)).erase i} w k ,

and `VON-C-000551` proved the pair-sum identity `Σ_{i<j}(x_i − x_j)² = n·Σx² − (Σx)²` for `x : ℕ → ℤ`. Composing them
identifies the defect with a **variance form**:

    (h+1)·e_{h+1}² − 2(h+2)·e_h·e_{h+2}  =  (h+2)·Σ d_i²  −  (Σ d_i)² .

That is the shape the reciprocal closed form needs. With `d_i = P·v_i` where `v_i = 1/w_i` and `P = e_n`, the right-hand
side is `P²·[(h+2)·Σv² − (Σv)²]` while the denominator of the relative defect is `(h+1)·(P·Σv)²` — the `P²` cancels, which is
why `VON-C-000548`'s ratio `[n·S2 − S²]/((n−1)·S²)` is a property of the reciprocals alone. **This record states the
variance form without division**, so it is available before the reciprocal layer is built.

It also gives a second reading of `VON-C-000546`'s equality case: Newton at `k = n−1` is sharp exactly when the cofactors
have zero variance. -/

/-- **The defect at `k = n−1` as the variance of the cofactors.** -/
public theorem esymmSub_newton_pred_defect_eq_variance (w : ℕ → ℕ) (h : ℕ) :
    ((h : ℤ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℤ) ^ 2
        - 2 * ((h : ℤ) + 2) * (((esymmSub w h (h + 2)) : ℤ) * ((esymmSub w (h + 2) (h + 2)) : ℤ))
      = ((h : ℤ) + 2)
          * (∑ i ∈ Finset.range (h + 2),
              ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ) ^ 2)
        - (∑ i ∈ Finset.range (h + 2),
            ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)) ^ 2 := by
  rw [esymmSub_newton_pred_defect]
  have hpair := sum_pair_sq_diff
    (fun i => ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℤ)) (h + 2)
  push_cast at hpair ⊢
  linarith [hpair]


/-! **The cofactor is the product divided by the omitted weight, in `ℚ`.**

The entire Newton arc has run in `ℕ` and `ℤ`. Every place the reciprocal form was wanted — `VON-C-000539`'s duality
argument, `-000547`'s measured defect formula, `-000548`'s closed form — the missing step was the same: expressing the cofactor

    d_i = Π_{k ∈ (range n).erase i} w k

as `P / w_i` with `P = Π_k w k`. Over `ℕ` that is not a division but a cancellation; over `ℚ` it is one line, and it is
what the division layer `#840` kept failing to supply.

    prod_erase_cast_rat :  ↑(d_i)  =  ↑P / ↑(w i)        (in ℚ, for `i < n` and `w i ≠ 0`)

**`w i ≠ 0` is not removable.** In `ℚ` division by zero returns zero, so at `w i = 0` the right side is `0` while the left
side is a product of the remaining weights, which need not vanish. The hypothesis is the statement's, not the proof's.

This is the smallest genuinely new capability of the iteration: with it, the `P²`-cancellation in `-000548` becomes algebra
rather than observation, and the reciprocal forms of the defect are statable at all. -/

/-- **The full product splits at one index** (`ℕ` form, so the cast below has something to work with). -/
public theorem prod_range_eq_erase_mul (w : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    (Finset.range n).prod w = ((Finset.range n).erase i).prod w * w i :=
  (Finset.prod_erase_mul (Finset.range n) w (Finset.mem_range.mpr hi)).symm

/-- **The cofactor is `P / w i` over `ℚ`.** -/
public theorem prod_erase_cast_rat (w : ℕ → ℕ) {n i : ℕ} (hi : i < n) (hw : w i ≠ 0) :
    ((((Finset.range n).erase i).prod w : ℕ) : ℚ)
      = (((Finset.range n).prod w : ℕ) : ℚ) / ((w i : ℕ) : ℚ) := by
  have hsplit := prod_range_eq_erase_mul w hi
  have hcast : (((Finset.range n).prod w : ℕ) : ℚ)
      = ((((Finset.range n).erase i).prod w : ℕ) : ℚ) * ((w i : ℕ) : ℚ) := by
    rw [hsplit]
    push_cast
    ring
  have hwQ : ((w i : ℕ) : ℚ) ≠ 0 := by
    simpa using hw
  rw [hcast]
  field_simp


/-- **The defect in reciprocal form, over `ℚ`.**

    defect  =  P²·[ (h+2)·Σ (1/w_i)²  −  (Σ 1/w_i)² ]

This is `VON-C-000548`'s closed form, proved rather than measured: the relative defect of `-000547` is this identity divided
by `(h+1)·(P·Σ1/w)²`, and the `P²` cancels — which is why that ratio depends only on the reciprocals. -/
public theorem esymmSub_newton_pred_defect_rat (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0) :
    ((h : ℚ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) ^ 2
        - 2 * ((h : ℚ) + 2) * (((esymmSub w h (h + 2)) : ℚ) * ((esymmSub w (h + 2) (h + 2)) : ℚ))
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) ^ 2
          * (((h : ℚ) + 2) * (∑ i ∈ Finset.range (h + 2), (1 / ((w i : ℕ) : ℚ)) ^ 2)
              - (∑ i ∈ Finset.range (h + 2), (1 / ((w i : ℕ) : ℚ))) ^ 2) := by
  -- the variance form of `VON-C-000553`, cast to `ℚ`
  have hvar := esymmSub_newton_pred_defect_eq_variance w h
  have hvarQ : ((h : ℚ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) ^ 2
      - 2 * ((h : ℚ) + 2) * (((esymmSub w h (h + 2)) : ℚ) * ((esymmSub w (h + 2) (h + 2)) : ℚ))
      = ((h : ℚ) + 2)
          * (∑ i ∈ Finset.range (h + 2),
              ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℚ) ^ 2)
        - (∑ i ∈ Finset.range (h + 2),
            ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℚ)) ^ 2 := by
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hvar
    push_cast at hcast
    push_cast
    linarith [hcast]
  rw [hvarQ]
  -- each cofactor is `P / w i`
  have hX : ∀ i ∈ Finset.range (h + 2),
      ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℚ)
        = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) / ((w i : ℕ) : ℚ) := by
    intro i hi
    have hwi : w i ≠ 0 := hw i hi
    exact prod_erase_cast_rat w (Finset.mem_range.mp hi) hwi
  have hs2 : (∑ i ∈ Finset.range (h + 2),
        ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℚ) ^ 2)
      = ∑ i ∈ Finset.range (h + 2),
          ((((Finset.range (h + 2)).prod w : ℕ) : ℚ) / ((w i : ℕ) : ℚ)) ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by rw [hX i hi])
  have hs1 : (∑ i ∈ Finset.range (h + 2),
        ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℚ))
      = ∑ i ∈ Finset.range (h + 2),
          ((((Finset.range (h + 2)).prod w : ℕ) : ℚ) / ((w i : ℕ) : ℚ)) :=
    Finset.sum_congr rfl (fun i hi => hX i hi)
  -- pull the common factor `P` out of each sum
  have hs2' : (∑ i ∈ Finset.range (h + 2),
        ((((Finset.range (h + 2)).prod w : ℕ) : ℚ) / ((w i : ℕ) : ℚ)) ^ 2)
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) ^ 2
          * (∑ i ∈ Finset.range (h + 2), (1 / ((w i : ℕ) : ℚ)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hwi : ((w i : ℕ) : ℚ) ≠ 0 := by
      have := hw i hi
      simpa using this
    field_simp
  have hs1' : (∑ i ∈ Finset.range (h + 2),
        ((((Finset.range (h + 2)).prod w : ℕ) : ℚ) / ((w i : ℕ) : ℚ)))
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ)
          * (∑ i ∈ Finset.range (h + 2), (1 / ((w i : ℕ) : ℚ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hwi : ((w i : ℕ) : ℚ) ≠ 0 := by
      have := hw i hi
      simpa using this
    field_simp
  rw [hs2, hs2', hs1, hs1']
  ring


/-! **`e_{n−1}` is the product times the reciprocal sum, and the relative defect has a reciprocal form.**

`VON-C-000554` proved the cofactor identity `d_i = P / w_i` over `ℚ` and used it inside one proof. Extracted, it gives two
statements on their own.

**(a) The top-but-one elementary symmetric function.** `esymmSub_eq_sum_prod_erase` says `e_{h+1}` of `h+2` weights is the sum
of the cofactors. Each cofactor is `P / w_i`. So

    e_{h+1}(w)  =  P · Σ_i (1/w_i) ,      P = e_{h+2}(w) ,

i.e. **the reciprocal sum is `e_{n−1}/e_n`.** `VON-C-000548` recorded `σ_n = Σ_{i<n} 1/w_i` as a *measurement* on the ladder;
this is the general algebraic fact behind it, and it is what makes the reciprocal forms statable at the library's own level
rather than as a numerological observation about one family.

**(b) The relative defect.** Dividing the defect identity by its own scale cancels `P²` term for term, leaving a function of
the reciprocals alone:

    defect / ((h+1)·e_{h+1}²)  =  [ (h+2)·Σ (1/w_i)²  −  (Σ 1/w_i)² ] / [ (h+1)·(Σ 1/w_i)² ]

This is `VON-C-000548`'s closed form, now a theorem. -/

/-- **(a)** `e_{n−1}` is `e_n` times the reciprocal sum, over `ℚ`. -/
public theorem esymmSub_pred_eq_prod_mul_recip_sum (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0) :
    ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ)
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ)
          * (∑ i ∈ Finset.range (h + 2), 1 / ((w i : ℕ) : ℚ)) := by
  -- the cofactor sum, cast to `ℚ`
  have hsum : esymmSub w (h + 1) (h + 2)
      = ∑ i ∈ Finset.range (h + 2), (((Finset.range (h + 2)).erase i).prod w) := by
    simpa using esymmSub_eq_sum_prod_erase w (h + 1)
  have h1 : ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ)
      = ∑ i ∈ Finset.range (h + 2), ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℚ) := by
    rw [hsum]
    push_cast
    ring
  rw [h1]
  -- each cofactor is `P / w i`, and `P / w i = P * (1 / w i)`
  have hX : ∀ i ∈ Finset.range (h + 2),
      ((((Finset.range (h + 2)).erase i).prod w : ℕ) : ℚ)
        = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) * (1 / ((w i : ℕ) : ℚ)) := by
    intro i hi
    have hwi : w i ≠ 0 := hw i hi
    rw [prod_erase_cast_rat w (Finset.mem_range.mp hi) hwi]
    ring
  rw [Finset.sum_congr rfl hX, Finset.mul_sum]

/-- **(b)** The relative defect is a function of the reciprocals alone. -/
public theorem esymmSub_newton_pred_relative_defect_rat (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0)
    (hS : (∑ i ∈ Finset.range (h + 2), 1 / ((w i : ℕ) : ℚ)) ≠ 0) :
    (((h : ℚ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) ^ 2
        - 2 * ((h : ℚ) + 2) * (((esymmSub w h (h + 2)) : ℚ) * ((esymmSub w (h + 2) (h + 2)) : ℚ)))
        / (((h : ℚ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) ^ 2)
      = (((h : ℚ) + 2) * (∑ i ∈ Finset.range (h + 2), (1 / ((w i : ℕ) : ℚ)) ^ 2)
          - (∑ i ∈ Finset.range (h + 2), 1 / ((w i : ℕ) : ℚ)) ^ 2)
        / (((h : ℚ) + 1) * (∑ i ∈ Finset.range (h + 2), 1 / ((w i : ℕ) : ℚ)) ^ 2) := by
  have hP : (((Finset.range (h + 2)).prod w : ℕ) : ℚ) ≠ 0 := by
    have hne : (Finset.range (h + 2)).prod w ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro i hi
      exact hw i hi
    exact Nat.cast_ne_zero.mpr hne
  have hh1 : ((h : ℚ) + 1) ≠ 0 := by positivity
  have hpred := esymmSub_pred_eq_prod_mul_recip_sum w h hw
  have hdef := esymmSub_newton_pred_defect_rat w h hw
  -- substitute the defect first, then the denominator
  rw [hdef, hpred]
  field_simp


/-! **`recipSum` is `e_{n−1}/e_n`: the two arcs meet.**

Two parts of this programme developed separately and met only through numbers:

* the **`τ ≤ σ` criterion** (`VON-C-000527`, `-000530`) works with `recipSum`, `recipSq` and `recipPair` — reciprocal sums of
  the ladder's weights;
* the **Newton/`esymmSub` arc** (`-000536` … `-000555`) works with elementary symmetric functions.

`-000548` recorded `σ_n = Σ_{i<n} 1/w_i` by computing six ladder weights and matching them against the criterion's abstract
`σ`. `-000555` then proved `e_{h+1} = e_{h+2}·Σ(1/w_i)` for every family. Composing the two:

    recipSum w n  =  e_{n−1}(w) / e_n(w)        over ℚ, for nonzero weights

**`recipSum` is not a new object. It is `e_{n−1}/e_n`,** and every lemma in the criterion arc is a statement about that ratio
whether it says so or not. This is `§12`'s composition operator applied to two bridges that were built without reference to
each other; the reciprocal closed form of `-000555` is the first statement that needed both.

The hypothesis is the same as `-000554`'s and for the same reason: at `w_i = 0` the right side's denominator vanishes and the
identification fails. -/

/-- **`recipSum` is the ratio `e_{n−1}/e_n`.** -/
public theorem recipSum_eq_esymmSub_pred_div (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0) :
    recipSum w (h + 2)
      = ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ)
          / ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ) := by
  have hbridge := esymmSub_pred_eq_prod_mul_recip_sum w h hw
  have hself : ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ)
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) := by
    rw [esymmSub_self]
  have hP : (((Finset.range (h + 2)).prod w : ℕ) : ℚ) ≠ 0 := by
    have hne : (Finset.range (h + 2)).prod w ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro i hi
      exact hw i hi
    exact Nat.cast_ne_zero.mpr hne
  have hsum : (((Finset.range (h + 2)).prod w : ℕ) : ℚ)
        * (∑ i ∈ Finset.range (h + 2), 1 / ((w i : ℕ) : ℚ))
      = recipSum w (h + 2) * (((Finset.range (h + 2)).prod w : ℕ) : ℚ) := by
    rw [recipSum]
    ring
  rw [hself, hbridge, hsum]
  field_simp


/-- **The Newton defect in the criterion arc's own objects.** -/
public theorem esymmSub_newton_pred_defect_recipSq (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0) :
    ((h : ℚ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) ^ 2
        - 2 * ((h : ℚ) + 2) * (((esymmSub w h (h + 2)) : ℚ) * ((esymmSub w (h + 2) (h + 2)) : ℚ))
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) ^ 2
          * (((h : ℚ) + 2) * recipSq w (h + 2) - (recipSum w (h + 2)) ^ 2) := by
  rw [esymmSub_newton_pred_defect_rat w h hw]
  simp only [recipSq, recipSum]

/-- **The relative defect in the criterion arc's own objects** — the shape `VON-C-000548` measured on the ladder. -/
public theorem esymmSub_newton_pred_relative_defect_recipSum (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0)
    (hS : recipSum w (h + 2) ≠ 0) :
    (((h : ℚ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) ^ 2
        - 2 * ((h : ℚ) + 2) * (((esymmSub w h (h + 2)) : ℚ) * ((esymmSub w (h + 2) (h + 2)) : ℚ)))
        / (((h : ℚ) + 1) * ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) ^ 2)
      = (((h : ℚ) + 2) * recipSq w (h + 2) - (recipSum w (h + 2)) ^ 2)
        / (((h : ℚ) + 1) * (recipSum w (h + 2)) ^ 2) := by
  simp only [recipSq, recipSum] at hS ⊢
  exact esymmSub_newton_pred_relative_defect_rat w h hw hS


/-! **`ladder_recipSum_ge_one` and `ladder_top_rung_le` are the same theorem.**

Two theorems already in the library, `CodeLevel.lean:5310` and `CodeLevel.lean:5129` respectively:

    ladder_recipSum_ge_one (m) (hm : 1 ≤ m) : 1 ≤ recipSum ladderWeight m

    ladder_top_rung_le (h) (hh : 2 ≤ h) :
        esymmSub ladderWeight h h ≤ esymmSub ladderWeight (h - 1) h .

They were proved in different iterations by different arguments, and neither proof uses the other. One is stated in reciprocal
sums, the other in elementary symmetric functions. **With `VON-C-000556`'s bridge
`recipSum w n = e_{n−1}/e_n` they are the same proposition** — the reciprocal sum reaching `1` *is* the top rung descending —
and neither record could see that while working inside its own vocabulary.

This is the payoff `§12`'s composition operator is supposed to deliver: not a new theorem, but the discovery that two
existing ones were one. -/

/-- The ladder's top elementary symmetric function is positive, so the division is legitimate. -/
public theorem ladder_esymmSub_self_pos (h : ℕ) :
    0 < ((esymmSub ladderWeight (h + 2) (h + 2) : ℕ) : ℚ) := by
  have hnat : 0 < esymmSub ladderWeight (h + 2) (h + 2) := by
    rw [esymmSub_self]
    exact Finset.prod_pos (fun i _ => ladderWeight_pos i)
  exact_mod_cast hnat

/-- **The criterion arc's `ladder_recipSum_ge_one` and the Newton arc's `ladder_top_rung_le` are equivalent.** -/
public theorem ladder_recipSum_ge_one_iff_top_rung_ladder (h : ℕ) :
    1 ≤ recipSum ladderWeight (h + 2)
      ↔ esymmSub ladderWeight (h + 2) (h + 2) ≤ esymmSub ladderWeight (h + 1) (h + 2) := by
  have hb := recipSum_eq_esymmSub_pred_div ladderWeight h
    (fun i _ => ne_of_gt (ladderWeight_pos i))
  have hpos := ladder_esymmSub_self_pos h
  rw [hb, le_div_iff₀ hpos]
  constructor
  · intro hge
    simpa using hge
  · intro hle
    simpa using hle

/-- **The drop condition in reciprocal form.** -/
public theorem one_le_recipSum_iff_esymmSub_self_le_pred (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0) :
    1 ≤ recipSum w (h + 2)
      ↔ esymmSub w (h + 2) (h + 2) ≤ esymmSub w (h + 1) (h + 2) := by
  have hb := recipSum_eq_esymmSub_pred_div w h hw
  have hpos : (0 : ℚ) < ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ) := by
    have hnat : 0 < esymmSub w (h + 2) (h + 2) := by
      rw [esymmSub_self]
      refine Finset.prod_pos ?_
      intro i hi
      have hne := hw i hi
      exact Nat.pos_of_ne_zero hne
    exact_mod_cast hnat
  rw [hb, le_div_iff₀ hpos]
  constructor
  · intro hge
    simpa using hge
  · intro hle
    simpa using hle


/-- **The elementary symmetric function of the ladder layer is Mathlib's `Multiset.esymm`.**

`esymmSub w r h` is `Σ_{S ⊆ range h, |S| = r} Π_{i ∈ S} w i`, defined by hand at `:3202` and used by the bulk of this
library. Mathlib's `Multiset.esymm s r` is `Σ_{T ∈ s.powersetCard r} Π T`. They are the same function:

    esymmSub w r h  =  Multiset.esymm ((Finset.range h).val.map w) r .

Four rewrites and `rfl`: `Multiset.powersetCard_map` moves the map inside the powerset, `Finset.map_val_val_powersetCard`
identifies the multiset of index-sets with the multiset of value-sets, and `Finset.sum`/`s.prod w` unfold to their `Multiset`
forms definitionally. **No induction, no case analysis** — the two definitions were always the same.

This matters for what it makes available: Mathlib's `esymm` API, including Newton's identities
(`Mathlib/RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean`), now applies to `esymmSub`. Anything provable about
`Multiset.esymm` at an arbitrary `CommSemiring` is available here without reproof. -/
public theorem esymmSub_eq_multiset_esymm (w : ℕ → ℕ) (r h : ℕ) :
    esymmSub w r h = Multiset.esymm ((Finset.range h).val.map w) r := by
  rw [esymmSub, Multiset.esymm, Multiset.powersetCard_map]
  rw [Multiset.map_map]
  rw [← Finset.map_val_val_powersetCard (Finset.range h) r]
  rw [Multiset.map_map]
  rfl

/-- **The general reading of the drop criterion fails at its smallest instance.**

`w ≡ 1`, `h = 2`, `k = 0`: the reciprocal sum reaches `1` but `e_0 = 1 < e_1 = 2`, so the two sides disagree. -/
public theorem esymmSub_drop_criterion_interior_counterexample :
    ¬ (esymmSub (fun _ => 1) 0 2 ≥ esymmSub (fun _ => 1) 1 2
        ↔ 1 ≤ recipSum (fun _ => 1) 1) := by
  rw [esymmSub_zero, esymmSub_one_eq_sum, recipSum_succ, recipSum_zero]
  norm_num

/-- **The top rise margin is `e_{h+2}·(σ − τ)`.** -/
public theorem esymmSub_top_rise_eq_esymmSub_mul_gap (w : ℕ → ℕ) (hw : ∀ j, w j ≠ 0) (h : ℕ) :
    ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ) - ((esymmSub w h (h + 2) : ℕ) : ℚ)
      = ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ)
          * (recipSum w (h + 2) - recipPair w (h + 2)) := by
  have hpair : ((esymmSub w h (h + 2) : ℕ) : ℚ)
      = recipPair w (h + 2) * (((Finset.range (h + 2)).prod w : ℕ) : ℚ) := by
    have hp := esymmComp2_mul_eq w hw h
    rwa [esymmComp2_eq] at hp
  have hsum : ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ)
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) * recipSum w (h + 2) := by
    have hs := esymmSub_pred_eq_prod_mul_recip_sum w h (fun i _ => hw i)
    rw [recipSum]
    rw [hs]
  have hself : ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ)
      = (((Finset.range (h + 2)).prod w : ℕ) : ℚ) := by
    rw [esymmSub_self]
  rw [hpair, hsum, hself]
  ring

/-- **A top plateau holds exactly when the reciprocal sum is one.** -/
public theorem recipSum_eq_one_iff_esymmSub_top_plateau (w : ℕ → ℕ) (h : ℕ)
    (hw : ∀ i ∈ Finset.range (h + 2), w i ≠ 0) :
    recipSum w (h + 2) = 1
      ↔ esymmSub w (h + 2) (h + 2) = esymmSub w (h + 1) (h + 2) := by
  have hb := recipSum_eq_esymmSub_pred_div w h hw
  have hpos : (0 : ℚ) < ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ) := by
    have hnat : 0 < esymmSub w (h + 2) (h + 2) := by
      rw [esymmSub_self]
      refine Finset.prod_pos ?_
      intro i hi
      exact Nat.pos_of_ne_zero (hw i hi)
    exact_mod_cast hnat
  have hden : ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos
  constructor
  · intro h1
    have hq : ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ)
        / ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ) = 1 := by
      rw [← hb]; exact h1
    have heq : ((esymmSub w (h + 1) (h + 2) : ℕ) : ℚ)
        = ((esymmSub w (h + 2) (h + 2) : ℕ) : ℚ) := by
      rw [div_eq_one_iff_eq hden] at hq
      exact hq
    exact (Nat.cast_inj.mp heq).symm
  · intro h1
    rw [hb, h1]
    exact div_self (h1 ▸ hden)

/-- **Newton at index `r+1` makes `e_{r+1}/e_{r+2}` antitone in the height.** -/
public theorem esymmSub_ratio_antitone_of_newton (w : ℕ → ℕ) (r h : ℕ)
    (hN : ((esymmSub w (r + 1) h : ℚ)) ^ 2
        ≥ (esymmSub w r h : ℚ) * (esymmSub w (r + 2) h : ℚ))
    (h1 : (0 : ℚ) < (esymmSub w (r + 1) h : ℚ))
    (h2 : (0 : ℚ) < (esymmSub w (r + 2) h : ℚ))
    (h3 : (0 : ℚ) < (esymmSub w (r + 2) (h + 1) : ℚ)) :
    (esymmSub w (r + 1) (h + 1) : ℚ) / (esymmSub w (r + 2) (h + 1) : ℚ)
      ≤ (esymmSub w (r + 1) h : ℚ) / (esymmSub w (r + 2) h : ℚ) := by
  have e0 := esymmSub_succ_right w r h
  have e1 := esymmSub_succ_right w (r + 1) h
  have e0Q : (esymmSub w (r + 1) (h + 1) : ℚ)
      = (esymmSub w (r + 1) h : ℚ) + (w h : ℚ) * (esymmSub w r h : ℚ) := by
    have := congrArg (fun z : ℕ => (z : ℚ)) e0
    push_cast at this
    exact this
  have e1Q : (esymmSub w (r + 2) (h + 1) : ℚ)
      = (esymmSub w (r + 2) h : ℚ) + (w h : ℚ) * (esymmSub w (r + 1) h : ℚ) := by
    have := congrArg (fun z : ℕ => (z : ℚ)) e1
    push_cast at this
    exact this
  -- cross-multiply while the denominators are still `↑e_{r+2}(h+1)` and `↑e_{r+2}(h)`,
  -- which are the terms the positivity hypotheses name; expanding first would destroy the match
  rw [div_le_div_iff₀ h3 h2]
  rw [e0Q, e1Q]
  have hw0 : (0 : ℚ) ≤ (w h : ℚ) := Nat.cast_nonneg _
  nlinarith [hN, h1, h2, hw0]

/-- **The ratio bound, given Newton at every height.** -/
public theorem esymmSub_ratio_le_recipSum_of_newton (w : ℕ → ℕ) (r : ℕ)
    (hN : ∀ h, ((esymmSub w (r + 1) h : ℚ)) ^ 2
        ≥ (esymmSub w r h : ℚ) * (esymmSub w (r + 2) h : ℚ))
    (hp1 : ∀ h, (0 : ℚ) < (esymmSub w (r + 1) h : ℚ))
    (hp2 : ∀ h, (0 : ℚ) < (esymmSub w (r + 2) h : ℚ))
    (hw : ∀ i ∈ Finset.range (r + 2), w i ≠ 0) :
    ∀ h, r + 2 ≤ h →
      (esymmSub w (r + 1) h : ℚ) / (esymmSub w (r + 2) h : ℚ) ≤ recipSum w (r + 2) := by
  intro h hh
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hh
  subst hn
  induction n with
  | zero =>
    -- base: at the prefix the ratio *is* the reciprocal sum (`VON-C-000556`)
    rw [recipSum_eq_esymmSub_pred_div w r hw]
  | succ m ih =>
    -- step: one application of the antitone lemma, then the induction hypothesis
    have step := esymmSub_ratio_antitone_of_newton w r (r + 2 + m)
      (hN (r + 2 + m)) (hp1 (r + 2 + m)) (hp2 (r + 2 + m)) (hp2 (r + 2 + m + 1))
    exact le_trans step (ih (by omega))


/-- **The criterion's one-directionality, given Newton at every height.**

`von-e-251` measured 15,711 interior failures and **0** in the other direction: whenever `e_k ≥ e_{k+1}` holds, the reciprocal
sum reaches `1`. This is that implication, proved from the ratio bound.

    Newton at every height  ⟹  ( e_{r+2}(h) ≤ e_{r+1}(h)  ⟹  1 ≤ Σ_{j≤r+1} 1/w_j )

So `#849` at all heights would explain the entire measurement, not merely the inequality it states. -/
public theorem one_le_recipSum_of_esymmSub_ge (w : ℕ → ℕ) (r h : ℕ) (hh : r + 2 ≤ h)
    (hN : ∀ h', ((esymmSub w (r + 1) h' : ℚ)) ^ 2
        ≥ (esymmSub w r h' : ℚ) * (esymmSub w (r + 2) h' : ℚ))
    (hp1 : ∀ h', (0 : ℚ) < (esymmSub w (r + 1) h' : ℚ))
    (hp2 : ∀ h', (0 : ℚ) < (esymmSub w (r + 2) h' : ℚ))
    (hw : ∀ i ∈ Finset.range (r + 2), w i ≠ 0)
    (hge : esymmSub w (r + 2) h ≤ esymmSub w (r + 1) h) :
    (1 : ℚ) ≤ recipSum w (r + 2) := by
  have hb := esymmSub_ratio_le_recipSum_of_newton w r hN hp1 hp2 hw h hh
  have h1 : (1 : ℚ) ≤ (esymmSub w (r + 1) h : ℚ) / (esymmSub w (r + 2) h : ℚ) := by
    rw [le_div_iff₀ (hp2 h)]
    have hcast : (esymmSub w (r + 2) h : ℚ) ≤ (esymmSub w (r + 1) h : ℚ) := by
      exact_mod_cast hge
    simpa using hcast
  exact le_trans h1 hb

open Polynomial in
/-- **Rolle for polynomials: a critical point lies strictly between two roots.** -/
public theorem exists_derivative_zero_between_roots (f : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (ha : f.eval a = 0) (hb : f.eval b = 0) :
    ∃ c, a < c ∧ c < b ∧ f.derivative.eval c = 0 := by
  have hcont : ContinuousOn (fun x => f.eval x) (Set.Icc a b) :=
    (Polynomial.continuous f).continuousOn
  have heq : f.eval a = f.eval b := by rw [ha, hb]
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_zero hab hcont heq
  refine ⟨c, hc.1, hc.2, ?_⟩
  have hd : HasDerivAt (fun x => f.eval x) (f.derivative.eval c) c := f.hasDerivAt c
  rw [hd.deriv] at hcd
  exact hcd

open Polynomial in
/-- **At a real root, `rootMultiplicity (f') t = rootMultiplicity f t − 1`.** -/
public theorem derivative_rootMultiplicity_of_isRoot_real (p : Polynomial ℝ) {t : ℝ}
    (ht : p.IsRoot t) :
    (derivative p).rootMultiplicity t = p.rootMultiplicity t - 1 := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hpos : 0 < p.rootMultiplicity t := (rootMultiplicity_pos hp).2 ht
    have hnzd : (p.rootMultiplicity t : ℝ) ∈ nonZeroDivisors ℝ := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      exact_mod_cast Nat.pos_iff_ne_zero.mp hpos
    exact derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors ht hnzd

/-- **The discriminant step of Newton at `(4,2)`.** -/
public theorem newton_four_two_disc (a0 a1 a2 a3 : ℚ)
    (h0 : 0 ≤ a0) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 ≤ a3)
    (hA : 3 * a0 * a2 ≤ a1 ^ 2) (hB : 3 * a1 * a3 ≤ a2 ^ 2) :
    0 ≤ 4 * (4 * a1 ^ 2 - 9 * a0 * a2) * (4 * a2 ^ 2 - 9 * a1 * a3)
      - (a1 * a2 + 9 * a0 * a3) ^ 2 := by
  -- the endpoint values
  have hD0 : 0 ≤ -144 * a1 ^ 3 * a3 + 63 * a1 ^ 2 * a2 ^ 2 := by nlinarith [hB, h1, h3]
  have hs2 : 0 ≤ a2 ^ 2 - 3 * a1 * a3 := by linarith
  have hP : 0 ≤ a1 ^ 2 * (a2 ^ 2 - 3 * a1 * a3) * (16 * a2 ^ 2 - (a2 ^ 2 - 3 * a1 * a3)) := by
    have h16 : 0 ≤ 16 * a2 ^ 2 - (a2 ^ 2 - 3 * a1 * a3) := by nlinarith [h1.le, h2, h3]
    exact mul_nonneg (mul_nonneg (sq_nonneg a1) hs2) h16
  have hgap : 0 ≤ a1 ^ 2 - 3 * a0 * a2 := by linarith
  -- the cleared interpolation identity
  have hkey : a1 ^ 2 * a2 * (4 * (4 * a1 ^ 2 - 9 * a0 * a2) * (4 * a2 ^ 2 - 9 * a1 * a3)
        - (a1 * a2 + 9 * a0 * a3) ^ 2)
      = 3 * a0 * (a1 ^ 2 * (a2 ^ 2 - 3 * a1 * a3) * (16 * a2 ^ 2 - (a2 ^ 2 - 3 * a1 * a3)))
        + a2 * (a1 ^ 2 - 3 * a0 * a2) * (-144 * a1 ^ 3 * a3 + 63 * a1 ^ 2 * a2 ^ 2)
        + 27 * a0 * a3 ^ 2 * (a1 ^ 2 - 3 * a0 * a2) * a1 ^ 2 := by
    ring
  -- every term on the right is nonnegative
  have hsum : 0 ≤ 3 * a0 * (a1 ^ 2 * (a2 ^ 2 - 3 * a1 * a3) * (16 * a2 ^ 2 - (a2 ^ 2 - 3 * a1 * a3)))
        + a2 * (a1 ^ 2 - 3 * a0 * a2) * (-144 * a1 ^ 3 * a3 + 63 * a1 ^ 2 * a2 ^ 2)
        + 27 * a0 * a3 ^ 2 * (a1 ^ 2 - 3 * a0 * a2) * a1 ^ 2 := by
    have t1 : 0 ≤ 3 * a0 * (a1 ^ 2 * (a2 ^ 2 - 3 * a1 * a3) * (16 * a2 ^ 2 - (a2 ^ 2 - 3 * a1 * a3))) :=
      mul_nonneg (by linarith : (0 : ℚ) ≤ 3 * a0) hP
    have t2 : 0 ≤ a2 * (a1 ^ 2 - 3 * a0 * a2) * (-144 * a1 ^ 3 * a3 + 63 * a1 ^ 2 * a2 ^ 2) :=
      mul_nonneg (mul_nonneg h2.le hgap) hD0
    have t3 : 0 ≤ 27 * a0 * a3 ^ 2 * (a1 ^ 2 - 3 * a0 * a2) * a1 ^ 2 := by positivity
    linarith
  have hmul : 0 ≤ (4 * (4 * a1 ^ 2 - 9 * a0 * a2) * (4 * a2 ^ 2 - 9 * a1 * a3)
        - (a1 * a2 + 9 * a0 * a3) ^ 2) * (a1 ^ 2 * a2) := by
    rw [mul_comm, hkey]
    exact hsum
  have hpos : (0 : ℚ) < a1 ^ 2 * a2 := by
    have : (0 : ℚ) < a1 ^ 2 := by positivity
    exact mul_pos this h2
  by_contra hneg
  push_neg at hneg
  nlinarith [hmul, hneg, hpos]


/-- **Newton's inequality at `(4,2)`** — the first genuinely interior case.

For `a_0, a_1, a_2, a_3 ≥ 0` and `x ≥ 0`, given the `(3,1)` and `(3,2)` instances `3a_0a_2 ≤ a_1²` and `3a_1a_3 ≤ a_2²`:

    4·(a_2 + x·a_1)²  ≥  9·(a_1 + x·a_0)·(a_3 + x·a_2) .

The step from the discriminant form is the exact identity
`4A·Q = (2Ax − B)² + (4AC − B²)`, so `4A > 0` gives `Q ≥ 0` directly, and `A = 0` forces `B = 0`, leaving `Q = C ≥ 0`. -/
public theorem newton_four_two (a0 a1 a2 a3 x : ℚ)
    (h0 : 0 ≤ a0) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 ≤ a3) (hx : 0 ≤ x)
    (hA : 3 * a0 * a2 ≤ a1 ^ 2) (hB : 3 * a1 * a3 ≤ a2 ^ 2) :
    4 * (a2 + x * a1) ^ 2 ≥ 9 * (a1 + x * a0) * (a3 + x * a2) := by
  have hdisc := newton_four_two_disc a0 a1 a2 a3 h0 h1 h2 h3 hA hB
  have hA0 : 0 ≤ 4 * a1 ^ 2 - 9 * a0 * a2 := by nlinarith [hA]
  have hfac : 4 * (4 * a1 ^ 2 - 9 * a0 * a2)
        * (4 * (a2 + x * a1) ^ 2 - 9 * (a1 + x * a0) * (a3 + x * a2))
      = (2 * (4 * a1 ^ 2 - 9 * a0 * a2) * x - (a1 * a2 + 9 * a0 * a3)) ^ 2
        + (4 * (4 * a1 ^ 2 - 9 * a0 * a2) * (4 * a2 ^ 2 - 9 * a1 * a3)
            - (a1 * a2 + 9 * a0 * a3) ^ 2) := by
    ring
  rcases lt_or_eq_of_le hA0 with hApos | hAzero
  · -- `A > 0`: divide
    have hnonneg : 0 ≤ 4 * (4 * a1 ^ 2 - 9 * a0 * a2)
        * (4 * (a2 + x * a1) ^ 2 - 9 * (a1 + x * a0) * (a3 + x * a2)) := by
      rw [hfac]; nlinarith [hdisc, sq_nonneg (2 * (4 * a1 ^ 2 - 9 * a0 * a2) * x - (a1 * a2 + 9 * a0 * a3))]
    by_contra hlt
    push_neg at hlt
    nlinarith [hnonneg, hlt, hApos]
  · -- `A = 0` forces `B = 0`
    have hB0 : a1 * a2 + 9 * a0 * a3 = 0 := by
      have : (a1 * a2 + 9 * a0 * a3) ^ 2 ≤ 0 := by
        nlinarith [hdisc, hAzero]
      nlinarith [sq_nonneg (a1 * a2 + 9 * a0 * a3), this]
    have hC0 : 0 ≤ 4 * a2 ^ 2 - 9 * a1 * a3 := by nlinarith [hB]
    nlinarith [hB0, hC0, hAzero]

/-- **Pair-difference identity, unordered, over an arbitrary finset.** -/
public theorem sum_sum_sq_sub {α : Type*} (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2)
      = 2 * ((s.card : ℤ) * (∑ i ∈ s, (x i) ^ 2) - (∑ i ∈ s, x i) ^ 2) := by
  -- termwise expansion, then push the subtraction out of the inner sum
  have hpair : ∀ i ∈ s, (∑ j ∈ s, (x i - x j) ^ 2)
      = (∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2)) - ∑ j ∈ s, 2 * ((x i) * (x j)) := by
    intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the three pieces
  have hA : (∑ i ∈ s, ∑ j ∈ s, (x i) ^ 2) = (s.card : ℤ) * (∑ i ∈ s, (x i) ^ 2) := by
    have hinner : ∀ i ∈ s, (∑ j ∈ s, (x i) ^ 2) = (s.card : ℤ) * (x i) ^ 2 := by
      intro i _
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner,
      ← Finset.mul_sum s (fun i => (x i) ^ 2) (s.card : ℤ)]
  have hC : (∑ i ∈ s, ∑ j ∈ s, (x j) ^ 2) = (s.card : ℤ) * (∑ j ∈ s, (x j) ^ 2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ s, (∑ i ∈ s, (x j) ^ 2) = (s.card : ℤ) * (x j) ^ 2 := by
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner,
      ← Finset.mul_sum s (fun j => (x j) ^ 2) (s.card : ℤ)]
  have hB : (∑ i ∈ s, ∑ j ∈ s, (x i) * (x j)) = (∑ i ∈ s, x i) * (∑ j ∈ s, x j) := by
    have hinner : ∀ i ∈ s, (∑ j ∈ s, (x i) * (x j)) = (x i) * (∑ j ∈ s, x j) :=
      fun i _ => (Finset.mul_sum s (fun j => x j) (x i)).symm
    rw [Finset.sum_congr rfl hinner,
      ← Finset.sum_mul s (fun i => x i) (∑ j ∈ s, x j)]
  -- assemble
  have hsplit : (∑ i ∈ s, ∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2))
      = (∑ i ∈ s, ∑ j ∈ s, (x i) ^ 2) + (∑ i ∈ s, ∑ j ∈ s, (x j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have htwice : (∑ i ∈ s, ∑ j ∈ s, 2 * ((x i) * (x j)))
      = 2 * (∑ i ∈ s, ∑ j ∈ s, (x i) * (x j)) := by
    rw [Finset.mul_sum s (fun i => ∑ j ∈ s, (x i) * (x j)) 2]
    exact Finset.sum_congr rfl fun i _ =>
      (Finset.mul_sum s (fun j => (x i) * (x j)) 2).symm
  rw [Finset.sum_congr rfl hpair, Finset.sum_sub_distrib, hsplit, htwice, hA, hC, hB]
  ring

/-- **The pair sum over an erased index, in closed form.** -/
public theorem sum_erase_sum_erase_sq_sub {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ)
    (i : α) (hi : i ∈ s) :
    (∑ j ∈ s.erase i, ∑ k ∈ s.erase i, (x j - x k) ^ 2)
      = 2 * (((s.card : ℤ) - 1) * ((∑ j ∈ s, (x j) ^ 2) - (x i) ^ 2)
              - ((∑ j ∈ s, x j) - x i) ^ 2) := by
  have hcard : ((s.erase i).card : ℤ) = (s.card : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem hi]
    have h1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [sum_sum_sq_sub, hcard,
    Finset.sum_erase_eq_sub (f := fun j => (x j) ^ 2) hi,
    Finset.sum_erase_eq_sub (f := fun j => x j) hi]

/-- **`B_1` in power sums.** The weighted sum `Σ_i (x i)²·T_i`, where `T_i` is the unordered pair sum over `s.erase i`
(`sum_erase_sum_erase_sq_sub` is twice it), equals `−p_1²p_2 + (n−1)p_2² + 2p_1p_3 − n·p_4` — the closed form `VON-C-000582`
verified symbolically and the first of the four targets `#890` needs. -/
public theorem sum_weighted_pair_sq {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, (x i) ^ 2 * (((s.card : ℤ) - 1) * ((∑ j ∈ s, (x j) ^ 2) - (x i) ^ 2)
                            - ((∑ j ∈ s, x j) - x i) ^ 2))
      = - ((∑ j ∈ s, x j) ^ 2 * (∑ j ∈ s, (x j) ^ 2))
        + (((s.card : ℤ) - 1) * (∑ j ∈ s, (x j) ^ 2) ^ 2
            + 2 * (∑ j ∈ s, x j) * (∑ j ∈ s, (x j) ^ 3))
        - (s.card : ℤ) * (∑ j ∈ s, (x j) ^ 4) := by
  have hpt : ∀ i ∈ s, (x i) ^ 2 * (((s.card : ℤ) - 1) * ((∑ j ∈ s, (x j) ^ 2) - (x i) ^ 2)
          - ((∑ j ∈ s, x j) - x i) ^ 2)
        = (((s.card : ℤ) - 1) * (∑ j ∈ s, (x j) ^ 2) * (x i) ^ 2
            - (∑ j ∈ s, x j) ^ 2 * (x i) ^ 2)
          + 2 * (∑ j ∈ s, x j) * (x i) ^ 3
          - (s.card : ℤ) * (x i) ^ 4 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [← Finset.mul_sum s (fun i => (x i) ^ 2) (((s.card : ℤ) - 1) * ∑ j ∈ s, (x j) ^ 2),
    ← Finset.mul_sum s (fun i => (x i) ^ 2) ((∑ j ∈ s, x j) ^ 2),
    ← Finset.mul_sum s (fun i => (x i) ^ 3) (2 * ∑ j ∈ s, x j),
    ← Finset.mul_sum s (fun i => (x i) ^ 4) (s.card : ℤ)]
  ring

/-- **The diagonal term, summed.** -/
public theorem sum_diag_pair_sq {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, (x i) * (x i)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x i) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x i) ^ 2))
      = (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2) * (∑ k ∈ s, (x k) ^ 2)
        + 4 * (∑ k ∈ s, x k) * (∑ k ∈ s, (x k) ^ 3)
        - 2 * (s.card : ℤ) * (∑ k ∈ s, (x k) ^ 4) := by
  have hpt : ∀ i ∈ s, (x i) * (x i)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x i) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x i) ^ 2)
        = (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2) * (x i) ^ 2
          + (4 * (∑ k ∈ s, x k)) * (x i) ^ 3
          - (2 * (s.card : ℤ)) * (x i) ^ 4 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum s (fun i => (x i) ^ 2)
      (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2),
    ← Finset.mul_sum s (fun i => (x i) ^ 3) (4 * ∑ k ∈ s, x k),
    ← Finset.mul_sum s (fun i => (x i) ^ 4) (2 * (s.card : ℤ))]

/-- **The all-pairs sum.** -/
public theorem sum_all_pair_sq {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i) * (x j)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x j) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x j) ^ 2))
      = - (∑ k ∈ s, x k) ^ 4
        + ((s.card : ℤ) + 2) * (∑ k ∈ s, x k) ^ 2 * (∑ k ∈ s, (x k) ^ 2)
        - 2 * (∑ k ∈ s, (x k) ^ 2) ^ 2
        - 2 * ((s.card : ℤ) - 1) * (∑ k ∈ s, x k) * (∑ k ∈ s, (x k) ^ 3) := by
  -- the summand as a polynomial in `x i`, `x j` with constants only in `p₁`, `p₂`
  have hpt : ∀ i ∈ s, ∀ j ∈ s,
      (x i) * (x j)
        * (((s.card : ℤ) - 2) * ((∑ k ∈ s, (x k) ^ 2) - (x i) ^ 2 - (x j) ^ 2)
            - ((∑ k ∈ s, x k) - x i - x j) ^ 2)
      = ((x i) * (((s.card : ℤ) - 2) * (∑ k ∈ s, (x k) ^ 2) - (∑ k ∈ s, x k) ^ 2)) * (x j)
        - ((((s.card : ℤ) - 1) * (x i) ^ 3)) * (x j)
        - ((((s.card : ℤ) - 1) * (x i))) * (x j) ^ 3
        + (2 * (∑ k ∈ s, x k) * (x i) ^ 2) * (x j)
        + (2 * (∑ k ∈ s, x k) * (x i)) * (x j) ^ 2
        - (2 * (x i) ^ 2) * (x j) ^ 2 := by
    intro i _ j _
    ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hpt i hi j hj))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **Double sum over an erased index.** -/
public theorem sum_sum_erase {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, g i j)
      = (∑ i ∈ s, ∑ j ∈ s, g i j) - ∑ i ∈ s, g i i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_erase_eq_sub (f := fun j => g i j) (a := i) hi

/-- **Newton's identity at degree three, in `esymmSub` terms.** -/
public theorem esymmSub_cube_eq (w : ℕ → ℕ) (h : ℕ) :
    (∑ i ∈ Finset.range h, (w i) ^ 3) + 3 * esymmSub w 1 h * esymmSub w 2 h
      = esymmSub w 1 h ^ 3 + 3 * esymmSub w 3 h := by
  induction h with
  | zero =>
    have h2z : esymmSub w 2 0 = 0 := esymmSub_succ_zero w 1
    have h3z : esymmSub w 3 0 = 0 := esymmSub_succ_zero w 2
    rw [Finset.range_zero, Finset.sum_empty, esymmSub_one_zero, h2z, h3z]
    norm_num
  | succ n ih =>
    have h1 : esymmSub w 1 (n + 1) = esymmSub w 1 n + w n := esymmSub_one_succ w n
    have h2 : esymmSub w 2 (n + 1) = esymmSub w 2 n + w n * esymmSub w 1 n := esymmSub_two_succ w n
    have h3 : esymmSub w 3 (n + 1) = esymmSub w 3 n + w n * esymmSub w 2 n :=
      esymmSub_succ_right w 2 n
    rw [h1, h2, h3, Finset.sum_range_succ]
    nlinarith [ih]

/-- **`B₁` is non-negative.** -/
public theorem sum_weighted_pair_sq_nonneg (w : ℕ → ℕ) (h : ℕ) :
    0 ≤ ∑ i ∈ Finset.range h, (w i : ℤ) ^ 2
        * (((h : ℤ) - 1) * ((∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) - (w i : ℤ) ^ 2)
            - ((∑ j ∈ Finset.range h, (w j : ℤ)) - (w i : ℤ)) ^ 2) := by
  -- each `T_i` is half a sum of squares
  have hT : ∀ i ∈ Finset.range h,
      0 ≤ ((h : ℤ) - 1) * ((∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) - (w i : ℤ) ^ 2)
            - ((∑ j ∈ Finset.range h, (w j : ℤ)) - (w i : ℤ)) ^ 2 := by
    intro i hi
    have hcard : (((Finset.range h).card : ℤ) - 1) = (h : ℤ) - 1 := by
      rw [Finset.card_range]
    have h2 := sum_erase_sum_erase_sq_sub (Finset.range h) (fun j => (w j : ℤ)) i hi
    rw [hcard] at h2
    have hnn : 0 ≤ ∑ j ∈ (Finset.range h).erase i,
        ∑ k ∈ (Finset.range h).erase i, ((w j : ℤ) - (w k : ℤ)) ^ 2 := by
      refine Finset.sum_nonneg ?_
      intro j _
      refine Finset.sum_nonneg ?_
      intro k _
      exact sq_nonneg _
    rw [h2] at hnn
    omega
  refine Finset.sum_nonneg ?_
  intro i hi
  exact mul_nonneg (sq_nonneg _) (hT i hi)

/-- **`2·B₂` is non-negative.** Each summand is `(w i)(w j)·U_{ij}` with both weights non-negative and `U_{ij}` half a sum of
squares over the doubly-erased set. -/
public theorem sum_pair_pair_sq_nonneg (w : ℕ → ℕ) (h : ℕ) :
    0 ≤ ∑ i ∈ Finset.range h, ∑ j ∈ (Finset.range h).erase i,
        (w i : ℤ) * (w j : ℤ)
          * (((h : ℤ) - 2) * ((∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 - (w j : ℤ) ^ 2)
              - ((∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) - (w j : ℤ)) ^ 2) := by
  have hU : ∀ i ∈ Finset.range h, ∀ j ∈ (Finset.range h).erase i,
      0 ≤ (((h : ℤ) - 2) * ((∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 - (w j : ℤ) ^ 2)
            - ((∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) - (w j : ℤ)) ^ 2) := by
    intro i hi j hj
    -- `j` lies in the doubly-erased set, and `s.erase i` has `h − 1` elements
    have hmem : j ∈ (Finset.range h).erase i := hj
    have h2 := sum_erase_sum_erase_sq_sub ((Finset.range h).erase i) (fun k => (w k : ℤ)) j hmem
    have hci : i ∈ Finset.range h := hi
    have hcard : ((((Finset.range h).erase i).card : ℤ) - 1) = (h : ℤ) - 2 := by
      have h1 : 1 ≤ h := by
        have hpos : 0 < h := by
          have := Finset.card_pos.mpr ⟨i, hi⟩
          rwa [Finset.card_range] at this
        omega
      rw [Finset.card_erase_of_mem hci, Finset.card_range, Nat.cast_sub h1, Nat.cast_one]
      omega
    have hsq : (∑ k ∈ (Finset.range h).erase i, (w k : ℤ) ^ 2)
        = (∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 :=
      Finset.sum_erase_eq_sub (f := fun k => (w k : ℤ) ^ 2) hci
    have hsum : (∑ k ∈ (Finset.range h).erase i, (w k : ℤ))
        = (∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) :=
      Finset.sum_erase_eq_sub (f := fun k => (w k : ℤ)) hci
    rw [hcard, hsq, hsum] at h2
    have hnn : 0 ≤ ∑ a ∈ ((Finset.range h).erase i).erase j,
        ∑ b ∈ ((Finset.range h).erase i).erase j, ((w a : ℤ) - (w b : ℤ)) ^ 2 := by
      refine Finset.sum_nonneg ?_
      intro a _
      refine Finset.sum_nonneg ?_
      intro b _
      exact sq_nonneg _
    rw [h2] at hnn
    omega
  refine Finset.sum_nonneg ?_
  intro i hi
  refine Finset.sum_nonneg ?_
  intro j hj
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hU i hi j hj)

/-- **The equality chain: `8·D_h` in power sums.** -/
public theorem newton_two_eight_eq (w : ℕ → ℕ) (h : ℕ) :
    8 * (2 * ((h : ℤ) - 2) * (esymmSub w 2 h : ℤ) ^ 2
          - 3 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (esymmSub w 3 h : ℤ))
      = -4 * (esymmSub w 1 h : ℤ) ^ 4
        + 4 * ((h : ℤ) + 1) * (esymmSub w 1 h : ℤ) ^ 2 * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2)
        + 4 * ((h : ℤ) - 2) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2) ^ 2
        - 8 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 3) := by
  have hone : (esymmSub w 1 h : ℤ) = ∑ i ∈ Finset.range h, (w i : ℤ) := by
    rw [esymmSub_one_eq_sum]
    push_cast
    ring
  have h2e2 : 2 * (esymmSub w 2 h : ℤ)
      = (esymmSub w 1 h : ℤ) ^ 2 - (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2) := by
    have := esymmSub_sq_eq w h
    push_cast at this
    linarith
  have h3e3 : 3 * (esymmSub w 3 h : ℤ)
      = (∑ i ∈ Finset.range h, (w i : ℤ) ^ 3) + 3 * (esymmSub w 1 h : ℤ) * (esymmSub w 2 h : ℤ)
        - (esymmSub w 1 h : ℤ) ^ 3 := by
    have := esymmSub_cube_eq w h
    push_cast at this
    linarith
  rw [hone] at h2e2 h3e3 ⊢
  linear_combination
    ((8 * (h : ℤ) - 16) * (esymmSub w 2 h : ℤ)
        + (4 * (∑ i ∈ Finset.range h, (w i : ℤ)) ^ 2
            - 8 * (h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ)) ^ 2
            + 8 * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2)
            - 4 * (h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2))) * h2e2
      + (8 * (∑ i ∈ Finset.range h, (w i : ℤ)) * (1 - (h : ℤ))) * h3e3

/-- **Newton's inequality at `k = 2` for all heights:** `2(h−2)·e₂² ≥ 3(h−1)·e₁·e₃`. -/
public theorem esymmSub_newton_two (w : ℕ → ℕ) (h : ℕ) :
    0 ≤ 8 * (2 * ((h : ℤ) - 2) * (esymmSub w 2 h : ℤ) ^ 2
          - 3 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (esymmSub w 3 h : ℤ)) := by
  -- the two non-negativity facts, in sum form
  have hpos1 := sum_weighted_pair_sq_nonneg w h
  have hpos2 := sum_pair_pair_sq_nonneg w h
  -- the four bridges to power sums
  have hB1 := sum_weighted_pair_sq (Finset.range h) (fun i => (w i : ℤ))
  have hA := sum_all_pair_sq (Finset.range h) (fun i => (w i : ℤ))
  have hD := sum_diag_pair_sq (Finset.range h) (fun i => (w i : ℤ))
  have hbr := sum_sum_erase (Finset.range h)
    (fun i j => (w i : ℤ) * (w j : ℤ)
      * ((((Finset.range h).card : ℤ) - 2)
          * ((∑ k ∈ Finset.range h, (w k : ℤ) ^ 2) - (w i : ℤ) ^ 2 - (w j : ℤ) ^ 2)
          - ((∑ k ∈ Finset.range h, (w k : ℤ)) - (w i : ℤ) - (w j : ℤ)) ^ 2))
  simp only [Finset.card_range] at hB1 hA hD hbr
  -- `2·B₁` in power sums, non-negative
  have hp1 : 0 ≤ - ((∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2))
      + (((h : ℤ) - 1) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
          + 2 * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3))
      - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4) := by
    linarith [hpos1, hB1]
  -- `2·B₂` in power sums, non-negative
  have hp2 : 0 ≤ - (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 4
      + ((h : ℤ) + 3) * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2)
      - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
      - 2 * ((h : ℤ) + 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3)
      + 2 * (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4) := by
    linarith [hpos2, hbr, hA, hD]
  have hone : (esymmSub w 1 h : ℤ) = (∑ j ∈ Finset.range h, (w j : ℤ)) := by
    rw [esymmSub_one_eq_sum]
    push_cast
    ring
  rw [newton_two_eight_eq, hone]
  -- `8·D_h` is `8·P₁ + 4·P₂`, and both are non-negative
  have hcomb :
      -4 * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 4
      + 4 * ((h : ℤ) + 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2)
      + 4 * ((h : ℤ) - 2) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
      - 8 * ((h : ℤ) - 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3)
      = 8 * (- ((∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2))
        + (((h : ℤ) - 1) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2 + 2 * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3))
        - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4))
        + 4 * (- (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 4
        + ((h : ℤ) + 3) * (∑ j ∈ Finset.range h, (w j : ℤ)) ^ 2 * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2)
        - (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 2) ^ 2
        - 2 * ((h : ℤ) + 1) * (∑ j ∈ Finset.range h, (w j : ℤ)) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 3)
        + 2 * (h : ℤ) * (∑ j ∈ Finset.range h, (w j : ℤ) ^ 4)) := by
    ring
  linarith [hp1, hp2, hcomb]

/-- **Newton's inequality at `k = 2`, in the form `#849` states it.** -/
public theorem esymmSub_newton_two' (w : ℕ → ℕ) (h : ℕ) :
    3 * ((h : ℤ) - 1) * (esymmSub w 1 h : ℤ) * (esymmSub w 3 h : ℤ)
      ≤ 2 * ((h : ℤ) - 2) * (esymmSub w 2 h : ℤ) ^ 2 := by
  have := esymmSub_newton_two w h
  linarith

/-- **Double sum over `s \ T`, as an all-pairs sum minus the pairs touching `T`.** -/
public theorem sum_sum_sdiff {α : Type*} [DecidableEq α] (s T : Finset α) (g : α → α → ℤ)
    (hT : T ⊆ s) :
    (∑ i ∈ s, ∑ j ∈ s \ T, g i j)
      = (∑ i ∈ s, ∑ j ∈ s, g i j) - ∑ i ∈ s, ∑ j ∈ T, g i j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := Finset.sum_sdiff (s₁ := T) (s₂ := s) (f := fun j => g i j) hT
  linarith

/-- **The cube identity in bracket form.** -/
public theorem esymmSub_cube_bracket (w : ℕ → ℕ) (h : ℕ) :
    (esymmSub w 1 h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2)
        - (esymmSub w 2 h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ))
        + 3 * (esymmSub w 3 h : ℤ) - (∑ i ∈ Finset.range h, (w i : ℤ) ^ 3) = 0 := by
  have hsq : (esymmSub w 1 h : ℤ) ^ 2
      = (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2) + 2 * (esymmSub w 2 h : ℤ) := by
    have := esymmSub_sq_eq w h
    push_cast at this
    linarith
  have hcube : (∑ i ∈ Finset.range h, (w i : ℤ) ^ 3)
        + 3 * (esymmSub w 1 h : ℤ) * (esymmSub w 2 h : ℤ)
      = (esymmSub w 1 h : ℤ) ^ 3 + 3 * (esymmSub w 3 h : ℤ) := by
    have := esymmSub_cube_eq w h
    push_cast at this
    linarith
  have hone : (esymmSub w 1 h : ℤ) = ∑ i ∈ Finset.range h, (w i : ℤ) := by
    rw [esymmSub_one_eq_sum]
    push_cast
    ring
  nlinarith [sq_nonneg (esymmSub w 1 h : ℤ), hsq, hcube, hone]

/-- **Newton's identity at degree four, in `esymmSub` terms.** -/
public theorem esymmSub_fourth_eq (w : ℕ → ℕ) (h : ℕ) :
    4 * (esymmSub w 4 h : ℤ)
        + (esymmSub w 2 h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 2)
        + (∑ i ∈ Finset.range h, (w i : ℤ) ^ 4)
      = (esymmSub w 3 h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ))
        + (esymmSub w 1 h : ℤ) * (∑ i ∈ Finset.range h, (w i : ℤ) ^ 3) := by
  induction h with
  | zero =>
    have h2z : esymmSub w 2 0 = 0 := esymmSub_succ_zero w 1
    have h3z : esymmSub w 3 0 = 0 := esymmSub_succ_zero w 2
    have h4z : esymmSub w 4 0 = 0 := esymmSub_succ_zero w 3
    simp only [Finset.range_zero, Finset.sum_empty, esymmSub_one_zero, h2z, h3z, h4z]
    norm_num
  | succ n ih =>
    have h1 : esymmSub w 1 (n + 1) = esymmSub w 1 n + w n := esymmSub_one_succ w n
    have h2 : esymmSub w 2 (n + 1) = esymmSub w 2 n + w n * esymmSub w 1 n := esymmSub_two_succ w n
    have h3 : esymmSub w 3 (n + 1) = esymmSub w 3 n + w n * esymmSub w 2 n := esymmSub_succ_right w 2 n
    have h4 : esymmSub w 4 (n + 1) = esymmSub w 4 n + w n * esymmSub w 3 n := esymmSub_succ_right w 3 n
    -- the cube identity in the bracket form the step needs
    have hB : (esymmSub w 1 n : ℤ) * (∑ i ∈ Finset.range n, (w i : ℤ) ^ 2)
          - (esymmSub w 2 n : ℤ) * (∑ i ∈ Finset.range n, (w i : ℤ))
          + 3 * (esymmSub w 3 n : ℤ) - (∑ i ∈ Finset.range n, (w i : ℤ) ^ 3) = 0 :=
      esymmSub_cube_bracket w n
    rw [h1, h2, h3, h4]
    simp only [Finset.sum_range_succ]
    -- the cast sits outside the sum until pushed in; `ring` cannot reconcile the two placements
    push_cast
    linear_combination ih + (w n : ℤ) * hB

/-- **The certificate at `k = 2`, length `3`.** The left side is `D₂` scaled by `2` (`h − 2 = 1`, `h − 1 = 2`); the right side is the
pair-grouping sum, whose weights are the squares of the omitted variables. -/
public theorem newton_two_certificate_three (w : ℕ → ℕ) :
    2 * (esymmSub w 2 3 : ℤ) ^ 2 - 6 * (esymmSub w 1 3 : ℤ) * (esymmSub w 3 3 : ℤ)
      = ((w 0 : ℤ) - (w 1 : ℤ)) ^ 2 * (w 2 : ℤ) ^ 2
        + ((w 0 : ℤ) - (w 2 : ℤ)) ^ 2 * (w 1 : ℤ) ^ 2
        + ((w 1 : ℤ) - (w 2 : ℤ)) ^ 2 * (w 0 : ℤ) ^ 2 := by
  rw [esymmSub_two_three, esymmSub_one_three, esymmSub_three_three]
  push_cast
  ring

/-- **The `e = 0` singleton lemma.** Summing the `b`-th elementary symmetric function over the complement of each singleton counts
every `b`-subset once for each index it omits. -/
public theorem sum_erase_esymmSub (w : ℕ → ℕ) (b h : ℕ) :
    (∑ a ∈ Finset.range h,
        ∑ T ∈ Finset.powersetCard b ((Finset.range h).erase a), T.prod w)
      = (h - b) * esymmSub w b h := by
  rw [esymmSub]
  -- the `b`-subsets of `s.erase a` are exactly the `b`-subsets of `s` that omit `a`
  have hset : ∀ a ∈ Finset.range h,
      Finset.powersetCard b ((Finset.range h).erase a)
        = (Finset.powersetCard b (Finset.range h)).filter (fun T => a ∉ T) := by
    intro a _
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hTsub, hcard⟩
      refine ⟨⟨fun x hx => (Finset.mem_erase.mp (hTsub hx)).2, hcard⟩, ?_⟩
      intro hmem
      exact (Finset.mem_erase.mp (hTsub hmem)).1 rfl
    · rintro ⟨⟨hTsub, hcard⟩, hnot⟩
      exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hx), hTsub hx⟩, hcard⟩
  have hstep : ∀ a ∈ Finset.range h,
      (∑ T ∈ Finset.powersetCard b ((Finset.range h).erase a), T.prod w)
        = ∑ T ∈ Finset.powersetCard b (Finset.range h), if a ∈ T then 0 else T.prod w := by
    intro a ha
    rw [hset a ha, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro T _
    by_cases hmem : a ∈ T <;> simp [hmem]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  -- for a fixed `T`, exactly `h − card T` indices omit it
  have hinner : ∀ T ∈ Finset.powersetCard b (Finset.range h),
      (∑ a ∈ Finset.range h, if a ∈ T then 0 else T.prod w)
        = (h - b) * T.prod w := by
    intro T hT
    have hcard : T.card = b := (Finset.mem_powersetCard.mp hT).2
    have hsub : T ⊆ Finset.range h := (Finset.mem_powersetCard.mp hT).1
    have hsplit : (∑ a ∈ Finset.range h, if a ∈ T then 0 else T.prod w)
        = ∑ _a ∈ (Finset.range h).filter (fun a => a ∉ T), T.prod w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro a _
      by_cases hmem : a ∈ T <;> simp [hmem]
    have hcard' : ((Finset.range h).filter (fun a => a ∉ T)).card = h - b := by
      have hfil : (Finset.range h).filter (fun a => a ∉ T) = Finset.range h \ T := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_sdiff]
      rw [hfil, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard]
    rw [hsplit, Finset.sum_const, hcard', nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- **The monomial symmetric function with `i` squares and `b` singles** over a finset of weights. -/
public noncomputable def mShape (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) : ℕ :=
  ∑ A ∈ s.powersetCard i, (A.prod fun x => w x ^ 2) * (∑ B ∈ (s \ A).powersetCard b, B.prod w)

/-- **Squares only, no singles.** -/
public theorem mShape_zero_right (w : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) :
    mShape w s i 0 = ∑ A ∈ s.powersetCard i, A.prod fun x => w x ^ 2 := by
  unfold mShape
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, mul_one]

/-- **`mShape` at `i = 0` is the elementary symmetric function.** This is the bridge that keeps the new definition inside the library's
existing vocabulary rather than beside it. -/
public theorem mShape_zero_eq_esymmSub (w : ℕ → ℕ) (b h : ℕ) :
    mShape w (Finset.range h) 0 b = esymmSub w b h := by
  unfold mShape esymmSub
  rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul, Finset.sdiff_empty]

/-- **The guard transformation.** An `i`-subset of `s.erase a` is an `i`-subset of `s` omitting `a`, so summing over the former is
summing over the latter with a guard. -/
public theorem sum_powersetCard_erase {M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (i : ℕ) (a : ℕ) (f : Finset ℕ → M) :
    (∑ T ∈ (s.erase a).powersetCard i, f T)
      = ∑ T ∈ s.powersetCard i, if a ∈ T then 0 else f T := by
  have hset : (s.erase a).powersetCard i = (s.powersetCard i).filter (fun T => a ∉ T) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hTsub, hcard⟩
      refine ⟨⟨fun x hx => (Finset.mem_erase.mp (hTsub hx)).2, hcard⟩, ?_⟩
      intro hmem
      exact (Finset.mem_erase.mp (hTsub hmem)).1 rfl
    · rintro ⟨⟨hTsub, hcard⟩, hnot⟩
      exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hx), hTsub hx⟩, hcard⟩
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro T _
  by_cases h : a ∈ T <;> simp [h]

/-- **The `insert` bijection, at fixed `a`.** For `a ∈ s`, summing `f` over the `i`-subsets of `s` that omit `a` equals summing
`f ∘ erase a` over the `(i+1)`-subsets of `s` that contain `a`. -/
public theorem sum_powersetCard_insert {M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (i a : ℕ) (ha : a ∈ s) (f : Finset ℕ → M) :
    (∑ T ∈ (s.powersetCard i).filter (fun T => a ∉ T), f T)
      = ∑ U ∈ (s.powersetCard (i + 1)).filter (fun U => a ∈ U), f (U.erase a) := by
  refine Finset.sum_nbij' (fun T => insert a T) (fun U => U.erase a) ?_ ?_ ?_ ?_ ?_
  · -- `insert a T` lands in the target
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hTsub, hTcard⟩, hnot⟩ := hT
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self a T⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hTsub hx
    · rw [Finset.card_insert_of_notMem hnot, hTcard]
  · -- `U.erase a` lands back in the source
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
    obtain ⟨⟨hUsub, hUcard⟩, hain⟩ := hU
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · intro x hx
      exact hUsub (Finset.mem_of_mem_erase hx)
    · rw [Finset.card_erase_of_mem hain, hUcard]
      have : 0 < i + 1 := Nat.succ_pos i
      omega
  · -- `erase` then `insert` is the identity on the source
    intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.erase_insert hT.2
  · -- `insert` then `erase` is the identity on the target
    intro U hU
    simp only [Finset.mem_filter] at hU
    exact Finset.insert_erase hU.2
  · -- the summands agree
    intro T hT
    simp only [Finset.mem_filter] at hT
    rw [Finset.erase_insert hT.2]

/-- **The assembled reindexing.** Swapping a sum over `a` then `i`-subsets omitting `a` for a sum over `(i+1)`-subsets then their
elements. -/
public theorem sum_erase_reindex {M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (i : ℕ) (f : ℕ → Finset ℕ → M) :
    (∑ a ∈ s, ∑ T ∈ (s.erase a).powersetCard i, f a T)
      = ∑ U ∈ s.powersetCard (i + 1), ∑ a ∈ U, f a (U.erase a) := by
  calc (∑ a ∈ s, ∑ T ∈ (s.erase a).powersetCard i, f a T)
      = ∑ a ∈ s, ∑ T ∈ s.powersetCard i, if a ∈ T then 0 else f a T := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact sum_powersetCard_erase s i a (f a)
    _ = ∑ a ∈ s, ∑ T ∈ (s.powersetCard i).filter (fun T => a ∉ T), f a T := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro T _
        by_cases h : a ∈ T <;> simp [h]
    _ = ∑ a ∈ s, ∑ U ∈ (s.powersetCard (i + 1)).filter (fun U => a ∈ U), f a (U.erase a) := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        exact sum_powersetCard_insert s i a ha (f a)
    _ = ∑ a ∈ s, ∑ U ∈ s.powersetCard (i + 1), if a ∈ U then f a (U.erase a) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Finset.sum_filter]
    _ = ∑ U ∈ s.powersetCard (i + 1), ∑ a ∈ s, if a ∈ U then f a (U.erase a) else 0 :=
        Finset.sum_comm
    _ = ∑ U ∈ s.powersetCard (i + 1), ∑ a ∈ U, f a (U.erase a) := by
        refine Finset.sum_congr rfl ?_
        intro U hU
        have hsub : s.filter (fun a => a ∈ U) = U := by
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_powersetCard.mp hU).1 h, h⟩⟩
        rw [← Finset.sum_filter, hsub]

/-- **Step 1.** Erasing `a` from the base and then removing `A` is removing `A` and then erasing `a`.

**No `a ∉ A` hypothesis**: `simp` shows both sides are `x ≠ a ∧ x ∈ s ∧ x ∉ A`, so the hypothesis is not needed and stating it would be
sufficient where necessary is not required. -/
public theorem erase_sdiff_eq_sdiff_erase (s A : Finset ℕ) (a : ℕ) :
    (s.erase a) \ A = (s \ A).erase a := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  tauto

/-- **Step 2.** Removing `A.erase a` from `s` leaves `s \ A` together with `a`, when `a ∈ A ⊆ s`. -/
public theorem sdiff_erase_eq_insert_sdiff (s A : Finset ℕ) (a : ℕ)
    (hasub : A ⊆ s) (haA : a ∈ A) :
    s \ (A.erase a) = insert a (s \ A) := by
  have has : a ∈ s := hasub haA
  ext x
  by_cases h : x = a
  · subst h
    simp [has]
  · simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, h]

/-- **Step 3.** A subset of `insert a (s\A)` that omits `a` is a subset of `s\A`. -/
public theorem subset_sdiff_of_subset_insert (s A B : Finset ℕ) (a : ℕ)
    (hsub : B ⊆ insert a (s \ A)) (hna : a ∉ B) :
    B ⊆ s \ A := by
  intro x hx
  rcases Finset.mem_insert.mp (hsub hx) with rfl | hmem
  · exact absurd hx hna
  · exact hmem

/-- **Step 4.** The square product of `A.erase a` times `w a ^ 2` is the square product of `A`. -/
public theorem prod_erase_sq_mul (w : ℕ → ℕ) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    (A.erase a).prod (fun x => w x ^ 2) * w a ^ 2 = A.prod (fun x => w x ^ 2) := by
  conv_rhs => rw [← Finset.insert_erase ha]
  rw [Finset.prod_insert (by simp), mul_comm]

/-- **Step 5b.** Summing over the `b`-subsets of `insert a T` with terms containing `a` zeroed is summing over the `b`-subsets of `T`,
when `a ∉ T`. -/
public theorem sum_powersetCard_insert_zero {M : Type*} [AddCommMonoid M]
    (T : Finset ℕ) (b a : ℕ) (haT : a ∉ T) (g : Finset ℕ → M) :
    (∑ B ∈ (insert a T).powersetCard b, if a ∈ B then 0 else g B)
      = ∑ B ∈ T.powersetCard b, g B := by
  have hsub : T.powersetCard b ⊆ (insert a T).powersetCard b := by
    intro B hB
    obtain ⟨hbsub, hbcard⟩ := Finset.mem_powersetCard.mp hB
    exact Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_insert_of_mem (hbsub hx), hbcard⟩
  have hzero : ∀ B ∈ (insert a T).powersetCard b, B ∉ T.powersetCard b →
      (if a ∈ B then 0 else g B) = 0 := by
    intro B hB hBnot
    obtain ⟨hbsub, hbcard⟩ := Finset.mem_powersetCard.mp hB
    have hain : a ∈ B := by
      by_contra h
      exact hBnot (Finset.mem_powersetCard.mpr ⟨fun x hx => by
        rcases Finset.mem_insert.mp (hbsub hx) with rfl | hmem
        · exact absurd hx h
        · exact hmem, hbcard⟩)
    simp [hain]
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl ?_
  intro B hB
  have hnot : a ∉ B := fun h => haT ((Finset.mem_powersetCard.mp hB).1 h)
  simp [hnot]

/-- **`-000609` lemma 1.** Weighted monomial with `i` squares and `b` singles: summing `w a²` times the monomial of `s.erase a` over `a`
counts each `(i+1)`-subset of squares once per element. -/
public theorem mShape_sq_sum_erase (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ s, w a ^ 2 * mShape w (s.erase a) i b) = (i + 1) * mShape w s (i + 1) b := by
  -- (1)–(2): unfold and reduce the inner `B`-sum to a guarded sum over `s \ A`
  have hL : ∀ a : ℕ, w a ^ 2 * mShape w (s.erase a) i b
      = ∑ A ∈ (s.erase a).powersetCard i, (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w := by
    intro a
    have hdef : mShape w (s.erase a) i b
        = ∑ A ∈ (s.erase a).powersetCard i,
            (A.prod (fun x => w x ^ 2)) * ∑ B ∈ ((s.erase a) \ A).powersetCard b, B.prod w := rfl
    rw [hdef, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [erase_sdiff_eq_sdiff_erase, sum_powersetCard_erase]
    ring
  -- (6) the target shape
  have hR : mShape w s (i + 1) b
      = ∑ U ∈ s.powersetCard (i + 1),
          (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := rfl
  calc (∑ a ∈ s, w a ^ 2 * mShape w (s.erase a) i b)
      = ∑ a ∈ s, ∑ A ∈ (s.erase a).powersetCard i, (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact hL a
    _ = ∑ U ∈ s.powersetCard (i + 1), ∑ a ∈ U,
          ((U.erase a).prod (fun x => w x ^ 2)) * w a ^ 2
            * ∑ B ∈ (s \ (U.erase a)).powersetCard b, if a ∈ B then 0 else B.prod w :=
        sum_erase_reindex s i (fun a A => (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w)
    _ = ∑ U ∈ s.powersetCard (i + 1),
          (i + 1) * ((U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w) := by
        refine Finset.sum_congr rfl ?_
        intro U hU
        obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
        -- (4)–(5): the summand is independent of `a`
        have hconst : ∀ a ∈ U, ((U.erase a).prod (fun x => w x ^ 2)) * w a ^ 2
            * ∑ B ∈ (s \ (U.erase a)).powersetCard b, (if a ∈ B then 0 else B.prod w)
            = (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := by
          intro a haU
          have hnotin : a ∉ s \ U := fun h => (Finset.mem_sdiff.mp h).2 haU
          rw [sdiff_erase_eq_insert_sdiff s U a hUsub haU,
              sum_powersetCard_insert_zero (s \ U) b a hnotin (fun B => B.prod w),
              prod_erase_sq_mul w U a haU]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hUcard, nsmul_eq_mul]
        push_cast
        ring
    _ = (i + 1) * ∑ U ∈ s.powersetCard (i + 1),
          (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := by
        rw [Finset.mul_sum]
    _ = (i + 1) * mShape w s (i + 1) b := by
        rw [hR]

/-- **The count of excluded indices, as a cardinal.** -/
public theorem card_filter_notMem_pair (s A B : Finset ℕ) (hA : A ⊆ s) (hB : B ⊆ s)
    (hdisj : Disjoint A B) :
    (s.filter (fun a => a ∉ A ∧ a ∉ B)).card = s.card - (A.card + B.card) := by
  have hset : s.filter (fun a => a ∉ A ∧ a ∉ B) = s \ (A ∪ B) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset hA hB),
    Finset.card_union_of_disjoint hdisj]

/-- **The guarded sum is the cardinal of the guard.** -/
public theorem sum_guarded_one (s A B : Finset ℕ) :
    (∑ a ∈ s, if a ∉ A ∧ a ∉ B then (1 : ℕ) else 0)
      = (s.filter (fun a => a ∉ A ∧ a ∉ B)).card := by
  rw [Finset.sum_boole]
  push_cast
  ring

/-- **The `a`-sum for a fixed `A`.** -/
public theorem mShape_erase_inner (w : ℕ → ℕ) (s A : Finset ℕ) (i b : ℕ)
    (hA : A ∈ s.powersetCard i) :
    (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))
      = (A.prod (fun x => w x ^ 2)) * (∑ B ∈ (s \ A).powersetCard b, B.prod w)
        * (s.card - (A.card + b)) := by
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
  -- push the outer `if` and the factor inside the `B`-sum, so the `a`-sum can be exchanged with it
  have hpush : ∀ a ∈ s,
      (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))
        = ∑ B ∈ (s \ A).powersetCard b,
            (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2)) * (if a ∈ B then 0 else B.prod w)) := by
    intro a _
    by_cases hAa : a ∈ A
    · simp [hAa]
    · simp only [hAa, ↓reduceIte, Finset.mul_sum]
  rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
  have hstep : ∀ B ∈ (s \ A).powersetCard b,
      (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2)) * (if a ∈ B then 0 else B.prod w))
        = (A.prod (fun x => w x ^ 2)) * B.prod w * (s.card - (A.card + b)) := by
    intro B hB
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    have hBs : B ⊆ s := fun x hx => (Finset.mem_sdiff.mp (hBsub hx)).1
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxA hxB
      exact (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
    have hguard : ∀ a ∈ s,
        (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2)) * (if a ∈ B then 0 else B.prod w))
          = (A.prod (fun x => w x ^ 2)) * B.prod w
            * (if a ∉ A ∧ a ∉ B then (1 : ℕ) else 0) := by
      intro a _
      by_cases hAa : a ∈ A
      · simp [hAa]
      · by_cases hBa : a ∈ B
        · simp [hAa, hBa]
        · simp [hAa, hBa]
    rw [Finset.sum_congr rfl hguard, ← Finset.mul_sum, sum_guarded_one,
      card_filter_notMem_pair s A B hAsub hBs hdisj, hBcard, hAcard]
  rw [Finset.sum_congr rfl hstep]
  have hregroup : ∀ B ∈ (s \ A).powersetCard b,
      (A.prod (fun x => w x ^ 2)) * B.prod w * (s.card - (A.card + b))
        = (A.prod (fun x => w x ^ 2)) * (s.card - (A.card + b)) * B.prod w := by
    intro B _
    ring
  rw [Finset.sum_congr rfl hregroup, ← Finset.mul_sum]
  ring

/-- **`-000609` lemma 2.** Summing the monomial of `s.erase a` over `a` counts each disjoint `(i, b)`-pair once per excluded index. -/
public theorem mShape_sum_erase (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ s, mShape w (s.erase a) i b) = (s.card - i - b) * mShape w s i b := by
  -- unfold and turn both inner indices into guarded sums over `s`
  have hL : ∀ a : ℕ, mShape w (s.erase a) i b
      = ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) := by
    intro a
    have hdef : mShape w (s.erase a) i b
        = ∑ A ∈ (s.erase a).powersetCard i,
            (A.prod (fun x => w x ^ 2)) * ∑ B ∈ ((s.erase a) \ A).powersetCard b, B.prod w := rfl
    rw [hdef, sum_powersetCard_erase]
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [erase_sdiff_eq_sdiff_erase, sum_powersetCard_erase]
  have hR : mShape w s i b
      = ∑ A ∈ s.powersetCard i,
          (A.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ A).powersetCard b, B.prod w := rfl
  calc (∑ a ∈ s, mShape w (s.erase a) i b)
      = ∑ a ∈ s, ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact hL a
    _ = ∑ A ∈ s.powersetCard i, ∑ a ∈ s, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) :=
        Finset.sum_comm
    _ = ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * (∑ B ∈ (s \ A).powersetCard b, B.prod w) * (s.card - (A.card + b)) := by
        refine Finset.sum_congr rfl ?_
        intro A hA
        exact mShape_erase_inner w s A i b hA
    _ = ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * (∑ B ∈ (s \ A).powersetCard b, B.prod w) * (s.card - (i + b)) := by
        refine Finset.sum_congr rfl ?_
        intro A hA
        obtain ⟨_, hc⟩ := Finset.mem_powersetCard.mp hA
        rw [hc]
    _ = (s.card - (i + b)) * ∑ A ∈ s.powersetCard i,
          (A.prod (fun x => w x ^ 2)) * (∑ B ∈ (s \ A).powersetCard b, B.prod w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro A _
        ring
    _ = (s.card - i - b) * mShape w s i b := by
        rw [hR, Nat.sub_sub]

/-- **The single-exponent product identity**, the `b`-analogue of `prod_erase_sq_mul`. -/
public theorem mul_prod_erase (w : ℕ → ℕ) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    w a * (A.erase a).prod w = A.prod w := by
  conv_rhs => rw [← Finset.insert_erase ha]
  rw [Finset.prod_insert (by simp)]

/-- **Lemma 3 at `i = 0`** (and hence `#918`): summing `w a` times the elementary symmetric function of `T.erase a` counts each
`(b+1)`-subset once per element. -/
public theorem sum_mul_esymm_erase (w : ℕ → ℕ) (T : Finset ℕ) (b : ℕ) :
    (∑ a ∈ T, w a * ∑ B ∈ (T.erase a).powersetCard b, B.prod w)
      = (b + 1) * ∑ B' ∈ T.powersetCard (b + 1), B'.prod w := by
  have hinner : ∀ B' ∈ T.powersetCard (b + 1),
      (∑ a ∈ B', w a * (B'.erase a).prod w) = (b + 1) * B'.prod w := by
    intro B' hB'
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hB'
    have hpt : ∀ a ∈ B', w a * (B'.erase a).prod w = B'.prod w := fun a ha => mul_prod_erase w B' a ha
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  calc (∑ a ∈ T, w a * ∑ B ∈ (T.erase a).powersetCard b, B.prod w)
      = ∑ a ∈ T, ∑ B ∈ (T.erase a).powersetCard b, w a * B.prod w := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Finset.mul_sum]
    _ = ∑ B' ∈ T.powersetCard (b + 1), ∑ a ∈ B', w a * (B'.erase a).prod w :=
        sum_erase_reindex T b (fun a B => w a * B.prod w)
    _ = ∑ B' ∈ T.powersetCard (b + 1), (b + 1) * B'.prod w :=
        Finset.sum_congr rfl hinner
    _ = (b + 1) * ∑ B' ∈ T.powersetCard (b + 1), B'.prod w := by
        rw [Finset.mul_sum]

/-- **Lemma 3's inner `a`-sum for a fixed `A`.**

**No hypothesis on `A`.** The step never uses that `A` is an `i`-subset of `s` — only that the outer factor `A.prod (·²)` is a constant in
`a`. Stating it with the hypothesis would suggest the index mattered here; it does not, and it matters only in the outer assembly. Fifth
instance this arc of a hypothesis copied rather than checked. -/
public theorem mShape_mul_erase_inner (w : ℕ → ℕ) (s A : Finset ℕ) (b : ℕ) :
    (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)))
      = (A.prod (fun x => w x ^ 2))
        * ((b + 1) * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w) := by
  -- restrict the `a`-sum to `s \ A`
  have hrestrict : (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)))
      = ∑ a ∈ s \ A, (A.prod (fun x => w x ^ 2))
        * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) := by
    rw [← Finset.sum_subset (Finset.sdiff_subset) ?_]
    · refine Finset.sum_congr rfl ?_
      intro a ha
      rw [if_neg (Finset.mem_sdiff.mp ha).2]
    · intro a has haNot
      have haA : a ∈ A := by
        by_contra h
        exact haNot (Finset.mem_sdiff.mpr ⟨has, h⟩)
      simp [haA]
  -- the `B`-guard is exactly an `erase a` index
  have hguard : ∀ a ∈ s \ A, (∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))
      = ∑ B ∈ ((s \ A).erase a).powersetCard b, B.prod w := by
    intro a _
    exact (sum_powersetCard_erase (s \ A) b a (fun B => B.prod w)).symm
  refine Eq.trans hrestrict ?_
  refine Eq.trans (Finset.sum_congr rfl (fun a ha => by rw [hguard a ha])) ?_
  rw [← Finset.mul_sum, sum_mul_esymm_erase]

/-- **`-000609` lemma 3.** Summing `w a` times the monomial of `s.erase a` over `a` counts each `(b+1)`-subset of singles once per
element. -/
public theorem mShape_mul_sum_erase (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ s, w a * mShape w (s.erase a) i b) = (b + 1) * mShape w s i (b + 1) := by
  have hL : ∀ a : ℕ, w a * mShape w (s.erase a) i b
      = ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))) := by
    intro a
    have hdef : mShape w (s.erase a) i b
        = ∑ A ∈ (s.erase a).powersetCard i,
            (A.prod (fun x => w x ^ 2)) * ∑ B ∈ ((s.erase a) \ A).powersetCard b, B.prod w := rfl
    rw [hdef, Finset.mul_sum, sum_powersetCard_erase]
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [erase_sdiff_eq_sdiff_erase, sum_powersetCard_erase]
    by_cases h : a ∈ A
    · simp [h]
    · simp only [h, ↓reduceIte]
      ring
  have hR : mShape w s i (b + 1)
      = ∑ A ∈ s.powersetCard i,
          (A.prod (fun x => w x ^ 2)) * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w := rfl
  calc (∑ a ∈ s, w a * mShape w (s.erase a) i b)
      = ∑ a ∈ s, ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))) := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact hL a
    _ = ∑ A ∈ s.powersetCard i, ∑ a ∈ s, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))) :=
        Finset.sum_comm
    _ = ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * ((b + 1) * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w) := by
        refine Finset.sum_congr rfl ?_
        intro A _
        exact mShape_mul_erase_inner w s A b
    _ = (b + 1) * ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro A _
        ring
    _ = (b + 1) * mShape w s i (b + 1) := by
        rw [hR]

/-- **The `C(|B|, 2)` coefficient, without any reindexing.** Summing a `2`-subset's weight times the complementary product over all
`2`-subsets of `B` gives `C(|B|, 2)` times the full product. -/
public theorem sum_pair_prod_sdiff (w : ℕ → ℕ) (B : Finset ℕ) :
    (∑ P ∈ B.powersetCard 2, P.prod w * (B \ P).prod w) = (B.card.choose 2) * B.prod w := by
  have hpt : ∀ P ∈ B.powersetCard 2, P.prod w * (B \ P).prod w = B.prod w := by
    intro P hP
    have hsub : P ⊆ B := (Finset.mem_powersetCard.mp hP).1
    rw [mul_comm, Finset.prod_sdiff hsub]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  push_cast
  ring

/-- **The squared-product identity over a commutative semiring.** -/
public theorem prod_erase_sq_mul_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    (A.erase a).prod (fun x => w x ^ 2) * w a ^ 2 = A.prod (fun x => w x ^ 2) := by
  conv_rhs => rw [← Finset.insert_erase ha]
  rw [Finset.prod_insert (by simp), mul_comm]

/-- **The single-product identity over a commutative semiring.** -/
public theorem mul_prod_erase_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    w a * (A.erase a).prod w = A.prod w := by
  conv_rhs => rw [← Finset.insert_erase ha]
  rw [Finset.prod_insert (by simp)]

/-- **`-000609` lemma 3's core over a commutative semiring** — the `ℕ` version is the instance `R = ℕ`. -/
public theorem sum_mul_esymm_erase_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (T : Finset ℕ) (b : ℕ) :
    (∑ a ∈ T, w a * ∑ B ∈ (T.erase a).powersetCard b, B.prod w)
      = (b + 1) * ∑ B' ∈ T.powersetCard (b + 1), B'.prod w := by
  have hinner : ∀ B' ∈ T.powersetCard (b + 1),
      (∑ a ∈ B', w a * (B'.erase a).prod w) = (b + 1) * B'.prod w := by
    intro B' hB'
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hB'
    have hpt : ∀ a ∈ B', w a * (B'.erase a).prod w = B'.prod w := fun a ha => mul_prod_erase_gen w B' a ha
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  calc (∑ a ∈ T, w a * ∑ B ∈ (T.erase a).powersetCard b, B.prod w)
      = ∑ a ∈ T, ∑ B ∈ (T.erase a).powersetCard b, w a * B.prod w := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Finset.mul_sum]
    _ = ∑ B' ∈ T.powersetCard (b + 1), ∑ a ∈ B', w a * (B'.erase a).prod w :=
        sum_erase_reindex T b (fun a B => w a * B.prod w)
    _ = ∑ B' ∈ T.powersetCard (b + 1), (b + 1) * B'.prod w :=
        Finset.sum_congr rfl hinner
    _ = (b + 1) * ∑ B' ∈ T.powersetCard (b + 1), B'.prod w := by
        rw [Finset.mul_sum]

/-- **The monomial symmetric function with `i` squares and `b` singles, over a commutative semiring.** -/
public noncomputable def mShapeR {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) : R :=
  ∑ A ∈ s.powersetCard i, (A.prod fun x => w x ^ 2) * (∑ B ∈ (s \ A).powersetCard b, B.prod w)

/-- **The `ℕ` definition agrees with the `R = ℕ` instance.**

**Not `rfl`.** The two unfold to the same *mathematical* expression but not to the same *term*: `w x ^ 2` resolves through `Nat`'s `HPow`
instance at `ℕ` and through `Monoid.toNatPow` at a generic semiring, and those are not definitionally equal. This is `-000505`'s distinction
("it elaborates" is not "it builds") appearing inside a single definition. -/
public theorem mShape_eq_mShapeR (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) :
    mShape w s i b = mShapeR w s i b := by
  simp only [mShape, mShapeR]

/-- **`-000609` lemma 1 over a commutative semiring.** -/
public theorem mShapeR_sq_sum_erase {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ s, w a ^ 2 * mShapeR w (s.erase a) i b) = (i + 1) * mShapeR w s (i + 1) b := by
  have hL : ∀ a : ℕ, w a ^ 2 * mShapeR w (s.erase a) i b
      = ∑ A ∈ (s.erase a).powersetCard i, (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w := by
    intro a
    have hdef : mShapeR w (s.erase a) i b
        = ∑ A ∈ (s.erase a).powersetCard i,
            (A.prod (fun x => w x ^ 2)) * ∑ B ∈ ((s.erase a) \ A).powersetCard b, B.prod w := rfl
    rw [hdef, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [erase_sdiff_eq_sdiff_erase, sum_powersetCard_erase]
    ring
  have hR : mShapeR w s (i + 1) b
      = ∑ U ∈ s.powersetCard (i + 1),
          (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := rfl
  calc (∑ a ∈ s, w a ^ 2 * mShapeR w (s.erase a) i b)
      = ∑ a ∈ s, ∑ A ∈ (s.erase a).powersetCard i, (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact hL a
    _ = ∑ U ∈ s.powersetCard (i + 1), ∑ a ∈ U,
          ((U.erase a).prod (fun x => w x ^ 2)) * w a ^ 2
            * ∑ B ∈ (s \ (U.erase a)).powersetCard b, if a ∈ B then 0 else B.prod w :=
        sum_erase_reindex s i (fun a A => (A.prod (fun x => w x ^ 2)) * w a ^ 2
          * ∑ B ∈ (s \ A).powersetCard b, if a ∈ B then 0 else B.prod w)
    _ = ∑ U ∈ s.powersetCard (i + 1),
          (i + 1) * ((U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w) := by
        refine Finset.sum_congr rfl ?_
        intro U hU
        obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
        have hconst : ∀ a ∈ U, ((U.erase a).prod (fun x => w x ^ 2)) * w a ^ 2
            * ∑ B ∈ (s \ (U.erase a)).powersetCard b, (if a ∈ B then 0 else B.prod w)
            = (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := by
          intro a haU
          have hnotin : a ∉ s \ U := fun h => (Finset.mem_sdiff.mp h).2 haU
          rw [sdiff_erase_eq_insert_sdiff s U a hUsub haU,
              sum_powersetCard_insert_zero (s \ U) b a hnotin (fun B => B.prod w),
              prod_erase_sq_mul_gen w U a haU]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hUcard, nsmul_eq_mul]
        push_cast
        ring
    _ = (i + 1) * ∑ U ∈ s.powersetCard (i + 1),
          (U.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ U).powersetCard b, B.prod w := by
        rw [Finset.mul_sum]
    _ = (i + 1) * mShapeR w s (i + 1) b := by
        rw [hR]

/-- **`(P ∪ T) \ P = T` when `P` and `T` are disjoint.** -/
public theorem union_sdiff_self (P T : Finset ℕ) (h : Disjoint P T) :
    (P ∪ T) \ P = T := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxP⟩
    · exact absurd hx hxP
    · exact hx
  · intro hx
    refine ⟨Or.inr hx, ?_⟩
    intro hxP
    exact Finset.disjoint_left.mp h hxP hx

/-- **`P ∪ (U \ P) = U` when `P ⊆ U`.** -/
public theorem union_sdiff_of_subset' (P U : Finset ℕ) (h : P ⊆ U) :
    P ∪ (U \ P) = U := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hx | ⟨hx, _⟩)
    · exact h hx
    · exact hx
  · intro hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr ⟨hx, hxP⟩

/-- **`U \ P ⊆ s \ P` when `U ⊆ s`** — what makes the inverse map land in the source. -/
public theorem sdiff_subset_sdiff_left (U P s : Finset ℕ) (h : U ⊆ s) :
    U \ P ⊆ s \ P := by
  intro x hx
  obtain ⟨hxU, hxP⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨h hxU, hxP⟩

/-- **The pair reindexing.** Two elements at once, indexed by 2-**subsets** rather than ordered pairs — which removes the `a < c` guard. -/
public theorem sum_psc_pair_reindex {M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (i : ℕ) (f : Finset ℕ → Finset ℕ → M) :
    (∑ P ∈ s.powersetCard 2, ∑ T ∈ (s \ P).powersetCard i, f P T)
      = ∑ U ∈ s.powersetCard (i + 2), ∑ P ∈ U.powersetCard 2, f P (U \ P) := by
  have hX : (∑ x ∈ (s.powersetCard 2).sigma (fun P => (s \ P).powersetCard i), f x.1 x.2)
      = ∑ P ∈ s.powersetCard 2, ∑ T ∈ (s \ P).powersetCard i, f P T := by
    rw [Finset.sum_sigma]
  have hY : (∑ y ∈ (s.powersetCard (i + 2)).sigma (fun U => U.powersetCard 2), f y.2 (y.1 \ y.2))
      = ∑ U ∈ s.powersetCard (i + 2), ∑ P ∈ U.powersetCard 2, f P (U \ P) := by
    rw [Finset.sum_sigma]
  rw [← hX, ← hY]
  refine Finset.sum_nbij' (fun x => ⟨x.1 ∪ x.2, x.1⟩) (fun y => ⟨y.2, y.1 \ y.2⟩) ?_ ?_ ?_ ?_ ?_
  · -- `⟨P, T⟩ ↦ ⟨P ∪ T, P⟩` lands in the target
    rintro ⟨P, T⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    obtain ⟨⟨hPsub, hPcard⟩, hTsub, hTcard⟩ := hx
    have hTsub' : T ⊆ s := fun z hz => (Finset.mem_sdiff.mp (hTsub hz)).1
    have hdisj : Disjoint P T := by
      refine Finset.disjoint_left.mpr ?_
      intro z hzP hzT
      exact (Finset.mem_sdiff.mp (hTsub hzT)).2 hzP
    refine ⟨⟨Finset.union_subset hPsub hTsub', ?_⟩, Finset.subset_union_left, hPcard⟩
    rw [Finset.card_union_of_disjoint hdisj, hPcard, hTcard]
    omega
  · -- `⟨U, P⟩ ↦ ⟨P, U \ P⟩` lands in the source
    rintro ⟨U, P⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy ⊢
    obtain ⟨⟨hUsub, hUcard⟩, hPsub, hPcard⟩ := hy
    refine ⟨⟨fun z hz => hUsub (hPsub hz), hPcard⟩, sdiff_subset_sdiff_left U P s hUsub, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hUcard, hPcard]
    omega
  · -- inverse then forward is the identity on the source
    rintro ⟨P, T⟩ hx
    simp only [Finset.mem_sigma] at hx
    have hTsub : T ⊆ s \ P := (Finset.mem_powersetCard.mp hx.2).1
    have hdisj : Disjoint P T := by
      refine Finset.disjoint_left.mpr ?_
      intro z hzP hzT
      exact (Finset.mem_sdiff.mp (hTsub hzT)).2 hzP
    simp only
    rw [union_sdiff_self P T hdisj]
  · -- forward then inverse is the identity on the target
    rintro ⟨U, P⟩ hy
    simp only [Finset.mem_sigma] at hy
    have hPsub : P ⊆ U := (Finset.mem_powersetCard.mp hy.2).1
    simp only
    rw [union_sdiff_of_subset' P U hPsub]
  · -- the summands agree
    rintro ⟨P, T⟩ hx
    simp only [Finset.mem_sigma] at hx
    have hTsub : T ⊆ s \ P := (Finset.mem_powersetCard.mp hx.2).1
    have hdisj : Disjoint P T := by
      refine Finset.disjoint_left.mpr ?_
      intro z hzP hzT
      exact (Finset.mem_sdiff.mp (hTsub hzT)).2 hzP
    simp only
    rw [union_sdiff_self P T hdisj]

/-- **The pairs-containing-`a` interchange**, in the form lemma 4's assembly needs. -/
public theorem sum_pair_mem_sq {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (X : Finset ℕ → R) :
    (∑ P ∈ s.powersetCard 2, (∑ a ∈ P, w a ^ 2) * X P)
      = ∑ a ∈ s, w a ^ 2 * ∑ T ∈ (s.erase a).powersetCard 1, X (insert a T) := by
  have h := sum_erase_reindex s 1 (fun a T => w a ^ 2 * X (insert a T))
  rw [show (1 : ℕ) + 1 = 2 from rfl] at h
  -- the left side, written the way `sum_erase_reindex`'s right side is
  have hL : (∑ P ∈ s.powersetCard 2, (∑ a ∈ P, w a ^ 2) * X P)
      = ∑ U ∈ s.powersetCard 2, ∑ a ∈ U, w a ^ 2 * X (insert a (U.erase a)) := by
    refine Finset.sum_congr rfl ?_
    intro P hP
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [Finset.insert_erase ha]
  rw [hL, ← h]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]

/-- **`-000623`'s coefficient identity over a commutative semiring.** -/
public theorem sum_pair_prod_sdiff_gen {R : Type*} [CommSemiring R] (w : ℕ → R) (B : Finset ℕ) :
    (∑ P ∈ B.powersetCard 2, P.prod w * (B \ P).prod w) = (B.card.choose 2) * B.prod w := by
  have hpt : ∀ P ∈ B.powersetCard 2, P.prod w * (B \ P).prod w = B.prod w := by
    intro P hP
    have hsub : P ⊆ B := (Finset.mem_powersetCard.mp hP).1
    rw [mul_comm, Finset.prod_sdiff hsub]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- **Lemma 4's innermost layer at fixed `T`.** -/
public theorem sum_pair_prod_esymm {R : Type*} [CommSemiring R]
    (w : ℕ → R) (T : Finset ℕ) (b : ℕ) :
    (∑ P ∈ T.powersetCard 2, P.prod w * ∑ B ∈ (T \ P).powersetCard b, B.prod w)
      = (b + 2).choose 2 * ∑ B' ∈ T.powersetCard (b + 2), B'.prod w := by
  have hL : (∑ P ∈ T.powersetCard 2, P.prod w * ∑ B ∈ (T \ P).powersetCard b, B.prod w)
      = ∑ P ∈ T.powersetCard 2, ∑ B ∈ (T \ P).powersetCard b, P.prod w * B.prod w := by
    refine Finset.sum_congr rfl ?_
    intro P _
    rw [Finset.mul_sum]
  have h := sum_psc_pair_reindex T b (fun P B => P.prod w * B.prod w)
  rw [hL, h]
  have hpt : ∀ B' ∈ T.powersetCard (b + 2),
      (∑ P ∈ B'.powersetCard 2, P.prod w * (B' \ P).prod w) = (b + 2).choose 2 * B'.prod w := by
    intro B' hB'
    have hc : B'.card = b + 2 := (Finset.mem_powersetCard.mp hB').2
    rw [sum_pair_prod_sdiff_gen, hc]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]

/-- **The order-free squared difference at `|P| = 2`.** -/
public theorem two_elem_sq_sum {R : Type*} [CommRing R] (w : ℕ → R) (P : Finset ℕ)
    (hP : P.card = 2) :
    (∑ a ∈ P, w a) ^ 2 - 4 * P.prod w = ∑ a ∈ P, w a ^ 2 - 2 * P.prod w := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP
  simp only [Finset.sum_pair hxy, Finset.prod_pair hxy]
  ring

/-- **The guarded sum of ones over a semiring.** -/
public theorem sum_guarded_one_gen {R : Type*} [Semiring R] (s A B : Finset ℕ) :
    (∑ a ∈ s, if a ∉ A ∧ a ∉ B then (1 : R) else 0)
      = ((s.filter (fun a => a ∉ A ∧ a ∉ B)).card : R) := by
  rw [Finset.sum_boole]

/-- **The `a`-sum at fixed `A`, over a commutative semiring.** -/
public theorem mShape_erase_inner_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s A : Finset ℕ) (i b : ℕ) (hA : A ∈ s.powersetCard i) :
    (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))
      = (A.prod (fun x => w x ^ 2)) * (∑ B ∈ (s \ A).powersetCard b, B.prod w)
        * ((s.card - (A.card + b) : ℕ) : R) := by
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
  have hpush : ∀ a ∈ s,
      (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))
        = ∑ B ∈ (s \ A).powersetCard b,
            (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2)) * (if a ∈ B then 0 else B.prod w)) := by
    intro a _
    by_cases hAa : a ∈ A
    · simp [hAa]
    · simp only [hAa, ↓reduceIte, Finset.mul_sum]
  rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
  have hstep : ∀ B ∈ (s \ A).powersetCard b,
      (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2)) * (if a ∈ B then 0 else B.prod w))
        = (A.prod (fun x => w x ^ 2)) * B.prod w * ((s.card - (A.card + b) : ℕ) : R) := by
    intro B hB
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    have hBs : B ⊆ s := fun x hx => (Finset.mem_sdiff.mp (hBsub hx)).1
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxA hxB
      exact (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
    have hguard : ∀ a ∈ s,
        (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2)) * (if a ∈ B then 0 else B.prod w))
          = (A.prod (fun x => w x ^ 2)) * B.prod w
            * (if a ∉ A ∧ a ∉ B then (1 : R) else 0) := by
      intro a _
      by_cases hAa : a ∈ A
      · simp [hAa]
      · by_cases hBa : a ∈ B
        · simp [hAa, hBa]
        · simp [hAa, hBa]
    rw [Finset.sum_congr rfl hguard, ← Finset.mul_sum, sum_guarded_one_gen,
      card_filter_notMem_pair s A B hAsub hBs hdisj, hBcard, hAcard]
  rw [Finset.sum_congr rfl hstep]
  have hregroup : ∀ B ∈ (s \ A).powersetCard b,
      (A.prod (fun x => w x ^ 2)) * B.prod w * ((s.card - (A.card + b) : ℕ) : R)
        = (A.prod (fun x => w x ^ 2)) * ((s.card - (A.card + b) : ℕ) : R) * B.prod w := by
    intro B _
    ring
  rw [Finset.sum_congr rfl hregroup, ← Finset.mul_sum]
  ring

/-- **`-000609` lemma 2 over a commutative semiring.** -/
public theorem mShapeR_sum_erase {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ s, mShapeR w (s.erase a) i b)
      = ((s.card - i - b : ℕ) : R) * mShapeR w s i b := by
  have hL : ∀ a : ℕ, mShapeR w (s.erase a) i b
      = ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) := by
    intro a
    have hdef : mShapeR w (s.erase a) i b
        = ∑ A ∈ (s.erase a).powersetCard i,
            (A.prod (fun x => w x ^ 2)) * ∑ B ∈ ((s.erase a) \ A).powersetCard b, B.prod w := rfl
    rw [hdef, sum_powersetCard_erase]
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [erase_sdiff_eq_sdiff_erase, sum_powersetCard_erase]
  have hR : mShapeR w s i b
      = ∑ A ∈ s.powersetCard i,
          (A.prod (fun x => w x ^ 2)) * ∑ B ∈ (s \ A).powersetCard b, B.prod w := rfl
  calc (∑ a ∈ s, mShapeR w (s.erase a) i b)
      = ∑ a ∈ s, ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact hL a
    _ = ∑ A ∈ s.powersetCard i, ∑ a ∈ s, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) :=
        Finset.sum_comm
    _ = ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * (∑ B ∈ (s \ A).powersetCard b, B.prod w) * ((s.card - (A.card + b) : ℕ) : R) := by
        refine Finset.sum_congr rfl ?_
        intro A hA
        exact mShape_erase_inner_gen w s A i b hA
    _ = ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * (∑ B ∈ (s \ A).powersetCard b, B.prod w) * ((s.card - (i + b) : ℕ) : R) := by
        refine Finset.sum_congr rfl ?_
        intro A hA
        obtain ⟨_, hc⟩ := Finset.mem_powersetCard.mp hA
        rw [hc]
    _ = ((s.card - (i + b) : ℕ) : R) * ∑ A ∈ s.powersetCard i,
          (A.prod (fun x => w x ^ 2)) * (∑ B ∈ (s \ A).powersetCard b, B.prod w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro A _
        ring
    _ = ((s.card - i - b : ℕ) : R) * mShapeR w s i b := by
        rw [hR, Nat.sub_sub]

/-- **Lemma 3's inner `a`-sum at fixed `A`, over a commutative semiring.** -/
public theorem mShape_mul_erase_inner_gen {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s A : Finset ℕ) (b : ℕ) :
    (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)))
      = (A.prod (fun x => w x ^ 2))
        * ((b + 1) * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w) := by
  have hrestrict : (∑ a ∈ s, if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
        * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)))
      = ∑ a ∈ s \ A, (A.prod (fun x => w x ^ 2))
        * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w)) := by
    rw [← Finset.sum_subset (Finset.sdiff_subset) ?_]
    · refine Finset.sum_congr rfl ?_
      intro a ha
      rw [if_neg (Finset.mem_sdiff.mp ha).2]
    · intro a has haNot
      have haA : a ∈ A := by
        by_contra h
        exact haNot (Finset.mem_sdiff.mpr ⟨has, h⟩)
      simp [haA]
  have hguard : ∀ a ∈ s \ A, (∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))
      = ∑ B ∈ ((s \ A).erase a).powersetCard b, B.prod w := by
    intro a _
    exact (sum_powersetCard_erase (s \ A) b a (fun B => B.prod w)).symm
  refine Eq.trans hrestrict ?_
  refine Eq.trans (Finset.sum_congr rfl (fun a ha => by rw [hguard a ha])) ?_
  rw [← Finset.mul_sum, sum_mul_esymm_erase_gen]

/-- **`-000609` lemma 3 over a commutative semiring.** -/
public theorem mShapeR_mul_sum_erase {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ s, w a * mShapeR w (s.erase a) i b) = (b + 1) * mShapeR w s i (b + 1) := by
  have hL : ∀ a : ℕ, w a * mShapeR w (s.erase a) i b
      = ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))) := by
    intro a
    have hdef : mShapeR w (s.erase a) i b
        = ∑ A ∈ (s.erase a).powersetCard i,
            (A.prod (fun x => w x ^ 2)) * ∑ B ∈ ((s.erase a) \ A).powersetCard b, B.prod w := rfl
    rw [hdef, Finset.mul_sum, sum_powersetCard_erase]
    refine Finset.sum_congr rfl ?_
    intro A _
    rw [erase_sdiff_eq_sdiff_erase, sum_powersetCard_erase]
    by_cases h : a ∈ A
    · simp [h]
    · simp only [h, ↓reduceIte]
      ring
  have hR : mShapeR w s i (b + 1)
      = ∑ A ∈ s.powersetCard i,
          (A.prod (fun x => w x ^ 2)) * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w := rfl
  calc (∑ a ∈ s, w a * mShapeR w (s.erase a) i b)
      = ∑ a ∈ s, ∑ A ∈ s.powersetCard i, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))) := by
        refine Finset.sum_congr rfl ?_
        intro a _
        exact hL a
    _ = ∑ A ∈ s.powersetCard i, ∑ a ∈ s, (if a ∈ A then 0 else (A.prod (fun x => w x ^ 2))
          * (w a * ∑ B ∈ (s \ A).powersetCard b, (if a ∈ B then 0 else B.prod w))) :=
        Finset.sum_comm
    _ = ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * ((b + 1) * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w) := by
        refine Finset.sum_congr rfl ?_
        intro A _
        exact mShape_mul_erase_inner_gen w s A b
    _ = (b + 1) * ∑ A ∈ s.powersetCard i, (A.prod (fun x => w x ^ 2))
          * ∑ B' ∈ (s \ A).powersetCard (b + 1), B'.prod w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro A _
        ring
    _ = (b + 1) * mShapeR w s i (b + 1) := by
        rw [hR]

/-- **1. The `A∖B` component.** -/
public theorem sdiff_union_union (I X Y : Finset ℕ)
    (hXI : Disjoint X I) (hXY : Disjoint X Y) :
    (I ∪ X) \ (I ∪ Y) = X := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_union]
  have h1 : z ∈ X → z ∈ I → False := fun a b => Finset.disjoint_left.mp hXI a b
  have h2 : z ∈ X → z ∈ Y → False := fun a b => Finset.disjoint_left.mp hXY a b
  tauto

/-- **2. The overlap.** -/
public theorem inter_union_union (I X Y : Finset ℕ)
    (hXI : Disjoint X I) (hYI : Disjoint Y I) (hXY : Disjoint X Y) :
    (I ∪ X) ∩ (I ∪ Y) = I := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  have h1 : z ∈ X → z ∈ I → False := fun a b => Finset.disjoint_left.mp hXI a b
  have h2 : z ∈ Y → z ∈ I → False := fun a b => Finset.disjoint_left.mp hYI a b
  have h3 : z ∈ X → z ∈ Y → False := fun a b => Finset.disjoint_left.mp hXY a b
  tauto

/-- **3. The symmetric difference.** -/
public theorem sdiff_union_union_symm (I X Y : Finset ℕ)
    (hXI : Disjoint X I) (hYI : Disjoint Y I) (hXY : Disjoint X Y) :
    ((I ∪ X) \ (I ∪ Y)) ∪ ((I ∪ Y) \ (I ∪ X)) = X ∪ Y := by
  rw [sdiff_union_union I X Y hXI hXY, sdiff_union_union I Y X hYI hXY.symm]

/-- **`psc 1` sums are element sums.** -/
public theorem sum_powersetCard_one {M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (f : Finset ℕ → M) :
    (∑ T ∈ s.powersetCard 1, f T) = ∑ x ∈ s, f {x} := by
  have hset : s.powersetCard 1 = s.image (fun x => ({x} : Finset ℕ)) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.card_eq_one]
    constructor
    · rintro ⟨hsub, ⟨x, rfl⟩⟩
      exact ⟨x, by simpa using hsub, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simp [hx], ⟨x, rfl⟩⟩
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  simpa using hxy

/-- **The reindexing at general outer size.** `-000625`'s lemma is the case `a = 2`. -/
public theorem sum_psc_reindex_gen {M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (a b : ℕ) (f : Finset ℕ → Finset ℕ → M) :
    (∑ P ∈ s.powersetCard a, ∑ T ∈ (s \ P).powersetCard b, f P T)
      = ∑ U ∈ s.powersetCard (a + b), ∑ P ∈ U.powersetCard a, f P (U \ P) := by
  have hX : (∑ x ∈ (s.powersetCard a).sigma (fun P => (s \ P).powersetCard b), f x.1 x.2)
      = ∑ P ∈ s.powersetCard a, ∑ T ∈ (s \ P).powersetCard b, f P T := by
    rw [Finset.sum_sigma]
  have hY : (∑ y ∈ (s.powersetCard (a + b)).sigma (fun U => U.powersetCard a), f y.2 (y.1 \ y.2))
      = ∑ U ∈ s.powersetCard (a + b), ∑ P ∈ U.powersetCard a, f P (U \ P) := by
    rw [Finset.sum_sigma]
  rw [← hX, ← hY]
  refine Finset.sum_nbij' (fun x => ⟨x.1 ∪ x.2, x.1⟩) (fun y => ⟨y.2, y.1 \ y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, T⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    obtain ⟨⟨hPsub, hPcard⟩, hTsub, hTcard⟩ := hx
    have hTsub' : T ⊆ s := fun z hz => (Finset.mem_sdiff.mp (hTsub hz)).1
    have hdisj : Disjoint P T := by
      refine Finset.disjoint_left.mpr ?_
      intro z hzP hzT
      exact (Finset.mem_sdiff.mp (hTsub hzT)).2 hzP
    refine ⟨⟨Finset.union_subset hPsub hTsub', ?_⟩, Finset.subset_union_left, hPcard⟩
    rw [Finset.card_union_of_disjoint hdisj, hPcard, hTcard]
  · rintro ⟨U, P⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy ⊢
    obtain ⟨⟨hUsub, hUcard⟩, hPsub, hPcard⟩ := hy
    refine ⟨⟨fun z hz => hUsub (hPsub hz), hPcard⟩, sdiff_subset_sdiff_left U P s hUsub, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hUcard, hPcard]
    omega
  · rintro ⟨P, T⟩ hx
    simp only [Finset.mem_sigma] at hx
    have hTsub : T ⊆ s \ P := (Finset.mem_powersetCard.mp hx.2).1
    have hdisj : Disjoint P T := by
      refine Finset.disjoint_left.mpr ?_
      intro z hzP hzT
      exact (Finset.mem_sdiff.mp (hTsub hzT)).2 hzP
    simp only
    rw [union_sdiff_self P T hdisj]
  · rintro ⟨U, P⟩ hy
    simp only [Finset.mem_sigma] at hy
    have hPsub : P ⊆ U := (Finset.mem_powersetCard.mp hy.2).1
    simp only
    rw [union_sdiff_of_subset' P U hPsub]
  · rintro ⟨P, T⟩ hx
    simp only [Finset.mem_sigma] at hx
    have hTsub : T ⊆ s \ P := (Finset.mem_powersetCard.mp hx.2).1
    have hdisj : Disjoint P T := by
      refine Finset.disjoint_left.mpr ?_
      intro z hzP hzT
      exact (Finset.mem_sdiff.mp (hTsub hzT)).2 hzP
    simp only
    rw [union_sdiff_self P T hdisj]

/-- **Complement reindexing on `psc`**: summing over `k`-subsets of `U` and applying `U∖·` is summing over `(|U|−k)`-subsets. -/
public theorem sum_psc_sdiff {M : Type*} [AddCommMonoid M]
    (U : Finset ℕ) (k : ℕ) (hk : k ≤ U.card) (g : Finset ℕ → M) :
    (∑ P ∈ U.powersetCard k, g (U \ P)) = ∑ S ∈ U.powersetCard (U.card - k), g S := by
  refine Finset.sum_nbij' (fun P => U \ P) (fun S => U \ S) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hPcard]
  · intro S hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hScard]
    omega
  · intro P hP
    obtain ⟨hPsub, _⟩ := Finset.mem_powersetCard.mp hP
    exact Finset.sdiff_sdiff_eq_self hPsub
  · intro S hS
    obtain ⟨hSsub, _⟩ := Finset.mem_powersetCard.mp hS
    exact Finset.sdiff_sdiff_eq_self hSsub
  · intro P _
    rfl

/-- **The disjoint-pair sum is symmetric in its two parts.** -/
public theorem sum_pair_i_swap {M : Type*} [AddCommMonoid M]
    (s : Finset ℕ) (i : ℕ) (f : Finset ℕ → Finset ℕ → M) :
    (∑ P ∈ s.powersetCard 2, ∑ T ∈ (s \ P).powersetCard i, f P T)
      = ∑ T ∈ s.powersetCard i, ∑ P ∈ (s \ T).powersetCard 2, f P T := by
  have key : ∀ U : Finset ℕ, 2 ≤ U.card →
      (∑ P ∈ U.powersetCard 2, f P (U \ P)) = ∑ T ∈ U.powersetCard (U.card - 2), f (U \ T) T := by
    intro U hU
    rw [← sum_psc_sdiff U 2 hU (fun S => f (U \ S) S)]
    refine Finset.sum_congr rfl ?_
    intro P hP
    obtain ⟨hPsub, _⟩ := Finset.mem_powersetCard.mp hP
    rw [Finset.sdiff_sdiff_eq_self hPsub]
  rw [sum_psc_reindex_gen s 2 i f, show 2 + i = i + 2 from Nat.add_comm 2 i,
    sum_psc_reindex_gen s i 2 (fun T P => f P T)]
  refine Finset.sum_congr rfl ?_
  intro U hU
  obtain ⟨_, hUcard⟩ := Finset.mem_powersetCard.mp hU
  rw [key U (by omega), show U.card - 2 = i by omega]

/-- **Term A of `#934`**: the squared-weight sum's closed form. -/
public theorem pair_term_sq {R : Type*} [CommRing R] (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) :
    (∑ P ∈ s.powersetCard 2, (∑ a ∈ P, w a ^ 2) * mShapeR w (s \ P) i b)
      = ((s.card - 1 - i - b : ℕ) : R) * ((i + 1 : ℕ) : R) * mShapeR w s (i + 1) b := by
  rw [sum_pair_mem_sq]
  have hins : ∀ a ∈ s, ∀ x ∈ s.erase a, mShapeR w (s \ insert a {x}) i b
      = mShapeR w ((s.erase a).erase x) i b := by
    intro a _ x _
    have hset : s \ insert a {x} = (s.erase a).erase x := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [hset]
  have h1 : ∀ a ∈ s, (∑ T ∈ (s.erase a).powersetCard 1, mShapeR w (s \ insert a T) i b)
      = ((s.card - 1 - i - b : ℕ) : R) * mShapeR w (s.erase a) i b := by
    intro a ha
    rw [sum_powersetCard_one]
    rw [Finset.sum_congr rfl (fun x hx => hins a ha x hx), mShapeR_sum_erase,
      Finset.card_erase_of_mem ha]
  calc (∑ a ∈ s, w a ^ 2 * (∑ T ∈ (s.erase a).powersetCard 1, mShapeR w (s \ insert a T) i b))
      = ∑ a ∈ s, w a ^ 2 * (((s.card - 1 - i - b : ℕ) : R) * mShapeR w (s.erase a) i b) := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [h1 a ha]
    _ = ((s.card - 1 - i - b : ℕ) : R) * ∑ a ∈ s, w a ^ 2 * mShapeR w (s.erase a) i b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _
        ring
    _ = ((s.card - 1 - i - b : ℕ) : R) * (((i + 1 : ℕ) : R) * mShapeR w s (i + 1) b) := by
        rw [mShapeR_sq_sum_erase, Nat.cast_add, Nat.cast_one]
    _ = ((s.card - 1 - i - b : ℕ) : R) * ((i + 1 : ℕ) : R) * mShapeR w s (i + 1) b := by
        rw [Nat.cast_add, Nat.cast_one]
        ring

/-- **Term B of `#934`**: the product-weight pair sum's closed form. -/
public theorem pair_term_prod {R : Type*} [CommRing R] (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) :
    (∑ P ∈ s.powersetCard 2, (2 * P.prod w) * mShapeR w (s \ P) i b)
      = 2 * (((b + 2).choose 2 : ℕ) : R) * mShapeR w s i (b + 2) := by
  have hss : ∀ P T : Finset ℕ, (s \ P) \ T = (s \ T) \ P := by
    intro P T
    ext z
    simp only [Finset.mem_sdiff]
    tauto
  have h2 : (∑ P ∈ s.powersetCard 2, (2 * P.prod w) * mShapeR w (s \ P) i b)
      = 2 * ∑ P ∈ s.powersetCard 2, P.prod w * mShapeR w (s \ P) i b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro P _
    ring
  rw [h2]
  have hpush : ∀ P : Finset ℕ, P.prod w * mShapeR w (s \ P) i b
      = ∑ T ∈ (s \ P).powersetCard i,
          (P.prod w * (T.prod (fun x => w x ^ 2))) * ∑ B ∈ ((s \ P) \ T).powersetCard b, B.prod w := by
    intro P
    rw [show mShapeR w (s \ P) i b
          = ∑ T ∈ (s \ P).powersetCard i,
              (T.prod fun x => w x ^ 2) * (∑ B ∈ ((s \ P) \ T).powersetCard b, B.prod w) from rfl]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro T _
    ring
  rw [Finset.sum_congr rfl (fun P _ => hpush P)]
  rw [sum_pair_i_swap s i
    (fun P T => (P.prod w * (T.prod fun x => w x ^ 2)) * ∑ B ∈ ((s \ P) \ T).powersetCard b, B.prod w)]
  simp only [hss]
  rw [show (∑ T ∈ s.powersetCard i, ∑ P ∈ (s \ T).powersetCard 2,
        (P.prod w * (T.prod fun x => w x ^ 2)) * ∑ B ∈ ((s \ T) \ P).powersetCard b, B.prod w)
      = ∑ T ∈ s.powersetCard i, (T.prod fun x => w x ^ 2)
          * ∑ P ∈ (s \ T).powersetCard 2, P.prod w * ∑ B ∈ ((s \ T) \ P).powersetCard b, B.prod w from by
    refine Finset.sum_congr rfl ?_
    intro T _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro P _
    ring]
  rw [show (∑ T ∈ s.powersetCard i, (T.prod fun x => w x ^ 2)
        * ∑ P ∈ (s \ T).powersetCard 2, P.prod w * ∑ B ∈ ((s \ T) \ P).powersetCard b, B.prod w)
      = ∑ T ∈ s.powersetCard i, (T.prod fun x => w x ^ 2)
          * (((b + 2).choose 2 : ℕ) : R) * ∑ B' ∈ (s \ T).powersetCard (b + 2), B'.prod w from by
    refine Finset.sum_congr rfl ?_
    intro T _
    rw [sum_pair_prod_esymm, mul_assoc]]
  rw [show (∑ T ∈ s.powersetCard i, (T.prod fun x => w x ^ 2)
        * (((b + 2).choose 2 : ℕ) : R) * ∑ B' ∈ (s \ T).powersetCard (b + 2), B'.prod w)
      = (((b + 2).choose 2 : ℕ) : R) * ∑ T ∈ s.powersetCard i, (T.prod fun x => w x ^ 2)
          * ∑ B' ∈ (s \ T).powersetCard (b + 2), B'.prod w from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro T _
    ac_rfl]
  rw [show mShapeR w s i (b + 2)
        = ∑ T ∈ s.powersetCard i,
            (T.prod fun x => w x ^ 2) * (∑ B' ∈ (s \ T).powersetCard (b + 2), B'.prod w) from rfl]
  ac_rfl

/-- **`#934`, the assembly**: the weighted pair sum of squared differences. -/
public theorem pair_sq_diff_sum {R : Type*} [CommRing R] (w : ℕ → R) (s : Finset ℕ) (i b : ℕ) :
    (∑ P ∈ s.powersetCard 2,
        ((∑ a ∈ P, w a) ^ 2 - 4 * P.prod w) * mShapeR w (s \ P) i b)
      = ((i + 1 : ℕ) : R) * ((s.card - (i + 1) - b : ℕ) : R) * mShapeR w s (i + 1) b
        - 2 * (((b + 2).choose 2 : ℕ) : R) * mShapeR w s i (b + 2) := by
  have hsplit : (∑ P ∈ s.powersetCard 2,
        ((∑ a ∈ P, w a) ^ 2 - 4 * P.prod w) * mShapeR w (s \ P) i b)
      = (∑ P ∈ s.powersetCard 2, (∑ a ∈ P, w a ^ 2) * mShapeR w (s \ P) i b)
        - ∑ P ∈ s.powersetCard 2, (2 * P.prod w) * mShapeR w (s \ P) i b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro P hP
    rw [two_elem_sq_sum w P (Finset.mem_powersetCard.mp hP).2]
    ring
  rw [hsplit, pair_term_sq, pair_term_prod]
  congr 1
  rw [show s.card - 1 - i - b = s.card - (i + 1) - b from by omega,
    mul_comm (((s.card - (i + 1) - b : ℕ)) : R) ((i + 1 : ℕ) : R)]

/-- **`(A.prod w)·(B.prod w)` split at the intersection**: the shared part is squared, each exclusive part once. -/
public theorem prod_mul_prod_eq {R : Type*} [CommMonoid R] (w : ℕ → R) (A B : Finset ℕ) :
    (A.prod w) * (B.prod w)
      = ((A ∩ B).prod w) ^ 2 * ((A \ B).prod w) * ((B \ A).prod w) := by
  have hA : A = (A ∩ B) ∪ (A \ B) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hB : B = (A ∩ B) ∪ (B \ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_inter.mp hx).2
  have hdB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_inter.mp hx).1
  have hPA : A.prod w = (A ∩ B).prod w * (A \ B).prod w := by
    nth_rewrite 1 [hA]
    rw [Finset.prod_union hdA]
  have hPB : B.prod w = (A ∩ B).prod w * (B \ A).prod w := by
    nth_rewrite 1 [hB]
    rw [Finset.prod_union hdB]
  rw [hPA, hPB, pow_two]
  ac_rfl

/-- **The disjoint-pair sum is `C(p+q,p)` times `e_{p+q}`** — the `s = 0` term of lemma 5. -/
public theorem sum_disjoint_pairs (w : ℕ → ℕ) (h p q : ℕ) :
    (∑ A ∈ (Finset.range h).powersetCard p,
        ∑ B ∈ ((Finset.range h) \ A).powersetCard q, (A.prod w) * (B.prod w))
      = ((p + q).choose p) * esymmSub w (p + q) h := by
  rw [sum_psc_reindex_gen (Finset.range h) p q (fun A B => (A.prod w) * (B.prod w))]
  have hconst : ∀ T ∈ (Finset.range h).powersetCard (p + q), ∀ A ∈ T.powersetCard p,
      (A.prod w) * ((T \ A).prod w) = T.prod w := by
    intro T _ A hA
    have hAsub : A ⊆ T := (Finset.mem_powersetCard.mp hA).1
    have hdisj : Disjoint A (T \ A) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp hx').2 hx
    rw [← Finset.prod_union hdisj, union_sdiff_of_subset' A T hAsub]
  calc (∑ T ∈ (Finset.range h).powersetCard (p + q),
        ∑ A ∈ T.powersetCard p, (A.prod w) * ((T \ A).prod w))
      = ∑ T ∈ (Finset.range h).powersetCard (p + q),
          ∑ A ∈ T.powersetCard p, T.prod w := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        refine Finset.sum_congr rfl ?_
        intro A hA
        exact hconst T hT A hA
    _ = ∑ T ∈ (Finset.range h).powersetCard (p + q),
          ((p + q).choose p) * T.prod w := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
          (Finset.mem_powersetCard.mp hT).2]
    _ = ((p + q).choose p) * ∑ T ∈ (Finset.range h).powersetCard (p + q), T.prod w := by
        rw [Finset.mul_sum]
    _ = ((p + q).choose p) * esymmSub w (p + q) h := by
        rw [show esymmSub w (p + q) h
              = ∑ T ∈ (Finset.range h).powersetCard (p + q), T.prod w from rfl]

/-- **The subsets-of-subsets split**: a `p`-subset of `U` with an `s`-subset of it is an `s`-subset of `U` with a `(p−s)`-subset of the rest. -/
public theorem sum_psc_subset {M : Type*} [AddCommMonoid M]
    (U : Finset ℕ) (s p : ℕ) (hsp : s ≤ p) (f : Finset ℕ → Finset ℕ → M) :
    (∑ A ∈ U.powersetCard p, ∑ S ∈ A.powersetCard s, f S (A \ S))
      = ∑ S ∈ U.powersetCard s, ∑ X ∈ (U \ S).powersetCard (p - s), f S X := by
  have hL : (∑ x ∈ (U.powersetCard p).sigma (fun A => A.powersetCard s), f x.2 (x.1 \ x.2))
      = ∑ A ∈ U.powersetCard p, ∑ S ∈ A.powersetCard s, f S (A \ S) := by
    rw [Finset.sum_sigma]
  have hR : (∑ y ∈ (U.powersetCard s).sigma (fun S => (U \ S).powersetCard (p - s)), f y.1 y.2)
      = ∑ S ∈ U.powersetCard s, ∑ X ∈ (U \ S).powersetCard (p - s), f S X := by
    rw [Finset.sum_sigma]
  rw [← hL, ← hR]
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 \ x.2⟩) (fun y => ⟨y.1 ∪ y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, S⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    obtain ⟨⟨hAsub, hAcard⟩, hSsub, hScard⟩ := hx
    have hSU : S ⊆ U := fun z hz => hAsub (hSsub hz)
    refine ⟨⟨hSU, hScard⟩, fun z hz => ?_, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨hAsub (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hAcard, hScard]
  · rintro ⟨S, X⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy ⊢
    obtain ⟨⟨hSU, hScard⟩, hXsub, hXcard⟩ := hy
    have hXU : X ⊆ U := fun z hz => (Finset.mem_sdiff.mp (hXsub hz)).1
    have hdisj : Disjoint S X := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact (Finset.mem_sdiff.mp (hXsub hz')).2 hz
    refine ⟨⟨Finset.union_subset hSU hXU, ?_⟩, Finset.subset_union_left, hScard⟩
    rw [Finset.card_union_of_disjoint hdisj, hScard, hXcard]
    omega
  · rintro ⟨A, S⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx
    obtain ⟨-, hSsub, -⟩ := hx
    simp only
    rw [union_sdiff_of_subset' S A hSsub]
  · rintro ⟨S, X⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy
    obtain ⟨-, hXsub, -⟩ := hy
    have hdisj : Disjoint S X := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact (Finset.mem_sdiff.mp (hXsub hz')).2 hz
    simp only
    rw [union_sdiff_self S X hdisj]
  · rintro ⟨A, S⟩ _
    rfl

/-- **Split a `q`-subset at a fixed `A`**: `B` is `B∩A` together with `B∖A`. -/
public theorem sum_psc_inter {M : Type*} [AddCommMonoid M]
    (U A : Finset ℕ) (hA : A ⊆ U) (q : ℕ) (f : Finset ℕ → Finset ℕ → M) :
    (∑ B ∈ U.powersetCard q, f (A ∩ B) (B \ A))
      = ∑ s ∈ Finset.range (q + 1),
          ∑ S ∈ A.powersetCard s, ∑ Y ∈ (U \ A).powersetCard (q - s), f S Y := by
  have hR : (∑ x ∈ (Finset.range (q + 1)).sigma
        (fun s => (A.powersetCard s).sigma (fun S => (U \ A).powersetCard (q - s))),
        f x.2.1 x.2.2)
      = ∑ s ∈ Finset.range (q + 1),
          ∑ S ∈ A.powersetCard s, ∑ Y ∈ (U \ A).powersetCard (q - s), f S Y := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [Finset.sum_sigma]
  rw [← hR]
  refine Finset.sum_bij
    (fun B hB => (⟨(A ∩ B).card, ⟨A ∩ B, B \ A⟩⟩ : (Σ s : ℕ, Σ S : Finset ℕ, Finset ℕ))) ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    have hcard : (A ∩ B).card ≤ q := by
      rw [← hBcard]
      exact Finset.card_le_card Finset.inter_subset_right
    have hkey : (A ∩ B).card + (B \ A).card = q := by
      rw [Finset.inter_comm A B, Finset.card_inter_add_card_sdiff B A]
      exact hBcard
    have hin1 : (A ∩ B) ∈ A.powersetCard (A ∩ B).card :=
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, rfl⟩
    have hin2 : (B \ A) ∈ (U \ A).powersetCard (q - (A ∩ B).card) := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        exact Finset.mem_sdiff.mpr ⟨hBsub (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
      · omega
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), Finset.mem_sigma.mpr ⟨hin1, hin2⟩⟩
  · intro B₁ _ B₂ _ heq
    have hinter : A ∩ B₁ = A ∩ B₂ := congrArg (fun x => x.2.1) heq
    have hsdiff : B₁ \ A = B₂ \ A := congrArg (fun x => x.2.2) heq
    have hdecomp : B₁ = (A ∩ B₁) ∪ (B₁ \ A) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdecomp2 : B₂ = (A ∩ B₂) ∪ (B₂ \ A) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [hdecomp, hinter, hsdiff]
    exact hdecomp2.symm
  · rintro ⟨s, S, Y⟩ hx
    obtain ⟨hsq, hxinner⟩ := Finset.mem_sigma.mp hx
    -- omega treats `⟨s, ⟨S, Y⟩⟩.fst` and `s` as distinct atoms; restate at `s`
    have hsq' : s < q + 1 := by simpa using Finset.mem_range.mp hsq
    obtain ⟨hinS, hinY⟩ := Finset.mem_sigma.mp hxinner
    obtain ⟨hSA, hScard₀⟩ := Finset.mem_powersetCard.mp hinS
    obtain ⟨hYsub, hYcard₀⟩ := Finset.mem_powersetCard.mp hinY
    -- the sigma's dependent types spell the index as `⟨s, ⟨S, Y⟩⟩.fst`; restate at `s`
    have hScard : S.card = s := hScard₀
    have hYcard : Y.card = q - s := hYcard₀
    have hYU : Y ⊆ U := fun z hz => (Finset.mem_sdiff.mp (hYsub hz)).1
    have hdisj : Disjoint S Y := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact (Finset.mem_sdiff.mp (hYsub hz')).2 (hSA hz)
    have hBq : (S ∪ Y).card = q := by
      rw [Finset.card_union_of_disjoint hdisj, hScard, hYcard]
      omega
    have h1 : A ∩ (S ∪ Y) = S := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hzA, hzS | hzY⟩
        · exact hzS
        · exact absurd hzA (Finset.mem_sdiff.mp (hYsub hzY)).2
      · exact fun h => ⟨hSA h, Or.inl h⟩
    have h2 : (S ∪ Y) \ A = Y := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hzS | hzY, hzA⟩
        · exact absurd (hSA hzS) hzA
        · exact hzY
      · exact fun h => ⟨Or.inr h, (Finset.mem_sdiff.mp (hYsub h)).2⟩
    refine ⟨S ∪ Y, Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (fun z hz => hA (hSA hz)) hYU, hBq⟩, ?_⟩
    rw [h1, h2, hScard]
  · intro B _
    rfl

/-- **The disjoint-pair product sum over an arbitrary base set**, at arbitrary part sizes. -/
public theorem sum_psc_disjoint_prod (w : ℕ → ℕ) (T : Finset ℕ) (a b : ℕ) :
    (∑ P ∈ T.powersetCard a, ∑ B ∈ (T \ P).powersetCard b, (P.prod w) * (B.prod w))
      = ((a + b).choose a) * ∑ Q ∈ T.powersetCard (a + b), Q.prod w := by
  rw [sum_psc_reindex_gen T a b (fun P B => (P.prod w) * (B.prod w))]
  have hconst : ∀ Q ∈ T.powersetCard (a + b), ∀ P ∈ Q.powersetCard a,
      (P.prod w) * ((Q \ P).prod w) = Q.prod w := by
    intro Q _ P hP
    have hPsub : P ⊆ Q := (Finset.mem_powersetCard.mp hP).1
    have hdisj : Disjoint P (Q \ P) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact (Finset.mem_sdiff.mp hz').2 hz
    rw [← Finset.prod_union hdisj, union_sdiff_of_subset' P Q hPsub]
  calc (∑ Q ∈ T.powersetCard (a + b), ∑ P ∈ Q.powersetCard a, (P.prod w) * ((Q \ P).prod w))
      = ∑ Q ∈ T.powersetCard (a + b), ∑ P ∈ Q.powersetCard a, Q.prod w := by
        refine Finset.sum_congr rfl ?_
        intro Q hQ
        refine Finset.sum_congr rfl ?_
        intro P hP
        exact hconst Q hQ P hP
    _ = ∑ Q ∈ T.powersetCard (a + b), ((a + b).choose a) * Q.prod w := by
        refine Finset.sum_congr rfl ?_
        intro Q hQ
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hQ).2]
    _ = ((a + b).choose a) * ∑ Q ∈ T.powersetCard (a + b), Q.prod w := by
        rw [Finset.mul_sum]

/-- **`A∖B` is `A` minus the intersection** — the form `sum_psc_inter` exposes. -/
public theorem sdiff_eq_sdiff_inter (A B : Finset ℕ) : A \ B = A \ (A ∩ B) := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- **`(U∖S)∖X = U∖(S∪X)`** — what lets `sum_psc_inter`'s inner `psc` index feed `sum_psc_disjoint_prod`. -/
public theorem sdiff_sdiff_union (U S X : Finset ℕ) : (U \ S) \ X = U \ (S ∪ X) := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- **Restrict a `range (q+1)` sum to `range (min p q + 1)`** when the terms beyond `p` vanish.
`sum_psc_inter` produces a `range (q+1)` outer sum; lemma 5 needs `range (min p q + 1)`, because `C(p+q−2s, p−s)` and `p+q−2s` both truncate
once `s` passes `min p q`. The restriction is sound for exactly one reason — `A.card = p`, so `psc s A = ∅` for `s > p` — and that reason is the
hypothesis `hf`. -/
public theorem sum_range_min_of_eq_zero_beyond {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (p q : ℕ) (hf : ∀ s, p < s → f s = 0) :
    (∑ s ∈ Finset.range (q + 1), f s) = ∑ s ∈ Finset.range (min p q + 1), f s := by
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_range, not_lt] at hx hx'
    exact hf x (by omega)

/-- **`-000609` lemma 5**: the product of two elementary symmetric functions expanded in `mShape`. -/
public theorem esymmSub_mul_eq_sum_mShape (w : ℕ → ℕ) (h p q : ℕ) :
    esymmSub w p h * esymmSub w q h
      = ∑ s ∈ Finset.range (min p q + 1),
          ((p + q - 2 * s).choose (p - s)) * mShape w (Finset.range h) s (p + q - 2 * s) := by
  -- Step 1: unfold both sides to sums over `psc`, then distribute the product.
  rw [show esymmSub w p h = ∑ A ∈ (Finset.range h).powersetCard p, A.prod w from rfl,
    show esymmSub w q h = ∑ B ∈ (Finset.range h).powersetCard q, B.prod w from rfl,
    Finset.sum_mul_sum]
  -- Step 2 + 3: intersection form, then split `B` at `A` via `sum_psc_inter`.
  have hsplit : ∀ A ∈ (Finset.range h).powersetCard p,
      (∑ B ∈ (Finset.range h).powersetCard q, (A.prod w) * (B.prod w))
      = ∑ s ∈ Finset.range (q + 1),
          ∑ S ∈ A.powersetCard s, ∑ Y ∈ ((Finset.range h) \ A).powersetCard (q - s),
            (S.prod w) ^ 2 * ((A \ S).prod w) * (Y.prod w) := by
    intro A hA
    have hA' : A ⊆ Finset.range h := (Finset.mem_powersetCard.mp hA).1
    rw [Finset.sum_congr rfl (fun B _ => prod_mul_prod_eq w A B)]
    rw [show (∑ B ∈ (Finset.range h).powersetCard q,
            ((A ∩ B).prod w) ^ 2 * ((A \ B).prod w) * ((B \ A).prod w))
          = ∑ B ∈ (Finset.range h).powersetCard q,
              ((A ∩ B).prod w) ^ 2 * ((A \ (A ∩ B)).prod w) * ((B \ A).prod w) from by
      refine Finset.sum_congr rfl ?_
      intro B _
      rw [sdiff_eq_sdiff_inter]]
    exact sum_psc_inter (Finset.range h) A hA' q
      (fun S Y => (S.prod w) ^ 2 * ((A \ S).prod w) * (Y.prod w))
  rw [Finset.sum_congr rfl hsplit]
  -- Step 4: restrict each inner `range (q+1)` to `range (min p q + 1)`.
  have hrestrict : ∀ A ∈ (Finset.range h).powersetCard p,
      (∑ s ∈ Finset.range (q + 1),
          ∑ S ∈ A.powersetCard s, ∑ Y ∈ ((Finset.range h) \ A).powersetCard (q - s),
            (S.prod w) ^ 2 * ((A \ S).prod w) * (Y.prod w))
      = ∑ s ∈ Finset.range (min p q + 1),
          ∑ S ∈ A.powersetCard s, ∑ Y ∈ ((Finset.range h) \ A).powersetCard (q - s),
            (S.prod w) ^ 2 * ((A \ S).prod w) * (Y.prod w) := by
    intro A hA
    have hAcard : A.card = p := (Finset.mem_powersetCard.mp hA).2
    refine sum_range_min_of_eq_zero_beyond _ p q ?_
    intro s hs
    have hempty : A.powersetCard s = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_powersetCard, hAcard]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hempty]
    simp
  rw [Finset.sum_congr rfl hrestrict]
  -- Step 5: move `Σ_s` outside `Σ_A`.
  rw [Finset.sum_comm]
  -- Step 6: `sum_psc_subset` at each `s`, then `sum_psc_disjoint_prod`, then refold `mShape`.
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hsp : s ≤ p := by
    simp only [Finset.mem_range] at hs
    omega
  have hsq : s ≤ q := by
    simp only [Finset.mem_range] at hs
    omega
  -- `sum_psc_subset` wants the summand as `f S (A∖S)`, so `A` must occur only there:
  -- rewrite the `Y` range `U∖A` as `U∖(S∪(A∖S))`, equal because `S ⊆ A`.
  have hstep : (∑ A ∈ (Finset.range h).powersetCard p,
        ∑ S ∈ A.powersetCard s,
          ∑ Y ∈ ((Finset.range h) \ A).powersetCard (q - s),
            (S.prod w) ^ 2 * ((A \ S).prod w) * (Y.prod w))
      = ∑ A ∈ (Finset.range h).powersetCard p,
          ∑ S ∈ A.powersetCard s,
            ∑ Y ∈ ((Finset.range h) \ (S ∪ (A \ S))).powersetCard (q - s),
              (S.prod w) ^ 2 * ((A \ S).prod w) * (Y.prod w) := by
    refine Finset.sum_congr rfl ?_
    intro A _
    refine Finset.sum_congr rfl ?_
    intro S hS
    rw [union_sdiff_of_subset' S A (Finset.mem_powersetCard.mp hS).1]
  rw [hstep]
  rw [sum_psc_subset (Finset.range h) s p hsp
    (fun S X => ∑ Y ∈ ((Finset.range h) \ (S ∪ X)).powersetCard (q - s),
      (S.prod w) ^ 2 * (X.prod w) * (Y.prod w))]
  -- each `A` becomes `S ∪ X`; `A \ S = X` and `U \ A = U \ (S ∪ X)`
  have hterm : ∀ S ∈ (Finset.range h).powersetCard s,
      (∑ X ∈ ((Finset.range h) \ S).powersetCard (p - s),
        ∑ Y ∈ ((Finset.range h) \ (S ∪ X)).powersetCard (q - s),
          (S.prod w) ^ 2 * (X.prod w) * (Y.prod w))
      = ((p + q - 2 * s).choose (p - s)) *
          ((S.prod w) ^ 2 * ∑ Z ∈ ((Finset.range h) \ S).powersetCard (p + q - 2 * s), Z.prod w) := by
    intro S _
    rw [show (∑ X ∈ ((Finset.range h) \ S).powersetCard (p - s),
          ∑ Y ∈ ((Finset.range h) \ (S ∪ X)).powersetCard (q - s),
            (S.prod w) ^ 2 * (X.prod w) * (Y.prod w))
        = (S.prod w) ^ 2 * ∑ X ∈ ((Finset.range h) \ S).powersetCard (p - s),
            ∑ Y ∈ (((Finset.range h) \ S) \ X).powersetCard (q - s), (X.prod w) * (Y.prod w) from by
      simp only [sdiff_sdiff_union]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro X _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro Y _
      ring]
    rw [sum_psc_disjoint_prod w ((Finset.range h) \ S) (p - s) (q - s)]
    have hpq : p - s + (q - s) = p + q - 2 * s := by omega
    rw [hpq]
    ring
  rw [Finset.sum_congr rfl hterm]
  -- refold `mShape` and pull the binomial out of the `S`-sum
  rw [show mShape w (Finset.range h) s (p + q - 2 * s)
        = ∑ S ∈ (Finset.range h).powersetCard s,
            ((S.prod w) ^ 2 * ∑ Z ∈ ((Finset.range h) \ S).powersetCard (p + q - 2 * s), Z.prod w) from by
    rw [show mShape w (Finset.range h) s (p + q - 2 * s)
          = ∑ S ∈ (Finset.range h).powersetCard s,
              (S.prod fun x => w x ^ 2) *
                ∑ Z ∈ ((Finset.range h) \ S).powersetCard (p + q - 2 * s), Z.prod w from rfl]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [Finset.prod_pow]]
  rw [← Finset.mul_sum]

/-- **The Catalan numbers**, `C(2j,j)/(j+1)`. -/
public def catalan (j : ℕ) : ℕ := (2 * j).choose j / (j + 1)

/-- **The certificate weight `w_k`** of `-000611`: `k` `mShape` terms, weighted by the Catalans in reverse. -/
public noncomputable def capstoneWeight (w : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, catalan (k - 1 - i) * mShape w S i (2 * (k - 1 - i))

/-- `Catalan(0) = 1`. -/
public theorem catalan_zero : catalan 0 = 1 := by decide

/-- `Catalan(1) = 1`. -/
public theorem catalan_one : catalan 1 = 1 := by decide

/-- `Catalan(2) = 2`. -/
public theorem catalan_two : catalan 2 = 2 := by decide

/-- `Catalan(3) = 5`. -/
public theorem catalan_three : catalan 3 = 5 := by decide

/-- **`w_2(S) = m_{1,1}(S) + m_2(S)`** — the only `w_k` the `k = 2` capstone instance needs. -/
public theorem capstoneWeight_two (w : ℕ → ℕ) (S : Finset ℕ) :
    capstoneWeight w S 2 = mShape w S 0 2 + mShape w S 1 0 := by
  rw [capstoneWeight, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [catalan_zero, catalan_one]

/-- **`w_0` is empty**: `capstoneWeight w S 0 = 0` by the empty range. -/
public theorem capstoneWeight_zero (w : ℕ → ℕ) (S : Finset ℕ) : capstoneWeight w S 0 = 0 := by
  simp [capstoneWeight]

/-- **`w_2` of a singleton is `λ²`** — `-000611` §5's `w₂(singleton) = h₂(singleton) = λ²`, as a theorem. -/
public theorem capstoneWeight_singleton (w : ℕ → ℕ) (c : ℕ) :
    capstoneWeight w {c} 2 = (w c) ^ 2 := by
  have hp1 : ({(c : ℕ)} : Finset ℕ).powersetCard 1 = {{c}} := by
    have h : ({(c : ℕ)} : Finset ℕ).card = 1 := by simp
    rw [← h]
    exact Finset.powersetCard_self _
  have hp2 : ({(c : ℕ)} : Finset ℕ).powersetCard 2 = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp
  simp [capstoneWeight, Finset.sum_range_succ, catalan_zero, catalan_one, mShape,
    Finset.powersetCard_zero, hp1, hp2]

/-- `psc 2 (range 3)` is the three pairs on `{0,1,2}`. -/
public theorem psc_two_range_three :
    (Finset.range 3).powersetCard 2 = ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)) := by
  decide

/-- **Expand a sum over the three pairs on `{0,1,2}`**, with the summand abstract. -/
public theorem sum_three_pairs {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ P ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)), f P)
      = f {0, 1} + f {0, 2} + f {1, 2} := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- **The `k = 2, n = 3` capstone**: `-000612`'s certificate with `w_2(singleton) = λ²` supplied. -/
public theorem capstone_k2_n3 (w : ℕ → ℕ) :
    2 * (esymmSub w 2 3 : ℤ) ^ 2 - 6 * (esymmSub w 1 3 : ℤ) * (esymmSub w 3 3 : ℤ)
      = ∑ P ∈ (Finset.range 3).powersetCard 2,
          (((∑ x ∈ P, (w x : ℤ)) ^ 2 - 4 * (P.prod fun x => (w x : ℤ)))
            * (capstoneWeight w ((Finset.range 3) \ P) 2 : ℤ)) := by
  have h01 : ((Finset.range 3) \ ({0, 1} : Finset ℕ)) = {2} := by decide
  have h02 : ((Finset.range 3) \ ({0, 2} : Finset ℕ)) = {1} := by decide
  have h12 : ((Finset.range 3) \ ({1, 2} : Finset ℕ)) = {0} := by decide
  rw [newton_two_certificate_three, psc_two_range_three, sum_three_pairs]
  rw [h01, h02, h12]
  simp [capstoneWeight_singleton]
  ring

/-- **`w_2` of a two-element set** is `m_{1,1} + m_2 = (w c)·(w d) + (w c)² + (w d)²`. -/
public theorem capstoneWeight_pair (w : ℕ → ℕ) {c d : ℕ} (hcd : c ≠ d) :
    capstoneWeight w ({c, d} : Finset ℕ) 2 = (w c) * (w d) + (w c) ^ 2 + (w d) ^ 2 := by
  have hcard : ({(c : ℕ), d} : Finset ℕ).card = 2 := by simp [hcd]
  have h2 : ({(c : ℕ), d} : Finset ℕ).powersetCard 2 = {{c, d}} := by
    rw [show (2 : ℕ) = ({(c : ℕ), d} : Finset ℕ).card from hcard.symm, Finset.powersetCard_self]
  rw [capstoneWeight_two]
  simp [mShape, Finset.powersetCard_one, Finset.powersetCard_zero, h2, Finset.prod_singleton, hcd]
  ring

/-- **`mShape` at `(0,0)` is `1`**: the empty selection contributes the empty product, twice. -/
public theorem mShape_zero_zero (w : ℕ → ℕ) (S : Finset ℕ) : mShape w S 0 0 = 1 := by
  simp [mShape]

/-- **`w_1` is trivial**: `w_1(S) = 1` for every `S`. -/
public theorem capstoneWeight_one (w : ℕ → ℕ) (S : Finset ℕ) : capstoneWeight w S 1 = 1 := by
  have h0 : catalan 0 = 1 := by decide
  simp [capstoneWeight, h0, mShape_zero_zero]

/-- **`w_3` exhibits `catalan 2 = 2`** — the first coefficient strictly greater than one. -/
public theorem capstoneWeight_three (w : ℕ → ℕ) (S : Finset ℕ) :
    capstoneWeight w S 3 = 2 * mShape w S 0 4 + mShape w S 1 2 + mShape w S 2 0 := by
  have h0 : catalan 0 = 1 := by decide
  have h1 : catalan 1 = 1 := by decide
  have h2 : catalan 2 = 2 := by decide
  simp only [capstoneWeight, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2]
  ring

/-- **The support truncation**: `mShape w S i b = 0` once `2i + b` exceeds `|S|` — there is no way to select `i` squared and `b` linear
elements from `S`. -/
public theorem mShape_eq_zero_of_card_lt (w : ℕ → ℕ) (S : Finset ℕ) {i b : ℕ}
    (h : S.card < i + b) : mShape w S i b = 0 := by
  simp only [mShape]
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [Finset.mem_powersetCard] at hA
  obtain ⟨hAsub, hAcard⟩ := hA
  have h2 : (A ∩ S).card = i := by
    rw [← hAcard]
    congr 1
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun h => h.1, fun h => ⟨h, hAsub h⟩⟩
  have h3 : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  have hlt : (S \ A).card < b := by
    rw [Finset.card_sdiff]
    omega
  rw [Finset.powersetCard_eq_empty.2 hlt]
  simp

/-- **On a pair the `k = 3` weight collapses to one term**: the truncation kills `m_4` and `m_{2,1,1}`, so no Catalan coefficient survives. -/
public theorem capstoneWeight_pair_three (w : ℕ → ℕ) {c d : ℕ} (hcd : c ≠ d) :
    capstoneWeight w ({c, d} : Finset ℕ) 3 = (w c) ^ 2 * (w d) ^ 2 := by
  rw [capstoneWeight_three]
  have hcard : ({(c : ℕ), d} : Finset ℕ).card = 2 := by simp [hcd]
  have h04 : mShape w ({c, d} : Finset ℕ) 0 4 = 0 := by
    apply mShape_eq_zero_of_card_lt; omega
  have h12 : mShape w ({c, d} : Finset ℕ) 1 2 = 0 := by
    apply mShape_eq_zero_of_card_lt; omega
  rw [h04, h12]
  simp only [mShape]
  rw [show ({(c : ℕ), d} : Finset ℕ).powersetCard 2 = {{c, d}} from by
    rw [show (2 : ℕ) = ({(c : ℕ), d} : Finset ℕ).card from hcard.symm, Finset.powersetCard_self]]
  simp [Finset.prod_insert, Finset.prod_singleton, hcd]

/-- **A `range` sum truncating from below**: if `f` vanishes below `k−2` then only the last two terms of `range k` contribute. -/
public theorem sum_range_two_of_eq_zero_below {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k : ℕ} (hk : 2 ≤ k)
    (hf : ∀ x, x < k - 2 → f x = 0) :
    ∑ x ∈ Finset.range k, f x = f (k - 1) + f (k - 2) := by
  have hsub : ({k - 2, k - 1} : Finset ℕ) ⊆ Finset.range k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have key : (∑ x ∈ ({k - 2, k - 1} : Finset ℕ), f x) = ∑ x ∈ Finset.range k, f x := by
    apply Finset.sum_subset hsub
    intro x hx hxnot
    rw [Finset.mem_range] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
    exact hf x (by omega)
  rw [← key, Finset.sum_pair (by omega)]
  exact add_comm _ _

/-- **The capstone weight on a `k`-element set has exactly two terms**, both with coefficient `1`. -/
public theorem capstoneWeight_of_card_eq (w : ℕ → ℕ) (S : Finset ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hcard : S.card = k) :
    capstoneWeight w S k = mShape w S (k - 1) 0 + mShape w S (k - 2) 2 := by
  have hzero : ∀ x, x < k - 2 →
      catalan (k - 1 - x) * mShape w S x (2 * (k - 1 - x)) = 0 := by
    intro x hx
    have hlt : S.card < x + 2 * (k - 1 - x) := by omega
    rw [mShape_eq_zero_of_card_lt w S hlt, mul_zero]
  simp only [capstoneWeight]
  rw [sum_range_two_of_eq_zero_below
    (f := fun x => catalan (k - 1 - x) * mShape w S x (2 * (k - 1 - x))) hk hzero]
  have hA : catalan (k - 1 - (k - 1)) = 1 := by
    have : k - 1 - (k - 1) = 0 := by omega
    rw [this]; decide
  have hB : catalan (k - 1 - (k - 2)) = 1 := by
    have : k - 1 - (k - 2) = 1 := by omega
    rw [this]; decide
  have hC : 2 * (k - 1 - (k - 1)) = 0 := by omega
  have hD : 2 * (k - 1 - (k - 2)) = 2 := by omega
  simp only [hA, hB, hC, hD, one_mul]

/-- **Drop the first `j` terms of a `range` sum** when `f` vanishes there. -/
public theorem sum_range_of_eq_zero_below {M : Type*} [AddCommMonoid M] (f : ℕ → M) {j k : ℕ} (hjk : j ≤ k)
    (hf : ∀ x, x < j → f x = 0) :
    ∑ x ∈ Finset.range k, f x = ∑ x ∈ Finset.range (k - j), f (x + j) := by
  conv_lhs => rw [show k = j + (k - j) from (Nat.add_sub_of_le hjk).symm]
  rw [Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range j, f x = 0 :=
    Finset.sum_eq_zero fun x hx => hf x (Finset.mem_range.1 hx)
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm]

/-- **The count law**: for `k ≤ |S| ≤ 2k−2`, `w_k(S)` is a sum of exactly `|S| − k + 2` terms. -/
public theorem capstoneWeight_eq_sum_shifted (w : ℕ → ℕ) (S : Finset ℕ) {k : ℕ}
    (hk : 2 ≤ k) (hcard : k ≤ S.card) (hsmall : S.card ≤ 2 * k - 2) :
    capstoneWeight w S k
      = ∑ x ∈ Finset.range (S.card - k + 2),
          catalan (k - 1 - (x + (2 * k - 2 - S.card))) *
            mShape w S (x + (2 * k - 2 - S.card))
              (2 * (k - 1 - (x + (2 * k - 2 - S.card)))) := by
  have hbounds : 2 * k - 2 - S.card ≤ k := by omega
  have hzero : ∀ x, x < 2 * k - 2 - S.card →
      catalan (k - 1 - x) * mShape w S x (2 * (k - 1 - x)) = 0 := by
    intro x hx
    have hlt : S.card < x + 2 * (k - 1 - x) := by omega
    rw [mShape_eq_zero_of_card_lt w S hlt, mul_zero]
  simp only [capstoneWeight]
  rw [sum_range_of_eq_zero_below
    (f := fun x => catalan (k - 1 - x) * mShape w S x (2 * (k - 1 - x))) hbounds hzero]
  have hb : k - (2 * k - 2 - S.card) = S.card - k + 2 := by omega
  rw [hb]

/-- **`psc 1 (range 4)`**. -/
public theorem psc_one_range_four :
    (Finset.range 4).powersetCard 1 = {{0}, {1}, {2}, {3}} := by decide

/-- **`psc 2 (range 4)`** — the six pairs. -/
public theorem psc_two_range_four :
    (Finset.range 4).powersetCard 2
      = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide

/-- **`psc 3 (range 4)`**. -/
public theorem psc_three_range_four :
    (Finset.range 4).powersetCard 3
      = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide

/-- **`psc 4 (range 4)`** — the whole set. -/
public theorem psc_four_range_four :
    (Finset.range 4).powersetCard 4 = {{0, 1, 2, 3}} := by decide

/-- **Sum over the four singletons.** -/
public theorem sum_four_singletons {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ A ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset ℕ)), f A)
      = f {0} + (f {1} + (f {2} + f {3})) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- **Sum over the six pairs of `range 4`.** -/
public theorem sum_six_pairs {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ A ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)), f A)
      = f {0, 1} + (f {0, 2} + (f {0, 3} + (f {1, 2} + (f {1, 3} + f {2, 3})))) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- **Sum over the four triples of `range 4`.** -/
public theorem sum_four_triples {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ A ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset ℕ)), f A)
      = f {0, 1, 2} + (f {0, 1, 3} + (f {0, 2, 3} + f {1, 2, 3})) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- `e_1` at length `4`. -/
public theorem esymmSub_one_four (w : ℕ → ℕ) : esymmSub w 1 4 = w 0 + w 1 + w 2 + w 3 := by
  rw [esymmSub_one_eq_sum]
  simp [Finset.sum_range_succ]

/-- `e_2` at length `4` — the six pairs, associated as `sum_six_pairs` produces them. -/
public theorem esymmSub_two_four (w : ℕ → ℕ) :
    esymmSub w 2 4
      = w 0 * w 1 + (w 0 * w 2 + (w 0 * w 3 + (w 1 * w 2 + (w 1 * w 3 + w 2 * w 3)))) := by
  rw [esymmSub, psc_two_range_four, sum_six_pairs]
  simp

/-- `e_3` at length `4` — the four triples. -/
public theorem esymmSub_three_four (w : ℕ → ℕ) :
    esymmSub w 3 4
      = w 0 * w 1 * w 2 + (w 0 * w 1 * w 3 + (w 0 * w 2 * w 3 + w 1 * w 2 * w 3)) := by
  rw [esymmSub, psc_three_range_four, sum_four_triples]
  simp
  ring

/-- **The `k = 2, n = 4` capstone instance.** -/
public theorem capstone_k2_n4 (w : ℕ → ℕ) :
    (4 : ℤ) * (esymmSub w 2 4 : ℤ) ^ 2 - 9 * (esymmSub w 1 4 : ℤ) * (esymmSub w 3 4 : ℤ)
      = ∑ P ∈ (Finset.range 4).powersetCard 2,
          (((∑ x ∈ P, (w x : ℤ)) ^ 2 - 4 * (P.prod fun x => (w x : ℤ)))
            * (capstoneWeight w ((Finset.range 4) \ P) 2 : ℤ)) := by
  have h01 : ((Finset.range 4) \ ({0, 1} : Finset ℕ)) = {2, 3} := by decide
  have h02 : ((Finset.range 4) \ ({0, 2} : Finset ℕ)) = {1, 3} := by decide
  have h03 : ((Finset.range 4) \ ({0, 3} : Finset ℕ)) = {1, 2} := by decide
  have h12 : ((Finset.range 4) \ ({1, 2} : Finset ℕ)) = {0, 3} := by decide
  have h13 : ((Finset.range 4) \ ({1, 3} : Finset ℕ)) = {0, 2} := by decide
  have h23 : ((Finset.range 4) \ ({2, 3} : Finset ℕ)) = {0, 1} := by decide
  have w01 : capstoneWeight w ({0, 1} : Finset ℕ) 2
      = (w 0) * (w 1) + (w 0) ^ 2 + (w 1) ^ 2 := capstoneWeight_pair w (c := 0) (d := 1) (by decide)
  have w02 : capstoneWeight w ({0, 2} : Finset ℕ) 2
      = (w 0) * (w 2) + (w 0) ^ 2 + (w 2) ^ 2 := capstoneWeight_pair w (c := 0) (d := 2) (by decide)
  have w03 : capstoneWeight w ({0, 3} : Finset ℕ) 2
      = (w 0) * (w 3) + (w 0) ^ 2 + (w 3) ^ 2 := capstoneWeight_pair w (c := 0) (d := 3) (by decide)
  have w12 : capstoneWeight w ({1, 2} : Finset ℕ) 2
      = (w 1) * (w 2) + (w 1) ^ 2 + (w 2) ^ 2 := capstoneWeight_pair w (c := 1) (d := 2) (by decide)
  have w13 : capstoneWeight w ({1, 3} : Finset ℕ) 2
      = (w 1) * (w 3) + (w 1) ^ 2 + (w 3) ^ 2 := capstoneWeight_pair w (c := 1) (d := 3) (by decide)
  have w23 : capstoneWeight w ({2, 3} : Finset ℕ) 2
      = (w 2) * (w 3) + (w 2) ^ 2 + (w 3) ^ 2 := capstoneWeight_pair w (c := 2) (d := 3) (by decide)
  rw [esymmSub_two_four, esymmSub_one_four, esymmSub_three_four, psc_two_range_four, sum_six_pairs]
  rw [h01, h02, h03, h12, h13, h23, w23, w13, w12, w03, w02, w01]
  simp
  ring

/-- **`w_2` splits as an `m_{1,1}` part plus an `m_2` part**, over `ℤ`. -/
public theorem capstoneWeight_two_split (w : ℕ → ℕ) (S : Finset ℕ) :
    (capstoneWeight w S 2 : ℤ) = (mShape w S 0 2 : ℤ) + (mShape w S 1 0 : ℤ) := by
  rw [capstoneWeight_two]
  push_cast
  ring

/-- **The `m_{1,1}` part of the `k = 2, n = 4` certificate.** -/
public noncomputable def capstoneP0 (w : ℕ → ℕ) : ℤ :=
  ∑ P ∈ (Finset.range 4).powersetCard 2,
    (((∑ x ∈ P, (w x : ℤ)) ^ 2 - 4 * (P.prod fun x => (w x : ℤ)))
      * (mShape w ((Finset.range 4) \ P) 0 2 : ℤ))

/-- **The `m_2` part of the `k = 2, n = 4` certificate.** -/
public noncomputable def capstoneP1 (w : ℕ → ℕ) : ℤ :=
  ∑ P ∈ (Finset.range 4).powersetCard 2,
    (((∑ x ∈ P, (w x : ℤ)) ^ 2 - 4 * (P.prod fun x => (w x : ℤ)))
      * (mShape w ((Finset.range 4) \ P) 1 0 : ℤ))

/-- **The certificate at `k = 2, n = 4` splits as `P_0 + P_1`.** -/
public theorem capstone_k2_n4_split (w : ℕ → ℕ) :
    (4 : ℤ) * (esymmSub w 2 4 : ℤ) ^ 2 - 9 * (esymmSub w 1 4 : ℤ) * (esymmSub w 3 4 : ℤ)
      = capstoneP0 w + capstoneP1 w := by
  rw [capstone_k2_n4]
  have h : ∀ P ∈ (Finset.range 4).powersetCard 2,
      (((∑ x ∈ P, (w x : ℤ)) ^ 2 - 4 * (P.prod fun x => (w x : ℤ)))
        * (capstoneWeight w ((Finset.range 4) \ P) 2 : ℤ))
      = (((∑ x ∈ P, (w x : ℤ)) ^ 2 - 4 * (P.prod fun x => (w x : ℤ)))
          * (mShape w ((Finset.range 4) \ P) 0 2 : ℤ))
        + (((∑ x ∈ P, (w x : ℤ)) ^ 2 - 4 * (P.prod fun x => (w x : ℤ)))
          * (mShape w ((Finset.range 4) \ P) 1 0 : ℤ)) := by
    intro P _
    rw [capstoneWeight_two_split]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, capstoneP0, capstoneP1]

/-- **The `m_{1,1}` value of `mShape` on a pair**: `mShape w {c,d} 0 2 = w c * w d`. -/
public theorem mShape_pair_zero_two (w : ℕ → ℕ) {c d : ℕ} (hcd : c ≠ d) :
    mShape w ({c, d} : Finset ℕ) 0 2 = w c * w d := by
  have hcard : ({(c : ℕ), d} : Finset ℕ).card = 2 := by simp [hcd]
  have h2 : ({(c : ℕ), d} : Finset ℕ).powersetCard 2 = {{c, d}} := by
    rw [show (2 : ℕ) = ({(c : ℕ), d} : Finset ℕ).card from hcard.symm, Finset.powersetCard_self]
  simp only [mShape, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sdiff_empty,
    Finset.prod_empty, h2]
  simp [Finset.prod_insert, Finset.prod_singleton, hcd]

/-- **The `m_2` value of `mShape` on a pair**: `mShape w {c,d} 1 0 = (w c)² + (w d)²`. -/
public theorem mShape_pair_one_zero (w : ℕ → ℕ) {c d : ℕ} (hcd : c ≠ d) :
    mShape w ({c, d} : Finset ℕ) 1 0 = (w c) ^ 2 + (w d) ^ 2 := by
  simp only [mShape, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
    mul_one, Finset.powersetCard_one]
  rw [Finset.sum_map, Finset.sum_pair hcd]
  simp [Finset.prod_singleton]

/-- **`mShape`'s `m_{1,1}` value on a pair, over `ℤ`.** -/
public theorem mShape_pair_zero_two_int (w : ℕ → ℕ) {c d : ℕ} (hcd : c ≠ d) :
    (mShape w ({c, d} : Finset ℕ) 0 2 : ℤ) = (w c : ℤ) * (w d : ℤ) := by
  rw [mShape_pair_zero_two w hcd]
  push_cast
  ring

/-- **`mShape`'s `m_2` value on a pair, over `ℤ`.** -/
public theorem mShape_pair_one_zero_int (w : ℕ → ℕ) {c d : ℕ} (hcd : c ≠ d) :
    (mShape w ({c, d} : Finset ℕ) 1 0 : ℤ) = (w c : ℤ) ^ 2 + (w d : ℤ) ^ 2 := by
  rw [mShape_pair_one_zero w hcd]
  push_cast
  ring

public theorem capstoneP0_lin : capstoneP0 (fun x => x + 1) = 116 := by
  unfold capstoneP0
  rw [psc_two_range_four, sum_six_pairs]
  rw [show ((Finset.range 4) \ ({0, 1} : Finset ℕ)) = {2, 3} from by decide,
    show ((Finset.range 4) \ ({0, 2} : Finset ℕ)) = {1, 3} from by decide,
    show ((Finset.range 4) \ ({0, 3} : Finset ℕ)) = {1, 2} from by decide,
    show ((Finset.range 4) \ ({1, 2} : Finset ℕ)) = {0, 3} from by decide,
    show ((Finset.range 4) \ ({1, 3} : Finset ℕ)) = {0, 2} from by decide,
    show ((Finset.range 4) \ ({2, 3} : Finset ℕ)) = {0, 1} from by decide]
  rw [mShape_pair_zero_two_int _ (c := 2) (d := 3) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 1) (d := 3) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 1) (d := 2) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 0) (d := 3) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 0) (d := 2) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 0) (d := 1) (by decide)]
  simp

public theorem capstoneP1_lin : capstoneP1 (fun x => x + 1) = 284 := by
  unfold capstoneP1
  rw [psc_two_range_four, sum_six_pairs]
  rw [show ((Finset.range 4) \ ({0, 1} : Finset ℕ)) = {2, 3} from by decide,
    show ((Finset.range 4) \ ({0, 2} : Finset ℕ)) = {1, 3} from by decide,
    show ((Finset.range 4) \ ({0, 3} : Finset ℕ)) = {1, 2} from by decide,
    show ((Finset.range 4) \ ({1, 2} : Finset ℕ)) = {0, 3} from by decide,
    show ((Finset.range 4) \ ({1, 3} : Finset ℕ)) = {0, 2} from by decide,
    show ((Finset.range 4) \ ({2, 3} : Finset ℕ)) = {0, 1} from by decide]
  rw [mShape_pair_one_zero_int _ (c := 2) (d := 3) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 1) (d := 3) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 1) (d := 2) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 0) (d := 3) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 0) (d := 2) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 0) (d := 1) (by decide)]
  simp

public theorem capstoneP0_dbl : capstoneP0 (fun x => 2 * x + 1) = 1136 := by
  unfold capstoneP0
  rw [psc_two_range_four, sum_six_pairs]
  rw [show ((Finset.range 4) \ ({0, 1} : Finset ℕ)) = {2, 3} from by decide,
    show ((Finset.range 4) \ ({0, 2} : Finset ℕ)) = {1, 3} from by decide,
    show ((Finset.range 4) \ ({0, 3} : Finset ℕ)) = {1, 2} from by decide,
    show ((Finset.range 4) \ ({1, 2} : Finset ℕ)) = {0, 3} from by decide,
    show ((Finset.range 4) \ ({1, 3} : Finset ℕ)) = {0, 2} from by decide,
    show ((Finset.range 4) \ ({2, 3} : Finset ℕ)) = {0, 1} from by decide]
  rw [mShape_pair_zero_two_int _ (c := 2) (d := 3) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 1) (d := 3) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 1) (d := 2) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 0) (d := 3) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 0) (d := 2) (by decide)]
  rw [mShape_pair_zero_two_int _ (c := 0) (d := 1) (by decide)]
  simp

public theorem capstoneP1_dbl : capstoneP1 (fun x => 2 * x + 1) = 3104 := by
  unfold capstoneP1
  rw [psc_two_range_four, sum_six_pairs]
  rw [show ((Finset.range 4) \ ({0, 1} : Finset ℕ)) = {2, 3} from by decide,
    show ((Finset.range 4) \ ({0, 2} : Finset ℕ)) = {1, 3} from by decide,
    show ((Finset.range 4) \ ({0, 3} : Finset ℕ)) = {1, 2} from by decide,
    show ((Finset.range 4) \ ({1, 2} : Finset ℕ)) = {0, 3} from by decide,
    show ((Finset.range 4) \ ({1, 3} : Finset ℕ)) = {0, 2} from by decide,
    show ((Finset.range 4) \ ({2, 3} : Finset ℕ)) = {0, 1} from by decide]
  rw [mShape_pair_one_zero_int _ (c := 2) (d := 3) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 1) (d := 3) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 1) (d := 2) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 0) (d := 3) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 0) (d := 2) (by decide)]
  rw [mShape_pair_one_zero_int _ (c := 0) (d := 1) (by decide)]
  simp
public theorem capstoneP_det :
    capstoneP0 (fun x => x + 1) * capstoneP1 (fun x => 2 * x + 1)
      - capstoneP1 (fun x => x + 1) * capstoneP0 (fun x => 2 * x + 1) = 37440 := by
  rw [capstoneP0_lin, capstoneP1_lin, capstoneP0_dbl, capstoneP1_dbl]
  norm_num

/-- **`k = 2` uniqueness: the coefficients are forced.** If *any* `(c_0, c_1)` reproduces the certificate at `k = 2, n = 4` for every weight
function, then it is `(1, 1)` — so `{P_0, P_1}` are linearly independent and the Catalan values are not a choice among non-negative options.
This is `von-e-282`'s measurement (`-000659`) as a theorem. -/
public theorem capstoneWeight_two_coeffs_unique (c0 c1 : ℤ)
    (h : ∀ w : ℕ → ℕ,
      (4 : ℤ) * (esymmSub w 2 4 : ℤ) ^ 2 - 9 * (esymmSub w 1 4 : ℤ) * (esymmSub w 3 4 : ℤ)
        = c0 * capstoneP0 w + c1 * capstoneP1 w) :
    c0 = 1 ∧ c1 = 1 := by
  have hA := h (fun x => x + 1)
  have hB := h (fun x => 2 * x + 1)
  rw [capstone_k2_n4_split, capstoneP0_lin, capstoneP1_lin] at hA
  rw [capstone_k2_n4_split, capstoneP0_dbl, capstoneP1_dbl] at hB
  omega

/-- `psc 1 (range 6)` — 6 subsets. -/
public theorem psc_one_range_six :
    (Finset.range 6).powersetCard 1 = {{0}, {1}, {2}, {3}, {4}, {5}} := by decide

public theorem sum_one_range_six {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ A ∈ ({{0}, {1}, {2}, {3}, {4}, {5}} : Finset (Finset ℕ)), f A)
      = f {0} + (f {1} + (f {2} + (f {3} + (f {4} + (f {5}))))) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- `psc 2 (range 6)` — 15 subsets. -/
public theorem psc_two_range_six :
    (Finset.range 6).powersetCard 2 = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} := by decide

public theorem sum_pairs_range_six {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ A ∈ ({{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ)), f A)
      = f {0, 1} + (f {0, 2} + (f {0, 3} + (f {0, 4} + (f {0, 5} + (f {1, 2} + (f {1, 3} + (f {1, 4} + (f {1, 5} + (f {2, 3} + (f {2, 4} + (f {2, 5} + (f {3, 4} + (f {3, 5} + (f {4, 5})))))))))))))) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- `psc 3 (range 6)` — 20 subsets. -/
public theorem psc_three_range_six :
    (Finset.range 6).powersetCard 3 = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}} := by decide

public theorem sum_three_range_six {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ A ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}} : Finset (Finset ℕ)), f A)
      = f {0, 1, 2} + (f {0, 1, 3} + (f {0, 1, 4} + (f {0, 1, 5} + (f {0, 2, 3} + (f {0, 2, 4} + (f {0, 2, 5} + (f {0, 3, 4} + (f {0, 3, 5} + (f {0, 4, 5} + (f {1, 2, 3} + (f {1, 2, 4} + (f {1, 2, 5} + (f {1, 3, 4} + (f {1, 3, 5} + (f {1, 4, 5} + (f {2, 3, 4} + (f {2, 3, 5} + (f {2, 4, 5} + (f {3, 4, 5}))))))))))))))))))) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- `psc 4 (range 6)` — 15 subsets. -/
public theorem psc_four_range_six :
    (Finset.range 6).powersetCard 4 = {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}} := by decide

public theorem sum_four_range_six {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    (∑ A ∈ ({{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}} : Finset (Finset ℕ)), f A)
      = f {0, 1, 2, 3} + (f {0, 1, 2, 4} + (f {0, 1, 2, 5} + (f {0, 1, 3, 4} + (f {0, 1, 3, 5} + (f {0, 1, 4, 5} + (f {0, 2, 3, 4} + (f {0, 2, 3, 5} + (f {0, 2, 4, 5} + (f {0, 3, 4, 5} + (f {1, 2, 3, 4} + (f {1, 2, 3, 5} + (f {1, 2, 4, 5} + (f {1, 3, 4, 5} + (f {2, 3, 4, 5})))))))))))))) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- **`m_{1,1,1,1}` on a four-element set**: the product of all four weights. -/
public theorem mShape_four_zero_four (w : ℕ → ℕ) {a b c d : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    mShape w ({a, b, c, d} : Finset ℕ) 0 4 = w a * w b * w c * w d := by
  have hcard : ({(a : ℕ), b, c, d} : Finset ℕ).card = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have h4 : ({(a : ℕ), b, c, d} : Finset ℕ).powersetCard 4 = {{a, b, c, d}} := by
    rw [show (4 : ℕ) = ({(a : ℕ), b, c, d} : Finset ℕ).card from hcard.symm, Finset.powersetCard_self]
  simp only [mShape, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sdiff_empty,
    Finset.prod_empty, h4, one_mul]
  simp [Finset.prod_insert, hab, hac, had, hbc, hbd, hcd]
  ring

/-- **A product scales by `t ^ card`.** -/
public theorem finset_prod_scale {R : Type*} [CommSemiring R] (t : R) (w : ℕ → R) (B : Finset ℕ) :
    B.prod (fun y => t * w y) = t ^ B.card * B.prod w := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- **A product of squares scales by `t ^ (2 * card)`.** -/
public theorem finset_prod_sq_scale {R : Type*} [CommSemiring R] (t : R) (w : ℕ → R) (A : Finset ℕ) :
    A.prod (fun x => (t * w x) ^ 2) = t ^ (2 * A.card) * A.prod (fun x => w x ^ 2) := by
  have hsq : ∀ x, (t * w x) ^ 2 = t ^ 2 * (w x) ^ 2 := by
    intro x
    rw [mul_pow]
  simp only [hsq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, pow_mul]

/-- **`mShape` is homogeneous of degree `2i + b`.** -/
public theorem mShapeR_scale {R : Type*} [CommSemiring R] (w : ℕ → R) (t : R) (s : Finset ℕ)
    (i b : ℕ) :
    mShapeR (fun a => t * w a) s i b = t ^ (2 * i) * t ^ b * mShapeR w s i b := by
  simp only [mShapeR]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A hA
  rw [Finset.mem_powersetCard] at hA
  obtain ⟨-, hAcard⟩ := hA
  have hinner : (∑ B ∈ (s \ A).powersetCard b, B.prod fun y => t * w y)
      = t ^ b * ∑ B ∈ (s \ A).powersetCard b, B.prod w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro B hB
    rw [Finset.mem_powersetCard] at hB
    obtain ⟨-, hBcard⟩ := hB
    rw [finset_prod_scale, hBcard]
  rw [finset_prod_sq_scale, hinner, hAcard]
  ring

/-- **Every term of `w_k` has the same degree.** `w_k(S) = Σ_i catalan(k−1−i) · mShape w S i (2(k−1−i))`, and by `mShapeR_scale` the `i`-th term
has degree `2i + 2(k−1−i)`, which is `2k−2` for every `i < k`. **So `w_k` is homogeneous of degree `2k−2`**, which is exactly the degree that makes
`(λ_a − λ_b)² · w_k` match `e_k²`'s `2k` in `VON-C-000611`'s identity. -/
public theorem capstoneWeight_term_degree (i k : ℕ) (hi : i < k) :
    2 * i + 2 * (k - 1 - i) = 2 * k - 2 := by
  omega

/-- **The certificate weight over an arbitrary `CommSemiring`.** -/
public noncomputable def capstoneWeightR {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (k : ℕ) : R :=
  ∑ x ∈ Finset.range k, (catalan (k - 1 - x) : R) * mShapeR w S x (2 * (k - 1 - x))

/-- **`w_k` is homogeneous of degree `2k − 2`.** -/
public theorem capstoneWeightR_scale {R : Type*} [CommSemiring R] (w : ℕ → R) (t : R)
    (S : Finset ℕ) (k : ℕ) :
    capstoneWeightR (fun a => t * w a) S k = t ^ (2 * k - 2) * capstoneWeightR w S k := by
  simp only [capstoneWeightR]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [Finset.mem_range] at hx
  rw [mShapeR_scale]
  have hd : 2 * x + 2 * (k - 1 - x) = 2 * k - 2 := capstoneWeight_term_degree x k hx
  rw [← hd, ← pow_add]
  ring

/-- **The `ℕ`-valued weight is the `ℕ`-instance of the general one**, via `mShape_eq_mShapeR` (`-000614`). This is what lets the `R`-level
machinery apply to the concrete `capstoneWeight`. -/
public theorem capstoneWeight_eq_capstoneWeightR (w : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) :
    capstoneWeight w S k = capstoneWeightR w S k := by
  simp only [capstoneWeight, capstoneWeightR]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [mShape_eq_mShapeR]
  simp

/-- **`mShape` cast to `ℤ` is the `ℤ`-instance of `mShapeR`.** -/
public theorem mShape_cast_int (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) :
    (mShape w s i b : ℤ) = mShapeR (R := ℤ) (fun a => (w a : ℤ)) s i b := by
  rw [mShape_eq_mShapeR]
  simp only [mShapeR]
  push_cast
  ring_nf

/-- **The concrete weight cast to `ℤ` is the `ℤ`-instance of `capstoneWeightR`.** -/
public theorem capstoneWeight_cast_int (w : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) :
    (capstoneWeight w S k : ℤ) = capstoneWeightR (R := ℤ) (fun a => (w a : ℤ)) S k := by
  simp only [capstoneWeight, capstoneWeightR]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [mShape_cast_int]

/-- **The payoff: the concrete weight scales by `t ^ (2k − 2)` over `ℤ`.** Stated entirely in terms of `capstoneWeight`, so it can be used without
any mention of `capstoneWeightR`: this is `-000669`'s degree check reaching the object the identity is written with. -/
public theorem capstoneWeight_scale_int (w : ℕ → ℕ) (t : ℤ) (S : Finset ℕ) (k : ℕ) :
    capstoneWeightR (R := ℤ) (fun a => t * (w a : ℤ)) S k
      = t ^ (2 * k - 2) * (capstoneWeight w S k : ℤ) := by
  rw [capstoneWeightR_scale, ← capstoneWeight_cast_int]

/-- **The general bridge**: `mShape` cast into any `CommSemiring` is `mShapeR` with the weights cast. -/
public theorem mShape_cast_eq_mShapeR {R : Type*} [CommSemiring R] (w : ℕ → ℕ) (s : Finset ℕ) (i b : ℕ) :
    (mShape w s i b : R) = mShapeR (R := R) (fun a => (w a : R)) s i b := by
  rw [mShape_eq_mShapeR]
  simp only [mShapeR]
  push_cast
  ring_nf

/-- **`C(2m,m)·m = C(2m,m−1)·(m+1)`** — the predecessor relation, straight from `Nat.choose_succ_right_eq`. -/
public theorem choose_two_mul_pred (m : ℕ) (hm : 1 ≤ m) :
    (2 * m).choose m * m = (2 * m).choose (m - 1) * (m + 1) := by
  have h := Nat.choose_succ_right_eq (2 * m) (m - 1)
  rw [Nat.sub_add_cancel hm] at h
  have h2 : 2 * m - (m - 1) = m + 1 := by omega
  rw [h2] at h
  exact h

/-- **The coefficient identity, division-free.** `(m+1)·(k·C − (k+1)·C') = (k−m)·C`. -/
public theorem choose_coeff_identity (k m : ℕ) (hm : 1 ≤ m) :
    ((m : ℤ) + 1) * ((k : ℤ) * ((2 * m).choose m : ℤ) - ((k : ℤ) + 1) * ((2 * m).choose (m - 1) : ℤ))
      = ((k : ℤ) - (m : ℤ)) * ((2 * m).choose m : ℤ) := by
  have h := choose_two_mul_pred m hm
  have hz : ((2 * m).choose m : ℤ) * (m : ℤ) = ((2 * m).choose (m - 1) : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast h
  linear_combination (((k : ℤ) + 1)) * hz

/-- **The left half of condition (i)**: `Σ_a w_a²·w_k(s∖{a})` reindexes to the `(x+1)`-weighted `mShape` sum. -/
public theorem capstoneWeightR_sq_sum_erase {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (k : ℕ) :
    (∑ a ∈ s, w a ^ 2 * capstoneWeightR w (s.erase a) k)
      = ∑ x ∈ Finset.range k,
          (catalan (k - 1 - x) : R) * ((x + 1) * mShapeR w s (x + 1) (2 * (k - 1 - x))) := by
  simp only [capstoneWeightR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  have h : (∑ a ∈ s,
        w a ^ 2 * ((catalan (k - 1 - x) : R) * mShapeR w (s.erase a) x (2 * (k - 1 - x))))
      = (catalan (k - 1 - x) : R)
          * ∑ a ∈ s, w a ^ 2 * mShapeR w (s.erase a) x (2 * (k - 1 - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    ring
  rw [h, mShapeR_sq_sum_erase]

/-- **`Catalan(j)` is the central binomial over `j+1`, exactly**: `(j+1)·catalan j = C(2j,j)`. -/
public theorem succ_mul_catalan (j : ℕ) : (j + 1) * catalan j = (2 * j).choose j := by
  rw [catalan, Nat.mul_comm]
  exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom j)

/-- **The coefficient of condition (i)'s right side**, as a Catalan number. -/
public theorem choose_coeff_catalan (k s : ℕ) (hs : s < k) :
    (k : ℤ) * ((2 * (k - s)).choose (k - s) : ℤ)
        - ((k : ℤ) + 1) * ((2 * (k - s)).choose (k - s - 1) : ℤ)
      = (s : ℤ) * (catalan (k - s) : ℤ) := by
  have hm1 : 1 ≤ k - s := by omega
  have h := choose_coeff_identity k (k - s) hm1
  rw [show (k : ℤ) - ((k - s : ℕ) : ℤ) = (s : ℤ) by omega] at h
  have hcat : (((k - s : ℕ) : ℤ) + 1) * (catalan (k - s) : ℤ) = ((2 * (k - s)).choose (k - s) : ℤ) := by
    have := succ_mul_catalan (k - s)
    exact_mod_cast this
  have hpos : (((k - s : ℕ) : ℤ) + 1) ≠ 0 := by
    have : (0 : ℤ) < ((k - s : ℕ) : ℤ) + 1 := by
      have : (0 : ℤ) ≤ ((k - s : ℕ) : ℤ) := by positivity
      linarith
    linarith
  refine mul_left_cancel₀ hpos ?_
  rw [h, mul_left_comm, hcat]

/-- **Lemma 5 cast to `ℤ`**, so both sides of condition (i) live in one ring. -/
public theorem esymmSub_mul_cast_sum (w : ℕ → ℕ) (h p q : ℕ) :
    (esymmSub w p h : ℤ) * (esymmSub w q h : ℤ)
      = ∑ s ∈ Finset.range (min p q + 1),
          ((p + q - 2 * s).choose (p - s) : ℤ) * (mShape w (Finset.range h) s (p + q - 2 * s) : ℤ) := by
  rw [← Nat.cast_mul, esymmSub_mul_eq_sum_mShape]
  push_cast
  rfl

/-- `p + q − 2s` at `p = q = k` is `2(k−s)` for `s ≤ k`. -/
public theorem two_mul_sub_eq (k s : ℕ) (hs : s ≤ k) : k + k - 2 * s = 2 * (k - s) := by omega

/-- **Condition (i)'s right half**, over `ℤ`. -/
public theorem esymm_identity_int (w : ℕ → ℕ) (h k : ℕ) (hk : 1 ≤ k) :
    (k : ℤ) * (esymmSub w k h : ℤ) ^ 2
        - ((k : ℤ) + 1) * (esymmSub w (k - 1) h : ℤ) * (esymmSub w (k + 1) h : ℤ)
      = ∑ s ∈ Finset.range (k + 1),
          (s : ℤ) * (catalan (k - s) : ℤ) * (mShape w (Finset.range h) s (2 * (k - s)) : ℤ) := by
  have hA : (esymmSub w k h : ℤ) ^ 2
      = ∑ s ∈ Finset.range (k + 1),
          ((k + k - 2 * s).choose (k - s) : ℤ) * (mShape w (Finset.range h) s (2 * (k - s)) : ℤ) := by
    have h := esymmSub_mul_cast_sum w h k k
    simp only [min_self] at h
    rw [sq, h]
    exact Finset.sum_congr rfl (fun s hs => by
      rw [two_mul_sub_eq k s (by simpa using Finset.mem_range_succ_iff.mp hs)])
  have hmin : min (k - 1) (k + 1) = k - 1 := by omega
  have hB : (esymmSub w (k - 1) h : ℤ) * (esymmSub w (k + 1) h : ℤ)
      = ∑ s ∈ Finset.range k,
          ((k + k - 2 * s).choose (k - 1 - s) : ℤ) * (mShape w (Finset.range h) s (2 * (k - s)) : ℤ) := by
    have h := esymmSub_mul_cast_sum w h (k - 1) (k + 1)
    rw [hmin] at h
    rw [h]
    refine Finset.sum_congr (by congr 1; omega) (fun s hs => ?_)
    have hs' : s < k := Finset.mem_range.mp hs
    have e1 : k - 1 + (k + 1) - 2 * s = k + k - 2 * s := by omega
    rw [e1, two_mul_sub_eq k s (by omega)]
  rw [hA, mul_assoc, hB]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs' : s < k := Finset.mem_range.mp hs
    have hcoef := choose_coeff_catalan k s hs'
    have e1 : k + k - 2 * s = 2 * (k - s) := two_mul_sub_eq k s (by omega)
    have e2 : k - 1 - s = k - s - 1 := by omega
    rw [e1, e2]
    linear_combination (mShape w (Finset.range h) s (2 * (k - s)) : ℤ) * hcoef
  · simp [catalan_zero]

/-- **Condition (i)**: `Σ_a (w a)²·w_k(λ∖{a}) = k·e_k² − (k+1)·e_{k−1}e_{k+1}`. -/
public theorem capstone_condition_one (w : ℕ → ℕ) (h k : ℕ) (hk : 1 ≤ k) :
    (∑ a ∈ Finset.range h, (w a : ℤ) ^ 2
        * capstoneWeightR (fun b => (w b : ℤ)) ((Finset.range h).erase a) k)
      = (k : ℤ) * (esymmSub w k h : ℤ) ^ 2
          - ((k : ℤ) + 1) * (esymmSub w (k - 1) h : ℤ) * (esymmSub w (k + 1) h : ℤ) := by
  rw [esymm_identity_int w h k hk, capstoneWeightR_sq_sum_erase]
  simp only [← mShape_cast_eq_mShapeR]
  -- reindex: the left sum is the right one with `s = x + 1`, and the `s = 0` slot is zero
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' : x < k := Finset.mem_range.mp hx
  have e1 : k - (x + 1) = k - 1 - x := by omega
  have e2 : 2 * (k - (x + 1)) = 2 * (k - 1 - x) := by omega
  rw [e1]
  push_cast
  ring

/-- **Condition (ii)**, with the coefficient in the form lemma 2 produces. -/
public theorem capstone_condition_two {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (k : ℕ) :
    (∑ a ∈ s, capstoneWeightR w (s.erase a) k)
      = ∑ i ∈ Finset.range k,
          (catalan (k - 1 - i) : R) * (((s.card - i - 2 * (k - 1 - i) : ℕ) : R) * mShapeR w s i (2 * (k - 1 - i))) := by
  simp only [capstoneWeightR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum, mShapeR_sum_erase]

/-- **Condition (iii)'s `mShape` form**: `Σ_a w_a·w_k(s∖{a})` as a `mShape` sum. -/
public theorem capstone_condition_three {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (k : ℕ) :
    (∑ a ∈ s, w a * capstoneWeightR w (s.erase a) k)
      = ∑ i ∈ Finset.range k,
          (catalan (k - 1 - i) : R)
            * (((2 * (k - 1 - i) + 1 : ℕ) : R) * mShapeR w s i (2 * (k - 1 - i) + 1)) := by
  simp only [capstoneWeightR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hstep : (∑ a ∈ s,
        w a * ((catalan (k - 1 - i) : R) * mShapeR w (s.erase a) i (2 * (k - 1 - i))))
      = (catalan (k - 1 - i) : R)
          * ∑ a ∈ s, w a * mShapeR w (s.erase a) i (2 * (k - 1 - i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [hstep, mShapeR_mul_sum_erase]
  push_cast
  ring

/-- `insert x S \ A = insert x (S \ A)` when `x ∉ A`. -/
public theorem insert_sdiff_of_not_mem {S A : Finset ℕ} {x : ℕ} (hxA : x ∉ A) :
    (insert x S) \ A = insert x (S \ A) := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨hy | hy, hya⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hy, hya⟩
  · rintro (rfl | ⟨hy, hya⟩)
    · exact ⟨Or.inl rfl, hxA⟩
    · exact ⟨Or.inr hy, hya⟩

/-- `insert x S \ insert x A = S \ A` when `x ∉ S`. **Without that hypothesis this is false** — if `x ∈ S` and `x ∉ A` then `x` is on the right and
not on the left. -/
public theorem insert_sdiff_insert_self {S A : Finset ℕ} {x : ℕ} (hx : x ∉ S) :
    (insert x S) \ (insert x A) = S \ A := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨hy | hy, hne⟩
    · exact absurd (Or.inl hy) hne
    · exact ⟨hy, fun hA => hne (Or.inr hA)⟩
  · rintro ⟨hy, hya⟩
    exact ⟨Or.inr hy, fun h => h.elim (fun heq => hx (heq ▸ hy)) hya⟩

/-- **`mShapeR` at `(i+1, b+1)` under `insert`**: all three roles of `x` present. -/
public theorem mShapeR_insert_succ_succ {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (x i b : ℕ) (hx : x ∉ S) :
    mShapeR w (insert x S) (i + 1) (b + 1)
      = mShapeR w S (i + 1) (b + 1) + (w x) ^ 2 * mShapeR w S i (b + 1)
        + (w x) * mShapeR w S (i + 1) b := by
  have hx' : ∀ A : Finset ℕ, A ⊆ S → x ∉ A := fun A hA h => hx (hA h)
  have hxSA : ∀ A : Finset ℕ, x ∉ S \ A := fun A h => hx (Finset.mem_sdiff.mp h).1
  simp only [mShapeR]
  rw [Finset.powersetCard_succ_insert hx i]
  have hdisjA : Disjoint (S.powersetCard (i + 1)) ((S.powersetCard i).image (insert x)) :=
    Finset.disjoint_left.mpr (fun a ha hz => by
      simp only [Finset.mem_image, Finset.mem_powersetCard] at hz
      obtain ⟨t, _, rfl⟩ := hz
      exact hx ((Finset.mem_powersetCard.mp ha).1 (Finset.mem_insert_self x t)))
  rw [Finset.sum_union hdisjA, Finset.sum_image]
  · have hsplit1 : ∀ A ∈ S.powersetCard (i + 1),
        (∑ B ∈ ((insert x S) \ A).powersetCard (b + 1), B.prod w)
          = (∑ B ∈ (S \ A).powersetCard (b + 1), B.prod w)
            + (w x) * ∑ B ∈ (S \ A).powersetCard b, B.prod w := by
      intro A hA
      have hxA : x ∉ A := hx' A (Finset.mem_powersetCard.mp hA).1
      rw [insert_sdiff_of_not_mem hxA, Finset.powersetCard_succ_insert (hxSA A) b]
      have hdisjB : Disjoint ((S \ A).powersetCard (b + 1))
          (((S \ A).powersetCard b).image (insert x)) :=
        Finset.disjoint_left.mpr (fun a ha hz => by
          simp only [Finset.mem_image, Finset.mem_powersetCard] at hz
          obtain ⟨t, _, rfl⟩ := hz
          exact hxSA A ((Finset.mem_powersetCard.mp ha).1 (Finset.mem_insert_self x t)))
      rw [Finset.sum_union hdisjB, Finset.sum_image]
      · have hprod : ∀ B' ∈ (S \ A).powersetCard b, (insert x B').prod w = (w x) * (B'.prod w) :=
          fun B' hB' => Finset.prod_insert (fun h => hxSA A ((Finset.mem_powersetCard.mp hB').1 h))
        rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
      · intro p hp q hq h
        have h1 : x ∉ p := fun h => hxSA A ((Finset.mem_powersetCard.mp hp).1 h)
        have h3 : x ∉ q := fun h => hxSA A ((Finset.mem_powersetCard.mp hq).1 h)
        rw [← Finset.erase_insert h1, h, Finset.erase_insert h3]
    have hstep : ∀ A ∈ S.powersetCard (i + 1),
        (A.prod fun y => w y ^ 2) * (∑ B ∈ ((insert x S) \ A).powersetCard (b + 1), B.prod w)
          = (A.prod fun y => w y ^ 2) * (∑ B ∈ (S \ A).powersetCard (b + 1), B.prod w)
            + (w x) * ((A.prod fun y => w y ^ 2) * ∑ B ∈ (S \ A).powersetCard b, B.prod w) := by
      intro A hA
      rw [hsplit1 A hA, mul_add, mul_left_comm]
    have hsplit2 : ∀ A' ∈ S.powersetCard i,
        ((insert x A').prod fun y => w y ^ 2)
            * (∑ B ∈ ((insert x S) \ (insert x A')).powersetCard (b + 1), B.prod w)
          = (w x) ^ 2 * ((A'.prod fun y => w y ^ 2)
              * ∑ B ∈ (S \ A').powersetCard (b + 1), B.prod w) := by
      intro A' hA'
      have hxA' : x ∉ A' := hx' A' (Finset.mem_powersetCard.mp hA').1
      rw [insert_sdiff_insert_self hx, Finset.prod_insert hxA']
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_congr rfl hsplit2]
    rw [← Finset.mul_sum]
    ring
  · intro p hp q hq h
    have h1 : x ∉ p := hx' p (Finset.mem_powersetCard.mp hp).1
    have h3 : x ∉ q := hx' q (Finset.mem_powersetCard.mp hq).1
    rw [← Finset.erase_insert h1, h, Finset.erase_insert h3]

/-- At `b = 0` the linear part is empty, so `mShapeR` is a pure square sum. -/
public theorem mShapeR_zero_right_R {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (i : ℕ) :
    mShapeR w s i 0 = ∑ A ∈ s.powersetCard i, A.prod fun y => w y ^ 2 := by
  simp only [mShapeR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, mul_one]

/-- At `i = 0` the squared part is empty, so `mShapeR` is a pure linear sum. -/
public theorem mShapeR_zero_left_R {R : Type*} [CommSemiring R]
    (w : ℕ → R) (s : Finset ℕ) (b : ℕ) :
    mShapeR w s 0 b = ∑ B ∈ s.powersetCard b, B.prod w := by
  simp only [mShapeR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul,
    Finset.sdiff_empty]

/-- **`(i+1, 0)`**: the squared part picks up a factor, the linear part is empty. -/
public theorem mShapeR_insert_succ_zero {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (x i : ℕ) (hx : x ∉ S) :
    mShapeR w (insert x S) (i + 1) 0
      = mShapeR w S (i + 1) 0 + (w x) ^ 2 * mShapeR w S i 0 := by
  rw [mShapeR_zero_right_R, mShapeR_zero_right_R, mShapeR_zero_right_R]
  rw [Finset.powersetCard_succ_insert hx i]
  have hdisj : Disjoint (S.powersetCard (i + 1)) ((S.powersetCard i).image (insert x)) :=
    Finset.disjoint_left.mpr (fun a ha hz => by
      simp only [Finset.mem_image, Finset.mem_powersetCard] at hz
      obtain ⟨t, _, rfl⟩ := hz
      exact hx ((Finset.mem_powersetCard.mp ha).1 (Finset.mem_insert_self x t)))
  rw [Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
    intro A' hA'
    exact Finset.prod_insert (fun h => hx ((Finset.mem_powersetCard.mp hA').1 h))
  · intro p hp q hq h
    have h1 : x ∉ p := fun h => hx ((Finset.mem_powersetCard.mp hp).1 h)
    have h3 : x ∉ q := fun h => hx ((Finset.mem_powersetCard.mp hq).1 h)
    rw [← Finset.erase_insert h1, h, Finset.erase_insert h3]

/-- **`(0, b+1)`**: the linear part picks up a factor, the squared part is empty. -/
public theorem mShapeR_insert_zero_succ {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (x b : ℕ) (hx : x ∉ S) :
    mShapeR w (insert x S) 0 (b + 1)
      = mShapeR w S 0 (b + 1) + (w x) * mShapeR w S 0 b := by
  rw [mShapeR_zero_left_R, mShapeR_zero_left_R, mShapeR_zero_left_R]
  rw [Finset.powersetCard_succ_insert hx b]
  have hdisj : Disjoint (S.powersetCard (b + 1)) ((S.powersetCard b).image (insert x)) :=
    Finset.disjoint_left.mpr (fun a ha hz => by
      simp only [Finset.mem_image, Finset.mem_powersetCard] at hz
      obtain ⟨t, _, rfl⟩ := hz
      exact hx ((Finset.mem_powersetCard.mp ha).1 (Finset.mem_insert_self x t)))
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · have hprod : ∀ B' ∈ S.powersetCard b, (insert x B').prod w = (w x) * (B'.prod w) :=
      fun B' hB' => Finset.prod_insert (fun h => hx ((Finset.mem_powersetCard.mp hB').1 h))
    rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
  · intro p hp q hq h
    have h1 : x ∉ p := fun h => hx ((Finset.mem_powersetCard.mp hp).1 h)
    have h3 : x ∉ q := fun h => hx ((Finset.mem_powersetCard.mp hq).1 h)
    rw [← Finset.erase_insert h1, h, Finset.erase_insert h3]

/-- **`(0, 0)`**: only `k = 1` reaches this, and both sides are `1`. -/
public theorem mShapeR_insert_zero_zero {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (x : ℕ) :
    mShapeR w (insert x S) 0 0 = mShapeR w S 0 0 := by
  rw [mShapeR_zero_right_R, mShapeR_zero_right_R]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]

/-- **The companion weight `v_k`**: `w_k` with the linear exponent one less and the sum one term shorter. -/
public noncomputable def capstoneV {R : Type*} [CommSemiring R] (w : ℕ → R) (S : Finset ℕ) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (k - 1), (catalan (k - 1 - j) : R) * mShapeR w S j (2 * (k - 1 - j) - 1)

public theorem capstoneV_zero {R : Type*} [CommSemiring R] (w : ℕ → R) (S : Finset ℕ) :
    capstoneV w S 0 = 0 := by
  simp [capstoneV]

public theorem capstoneV_one {R : Type*} [CommSemiring R] (w : ℕ → R) (S : Finset ℕ) :
    capstoneV w S 1 = 0 := by
  simp [capstoneV]

/-- **`I = 0`**: `x` is linear, so `w_{k+1}`'s leading term splits into a `w_{k+1}(S)` term and a `v_{k+1}(S)` term. -/
public theorem cwTerm_zero {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (x k : ℕ) (hx : x ∉ S) (hk : 1 ≤ k) :
    mShapeR w (insert x S) 0 (2 * k)
      = mShapeR w S 0 (2 * k) + (w x) * mShapeR w S 0 (2 * k - 1) := by
  conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 from by omega]
  rw [mShapeR_insert_zero_succ w S x (2 * k - 1) hx]
  rw [show 2 * k - 1 + 1 = 2 * k from by omega]

/-- **`1 ≤ I ≤ k−1`**: all three roles of `x` appear. -/
public theorem cwTerm_mid {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (x k J : ℕ) (hx : x ∉ S) (hJ : J < k - 1) :
    mShapeR w (insert x S) (J + 1) (2 * (k - (J + 1)))
      = mShapeR w S (J + 1) (2 * (k - (J + 1)))
        + (w x) ^ 2 * mShapeR w S J (2 * (k - (J + 1)))
        + (w x) * mShapeR w S (J + 1) (2 * (k - (J + 1)) - 1) := by
  conv_lhs => rw [show 2 * (k - (J + 1)) = (2 * (k - (J + 1)) - 1) + 1 from by omega]
  rw [mShapeR_insert_succ_succ w S x J (2 * (k - (J + 1)) - 1) hx]
  rw [show 2 * (k - (J + 1)) - 1 + 1 = 2 * (k - (J + 1)) from by omega]

/-- **`I = k`**: `x` cannot be linear, so only the squared term survives. -/
public theorem cwTerm_last {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (x k : ℕ) (hx : x ∉ S) (hk : 1 ≤ k) :
    mShapeR w (insert x S) k 0
      = mShapeR w S k 0 + (w x) ^ 2 * mShapeR w S (k - 1) 0 := by
  conv_lhs => rw [show k = (k - 1) + 1 from by omega]
  rw [mShapeR_insert_succ_zero w S x (k - 1) hx]
  rw [show k - 1 + 1 = k from by omega]

/-- **Elementary symmetric function over an arbitrary finite set.** `esymmSub` is the `U = range h` case. -/
public noncomputable def esymmFinR {R : Type*} [CommSemiring R] (g : ℕ → R) (U : Finset ℕ) (k : ℕ) : R :=
  ∑ C ∈ U.powersetCard k, C.prod g

/-- `E_k` on `insert x U`: each `k`-subset either contains `x` or does not. -/
public theorem esymmFinR_insert {R : Type*} [CommSemiring R]
    (g : ℕ → R) (U : Finset ℕ) (x k : ℕ) (hx : x ∉ U) :
    esymmFinR g (insert x U) (k + 1) = esymmFinR g U (k + 1) + (g x) * esymmFinR g U k := by
  simp only [esymmFinR]
  rw [Finset.powersetCard_succ_insert hx k]
  have hdisj : Disjoint (U.powersetCard (k + 1)) ((U.powersetCard k).image (insert x)) :=
    Finset.disjoint_left.mpr (fun a ha hz => by
      simp only [Finset.mem_image, Finset.mem_powersetCard] at hz
      obtain ⟨t, _, rfl⟩ := hz
      exact hx ((Finset.mem_powersetCard.mp ha).1 (Finset.mem_insert_self x t)))
  rw [Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
    intro B' hB'
    exact Finset.prod_insert (fun h => hx ((Finset.mem_powersetCard.mp hB').1 h))
  · intro p hp q hq h
    have h1 : x ∉ p := fun h => hx ((Finset.mem_powersetCard.mp hp).1 h)
    have h3 : x ∉ q := fun h => hx ((Finset.mem_powersetCard.mp hq).1 h)
    rw [← Finset.erase_insert h1, h, Finset.erase_insert h3]

/-- **The split identity**, with `b` and `k` quantified inside so the `U`-induction has both the `k` and `k−1` cases available. -/
public theorem esymmFinR_split {R : Type*} [CommSemiring R] (g : ℕ → R) (U : Finset ℕ) :
    ∀ b k : ℕ,
      (∑ B ∈ U.powersetCard b, (B.prod g) * esymmFinR g (U \ B) k)
        = ((b + k).choose k : ℕ) * esymmFinR g U (b + k) := by
  induction U using Finset.induction_on with
  | empty =>
    intro b k
    rcases b with _ | b
    · simp [esymmFinR]
    · rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp only [esymmFinR, Finset.powersetCard_eq_empty.mpr
        (show (∅ : Finset ℕ).card < b + 1 + k from by simp)]
      simp
  | insert x U hx ih =>
    intro b k
    rcases b with _ | b
    · -- b = 0: the only 0-subset is the empty set, so both sides collapse
      simp only [esymmFinR]
      simp
    rcases k with _ | k
    · -- k = 0: E_0 is identically 1
      simp only [esymmFinR]
      simp
    -- main case: b+1 and k+1
    simp only [esymmFinR]
    rw [Finset.powersetCard_succ_insert hx b]
    have hdisj : Disjoint (U.powersetCard (b + 1)) ((U.powersetCard b).image (insert x)) :=
      Finset.disjoint_left.mpr (fun a ha hz => by
        simp only [Finset.mem_image, Finset.mem_powersetCard] at hz
        obtain ⟨t, _, rfl⟩ := hz
        exact hx ((Finset.mem_powersetCard.mp ha).1 (Finset.mem_insert_self x t)))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · -- first part: B ⊆ U, so `(insert x U) \ B = insert x (U \ B)`
      have h1 : ∀ B ∈ U.powersetCard (b + 1),
          (B.prod g) * (∑ C ∈ ((insert x U) \ B).powersetCard (k + 1), C.prod g)
            = (B.prod g) * (∑ C ∈ (U \ B).powersetCard (k + 1), C.prod g)
              + (g x) * ((B.prod g) * ∑ C ∈ (U \ B).powersetCard k, C.prod g) := by
        intro B hB
        have hBU : B ⊆ U := (Finset.mem_powersetCard.mp hB).1
        have hxB : x ∉ B := fun h => hx (hBU h)
        rw [insert_sdiff_of_not_mem hxB]
        have key : (∑ C ∈ (insert x (U \ B)).powersetCard (k + 1), C.prod g)
            = (∑ C ∈ (U \ B).powersetCard (k + 1), C.prod g)
              + (g x) * ∑ C ∈ (U \ B).powersetCard k, C.prod g := by
          have hfold := esymmFinR_insert g (U \ B) x k (fun h => hx (Finset.mem_sdiff.mp h).1)
          simpa only [esymmFinR] using hfold
        rw [key]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.mul_sum]
      -- second part: B = insert x B'
      have h2 : ∀ B' ∈ U.powersetCard b,
          ((insert x B').prod g) * (∑ C ∈ ((insert x U) \ (insert x B')).powersetCard (k + 1), C.prod g)
            = (g x) * ((B'.prod g) * ∑ C ∈ (U \ B').powersetCard (k + 1), C.prod g) := by
        intro B' hB'
        have hxB' : x ∉ B' := fun h => hx ((Finset.mem_powersetCard.mp hB').1 h)
        rw [insert_sdiff_insert_self hx, Finset.prod_insert hxB']
        ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      -- now match against the two induction hypotheses and Pascal
      rw [← Finset.mul_sum]
      have ih1 := ih (b + 1) (k + 1)
      have ih2 := ih (b + 1) k
      have ih3 := ih b (k + 1)
      simp only [esymmFinR] at ih1 ih2 ih3 ⊢
      rw [ih1, ih2, ih3]
      -- the right side still carries `E(insert x U)`; expand it back
      have hU : (∑ i ∈ (insert x U).powersetCard (b + k + 2), i.prod g)
          = (∑ i ∈ U.powersetCard (b + k + 2), i.prod g)
            + (g x) * ∑ i ∈ U.powersetCard (b + k + 1), i.prod g := by
        have hfold := esymmFinR_insert g U x (b + k + 1) hx
        simpa only [esymmFinR] using hfold
      rw [show b + 1 + (k + 1) = b + k + 2 from by omega]
      -- the constant is inside the right-hand sum; pull it out before expanding
      rw [← Finset.mul_sum]
      rw [hU]
      -- Pascal: C(b+k+2, k+1) = C(b+k+1, k) + C(b+k+1, k+1)
      rw [show b + 1 + k = b + k + 1 from by omega,
        show b + (k + 1) = b + k + 1 from by omega,
        Nat.choose_succ_succ (b + k + 1) k]
      push_cast
      ring
    · intro p hp q hq h
      have h1 : x ∉ p := fun h => hx ((Finset.mem_powersetCard.mp hp).1 h)
      have h3 : x ∉ q := fun h => hx ((Finset.mem_powersetCard.mp hq).1 h)
      rw [← Finset.erase_insert h1, h, Finset.erase_insert h3]

/-- **The `λ²` half of lemma 4**, over ordered pairs. -/
public theorem mShapeR_pair_sq {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ S, ∑ e ∈ S.erase a, (w a) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
      = ((i + 1 : ℕ) : R) * (((S.card - 1 - i - b : ℕ) : R)) * mShapeR w S (i + 1) b := by
  -- lemma 2 on the inner sum, with the square pulled out
  have h1 : ∀ a ∈ S,
      (∑ e ∈ S.erase a, (w a) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
        = (w a) ^ 2 * ((((S.erase a).card - i - b : ℕ) : R) * mShapeR w (S.erase a) i b) := by
    intro a _
    rw [← Finset.mul_sum, mShapeR_sum_erase]
  rw [Finset.sum_congr rfl h1]
  -- `(S.erase a).card = S.card - 1` independently of `a`, so the coefficient leaves the sum
  have h2 : ∀ a ∈ S, (((S.erase a).card - i - b : ℕ) : R) = (((S.card - 1 - i - b : ℕ) : R)) := by
    intro a ha
    rw [Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl (fun a ha => by rw [h2 a ha])]
  -- commute the (now constant) coefficient out of the summand, then out of the sum
  have h3 : ∀ a ∈ S,
      (w a) ^ 2 * ((((S.card - 1 - i - b : ℕ) : R)) * mShapeR w (S.erase a) i b)
        = (((S.card - 1 - i - b : ℕ) : R)) * ((w a) ^ 2 * mShapeR w (S.erase a) i b) := by
    intro a _
    ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
  -- lemma 1 on what is left
  rw [mShapeR_sq_sum_erase]
  push_cast
  ring

/-- **The `λ_aλ_b` half of lemma 4**, over ordered pairs: lemma 3 applied twice. -/
public theorem mShapeR_pair_mul {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ S, ∑ e ∈ S.erase a, (w a) * (w e) * mShapeR w ((S.erase a).erase e) i b)
      = (((b + 2) * (b + 1) : ℕ) : R) * mShapeR w S i (b + 2) := by
  -- lemma 3 on the inner sum, with `(w a)` pulled out
  have h1 : ∀ a ∈ S,
      (∑ e ∈ S.erase a, (w a) * (w e) * mShapeR w ((S.erase a).erase e) i b)
        = (w a) * (((b + 1 : ℕ) : R) * mShapeR w (S.erase a) i (b + 1)) := by
    intro a _
    have hc : ∀ e ∈ S.erase a,
        (w a) * (w e) * mShapeR w ((S.erase a).erase e) i b
          = (w a) * ((w e) * mShapeR w ((S.erase a).erase e) i b) := by
      intro e _
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, mShapeR_mul_sum_erase]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1]
  -- the coefficient `(b+1)` is constant, so it leaves the outer sum, and lemma 3 applies again
  have h3 : ∀ a ∈ S,
      (w a) * (((b + 1 : ℕ) : R) * mShapeR w (S.erase a) i (b + 1))
        = (((b + 1 : ℕ) : R)) * ((w a) * mShapeR w (S.erase a) i (b + 1)) := by
    intro a _
    ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, mShapeR_mul_sum_erase]
  push_cast
  ring

/-- **The swapped `λ²` half**: `(w e)²` in place of `(w a)²`, same closed form. -/
public theorem mShapeR_pair_sq_swapped {R : Type*} [CommSemiring R]
    (w : ℕ → R) (S : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ S, ∑ e ∈ S.erase a, (w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
      = ((i + 1 : ℕ) : R) * (((S.card - 1 - i - b : ℕ) : R)) * mShapeR w S (i + 1) b := by
  -- lemma 1 on each inner sum (it is `mShapeR_sq_sum_erase` at `S.erase a`)
  have h1 : ∀ a ∈ S,
      (∑ e ∈ S.erase a, (w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
        = ((i + 1 : ℕ) : R) * mShapeR w (S.erase a) (i + 1) b := by
    intro a _
    simpa only [Nat.cast_add, Nat.cast_one] using mShapeR_sq_sum_erase w (S.erase a) i b
  rw [Finset.sum_congr rfl h1]
  -- the coefficient `(i+1)` is constant, so it leaves the outer sum
  rw [← Finset.mul_sum, mShapeR_sum_erase]
  -- lemma 2 produces `S.card − (i+1) − b`; the statement has `S.card − 1 − i − b`
  rw [show S.card - (i + 1) - b = S.card - 1 - i - b from by omega]
  ring

public theorem mShapeR_pair_lemma {R : Type*} [CommRing R]
    (w : ℕ → R) (S : Finset ℕ) (i b : ℕ) :
    (∑ a ∈ S, ∑ e ∈ S.erase a, (w a - w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
      = 2 * (((i + 1 : ℕ) : R) * (((S.card - 1 - i - b : ℕ) : R)) * mShapeR w S (i + 1) b)
        + (-2) * ((((b + 2) * (b + 1) : ℕ) : R) * mShapeR w S i (b + 2)) := by
  -- expand each summand into three parts, all with `+`, so no subtraction split is needed
  have hinner : ∀ a ∈ S,
      (∑ e ∈ S.erase a, (w a - w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
        = (∑ e ∈ S.erase a, (w a) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
          + (∑ e ∈ S.erase a, (w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b)
          + (∑ e ∈ S.erase a, (-2) * ((w a) * (w e) * mShapeR w ((S.erase a).erase e) i b)) := by
    intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- collapse the first two sums to their closed forms
  rw [mShapeR_pair_sq w S i b, mShapeR_pair_sq_swapped w S i b]
  -- the third: extract `(-2)` per binder (`intro` first, else `rw` cannot reach), then lift
  have h3 : ∀ x ∈ S,
      (∑ e ∈ S.erase x, (-2) * ((w x) * (w e) * mShapeR w ((S.erase x).erase e) i b))
        = (-2) * (∑ e ∈ S.erase x, (w x) * (w e) * mShapeR w ((S.erase x).erase e) i b) := by
    intro x _
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, mShapeR_pair_mul w S i b]
  ring

/-- **The ordered/unordered bridge.** For symmetric `f`, the ordered sum over distinct pairs is twice the `a < e` sum. -/
public theorem sum_erase_eq_two_mul_sum_lt {R : Type*} [CommSemiring R]
    (f : ℕ → ℕ → R) (hf : ∀ a b, f a b = f b a) (S : Finset ℕ) :
    (∑ a ∈ S, ∑ e ∈ S.erase a, f a e)
      = 2 * (∑ a ∈ S, ∑ e ∈ S.filter (fun e => a < e), f a e) := by
  -- Step 1: split each inner sum into the elements below `a` and the elements above
  have hsplit : ∀ a ∈ S,
      (∑ e ∈ S.erase a, f a e)
        = (∑ e ∈ S.filter (fun e => e < a), f a e)
          + (∑ e ∈ S.filter (fun e => a < e), f a e) := by
    intro a ha
    have hdisj : Disjoint (S.filter (fun e => e < a)) (S.filter (fun e => a < e)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      omega
    have hunion : S.filter (fun e => e < a) ∪ S.filter (fun e => a < e) = S.erase a := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact ⟨by omega, h⟩
      · rintro ⟨hne, hmem⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hmem, h⟩
        · exact Or.inr ⟨hmem, h⟩
    rw [← hunion, Finset.sum_union hdisj]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Step 2: the "below" half equals the "above" half
  have hbelow : (∑ a ∈ S, ∑ e ∈ S.filter (fun e => e < a), f a e)
      = (∑ a ∈ S, ∑ e ∈ S.filter (fun e => a < e), f a e) := by
    -- both halves are `if`-guarded sums over `S x S`, so `sum_comm` does the work
    have hl : (∑ a ∈ S, ∑ e ∈ S.filter (fun e => e < a), f a e)
        = ∑ a ∈ S, ∑ e ∈ S, if e < a then f a e else 0 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_filter]
    have hr : (∑ a ∈ S, ∑ e ∈ S.filter (fun e => a < e), f a e)
        = ∑ a ∈ S, ∑ e ∈ S, if a < e then f a e else 0 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_filter]
    rw [hl, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : e < a
    · simp only [h, if_true, hf]
    · simp only [h, if_false, by omega]
  rw [hbelow]
  ring

/-- **Exchange lemma**: an independent `T`-sum commutes out of the `a < e` pair sum. -/
public theorem sum_lt_sum_comm {R : Type*} [CommSemiring R]
    (S T : Finset ℕ) (g : ℕ → ℕ → ℕ → R) :
    (∑ a ∈ S, ∑ e ∈ S.filter (fun e => a < e), ∑ j ∈ T, g a e j)
      = ∑ j ∈ T, ∑ a ∈ S, ∑ e ∈ S.filter (fun e => a < e), g a e j := by
  -- inner swap first: for fixed `a` the `e`-set does not mention `j`
  have h1 : ∀ a ∈ S,
      (∑ e ∈ S.filter (fun e => a < e), ∑ j ∈ T, g a e j)
        = ∑ j ∈ T, ∑ e ∈ S.filter (fun e => a < e), g a e j := by
    intro a _
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl h1]
  -- now the outer swap is between two independent finsets
  exact Finset.sum_comm

/-- **The exponent `v_k` uses at Catalan index `j`.** -/
public def vExp (k j : ℕ) : ℕ := 2 * (k - 1 - j) - 1

/-- The weight of a pair under the squared-difference kernel, symmetric in the two indices. -/
private theorem pairSq_symm {R : Type*} [CommRing R] (w : ℕ → R) (S : Finset ℕ) (i b : ℕ)
    (a e : ℕ) :
    (w a - w e) ^ 2 * mShapeR w ((S.erase a).erase e) i b
      = (w e - w a) ^ 2 * mShapeR w ((S.erase e).erase a) i b := by
  rw [show (S.erase e).erase a = (S.erase a).erase e from by
    ext x; simp only [Finset.mem_erase]; tauto]
  ring

public theorem x1_reduction {R : Type*} [CommRing R]
    (w : ℕ → R) (S : Finset ℕ) (k : ℕ) :
    2 * (∑ a ∈ S, ∑ e ∈ S.filter (fun e => a < e),
          (w a - w e) ^ 2 * capstoneV w ((S.erase a).erase e) k)
      = ∑ j ∈ Finset.range (k - 1), (catalan (k - 1 - j) : R) *
          (2 * (((j + 1 : ℕ) : R) * (((S.card - 1 - j - vExp k j : ℕ) : R))
                * mShapeR w S (j + 1) (vExp k j))
           + (-2) * ((((vExp k j + 2) * (vExp k j + 1) : ℕ) : R)
                * mShapeR w S j (vExp k j + 2))) := by
  -- unfold `capstoneV` and pull the pair weight and the Catalan weight inside its `Σ_j`
  have hstep1 : ∀ a e,
      (w a - w e) ^ 2 * capstoneV w ((S.erase a).erase e) k
        = ∑ j ∈ Finset.range (k - 1), (w a - w e) ^ 2 *
            ((catalan (k - 1 - j) : R) * mShapeR w ((S.erase a).erase e) j (vExp k j)) := by
    intro a e
    rw [capstoneV, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show (w a - w e) ^ 2 * ((catalan (k - 1 - j) : R) * mShapeR w ((S.erase a).erase e) j (2 * (k - 1 - j) - 1))
        = (w a - w e) ^ 2 * ((catalan (k - 1 - j) : R) * mShapeR w ((S.erase a).erase e) j (vExp k j))
    rw [vExp]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun e _ => hstep1 a e))]
  -- exchange `Σ_j` out of the pair sum
  rw [sum_lt_sum_comm S (Finset.range (k - 1))
    (fun a e j => (w a - w e) ^ 2 * ((catalan (k - 1 - j) : R) * mShapeR w ((S.erase a).erase e) j (vExp k j)))]
  -- move the overall `2` inside
  rw [Finset.mul_sum]
  -- now work one `j` at a time
  refine Finset.sum_congr rfl (fun j hj => ?_)
  -- pull the Catalan weight out of the pair sum
  have hc : ∀ a e,
      (w a - w e) ^ 2 * ((catalan (k - 1 - j) : R) * mShapeR w ((S.erase a).erase e) j (vExp k j))
        = (catalan (k - 1 - j) : R) *
            ((w a - w e) ^ 2 * mShapeR w ((S.erase a).erase e) j (vExp k j)) := by
    intro a e
    ring
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun e _ => hc a e))]
  -- pull the Catalan weight out of the inner sum: `intro` first, else `rw` cannot reach
  -- under the binder (`S.filter (a < ·)` mentions `a`) — `-000694`'s lesson
  have hc2 : ∀ x ∈ S,
      (∑ e ∈ S.filter (fun e => x < e),
          (catalan (k - 1 - j) : R) * ((w x - w e) ^ 2 * mShapeR w ((S.erase x).erase e) j (vExp k j)))
        = (catalan (k - 1 - j) : R) *
            (∑ e ∈ S.filter (fun e => x < e),
              (w x - w e) ^ 2 * mShapeR w ((S.erase x).erase e) j (vExp k j)) := by
    intro x _
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl hc2, ← Finset.mul_sum]
  -- expose `2 · (Σ_{a<e} …)` so the bridge can consume it
  rw [show ∀ Y : R, 2 * ((catalan (k - 1 - j) : R) * Y)
      = (catalan (k - 1 - j) : R) * (2 * Y) from fun Y => by ring]
  rw [← sum_erase_eq_two_mul_sum_lt
    (fun a e => (w a - w e) ^ 2 * mShapeR w ((S.erase a).erase e) j (vExp k j))
    (fun a e => pairSq_symm w S j (vExp k j) a e) S]
  rw [mShapeR_pair_lemma w S j (vExp k j)]

end Von
