module

public import Von.SetTheory.EncInclusion

set_option autoImplicit false

/-!
# The numerals carry a lattice copy of `ℕ`

The numerals `vNum n = {0, …, n−1}` are the finite von Neumann ordinals. This module records **which arithmetic the ordinary set
operations compute on them**:

    vNum_subset_iff  :  vNum m ⊆ vNum n  ↔  m ≤ n
    vNum_union       :  vNum m ∪ vNum n  =  vNum (max m n)
    vNum_inter       :  vNum m ∩ vNum n  =  vNum (min m n)
    vNum_iterate_succ :  (insert · ·)^[k] (vNum n)  =  vNum (n + k)

So `(ℕ, ≤, max, min)` embeds into `(HF, ⊆, ∪, ∩)` *on the numeral family*, exactly: the join is the larger numeral, the meet the
smaller.

**Addition is different in kind.** There is no binary set operation among `∪, ∩, \` computing `+` on numerals — `∪` gives `max`,
not `+`. Addition is realised only by **iterating the successor** `x ↦ insert x x`, which is what `vNum_iterate_succ` says. That
asymmetry is the point of the module: `max` and `min` are *binary* set operations, `+` is not, and the numerals therefore carry a
lattice embedding rather than an arithmetic one. (The arithmetic that *is* realised by set operations is cardinal arithmetic:
`|vNum m| = m`, and `∪`, `∩`, `×` realise `max`, `min`, product on those cardinalities.)

No novelty is claimed: this is the standard behaviour of the von Neumann ordinals, stated in the library's own vocabulary so that
the numerals can be manipulated by set operations without unfolding them.
-/

open ZFSet Classical
universe u

namespace Von

/-- **The numerals are nested according to `≤`, and only according to it.** -/
public theorem vNum_subset_iff (m n : ℕ) : vNum.{u} m ⊆ vNum.{u} n ↔ m ≤ n := by
  classical
  constructor
  · intro hsub
    by_contra hlt
    rw [Nat.not_le] at hlt
    have hmem : vNum.{u} n ∈ vNum.{u} m := (vNum_mem_iff m (vNum n)).mpr ⟨n, hlt, rfl⟩
    have := hsub hmem
    exact ZFSet.mem_irrefl (vNum n) this
  · intro hle
    exact vNum_mono m n hle

/-- **Union of numerals is the larger one.** -/
public theorem vNum_union (m n : ℕ) :
    vNum.{u} m ∪ vNum.{u} n = vNum.{u} (max m n) := by
  classical
  ext x
  rw [ZFSet.mem_union, vNum_mem_iff, vNum_mem_iff, vNum_mem_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, lt_of_lt_of_le hi (le_max_left _ _), rfl⟩
    · exact ⟨j, lt_of_lt_of_le hj (le_max_right _ _), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases h : k < m
    · exact Or.inl ⟨k, h, rfl⟩
    · refine Or.inr ⟨k, ?_, rfl⟩
      have hmk : m ≤ k := Nat.le_of_not_lt h
      rcases le_total m n with hmn | hmn
      · rwa [max_eq_right hmn] at hk
      · rw [max_eq_left hmn] at hk
        omega

/-- **Intersection of numerals is the smaller one.** -/
public theorem vNum_inter (m n : ℕ) :
    vNum.{u} m ∩ vNum.{u} n = vNum.{u} (min m n) := by
  classical
  ext x
  constructor
  · intro hx
    rw [ZFSet.mem_inter] at hx
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨i, hi, rfl⟩ := (vNum_mem_iff m x).mp h1
    obtain ⟨j, hj, heq⟩ := (vNum_mem_iff n (vNum i)).mp h2
    have hij : i = j := vNum_injective heq
    have hjn : i < n := by rw [hij]; exact hj
    exact (vNum_mem_iff (min m n) (vNum i)).mpr ⟨i, lt_min hi hjn, rfl⟩
  · intro hx
    obtain ⟨k, hk, rfl⟩ := (vNum_mem_iff (min m n) x).mp hx
    rw [ZFSet.mem_inter]
    exact ⟨(vNum_mem_iff m (vNum k)).mpr ⟨k, lt_of_lt_of_le hk (min_le_left _ _), rfl⟩,
           (vNum_mem_iff n (vNum k)).mpr ⟨k, lt_of_lt_of_le hk (min_le_right _ _), rfl⟩⟩

/-- **Addition is iteration of the successor.**  `k` set-theoretic successors applied to `vNum n` give `vNum (n + k)`; no binary
set operation computes `+` on numerals (`vNum_union` computes `max` instead). -/
public theorem vNum_iterate_succ : ∀ (k n : ℕ),
    (fun x : ZFSet.{u} => insert x x)^[k] (vNum.{u} n) = vNum.{u} (n + k) := by
  intro k
  induction k with
  | zero =>
    intro n
    rfl
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    rw [show insert (vNum.{u} n) (vNum.{u} n) = vNum.{u} (n + 1) from rfl]
    rw [ih (n + 1)]
    congr 1
    omega

/-- **Set difference of nested numerals is empty** when the larger index is subtracted from the smaller. -/
public theorem vNum_diff_eq_empty {m n : ℕ} (h : m ≤ n) :
    vNum.{u} m \ vNum.{u} n = (∅ : ZFSet.{u}) := by
  classical
  ext x
  rw [ZFSet.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact (h2 ((vNum_subset_iff m n).mpr h h1)).elim
  · intro hx
    exact absurd hx (ZFSet.notMem_empty x)

/-- Subtracting nothing changes nothing. -/
public theorem vNum_diff_empty (m : ℕ) :
    vNum.{u} m \ (∅ : ZFSet.{u}) = vNum.{u} m := by
  classical
  ext x
  rw [ZFSet.mem_sdiff]
  simp

/-- **The numerals are not a sublattice**: `vNum m \ vNum n` is a numeral only in the degenerate cases `n = 0` (nothing removed) and
`m ≤ n` (everything removed).  For `0 < n < m` the difference is a *non-initial* interval of numerals — it contains `vNum n` but not
`vNum 0` — and no numeral has that shape.  This is the complement failure of `VON-C-000145`'s lattice embedding, and the missing
complement is exactly an interval ('s object). -/
public theorem vNum_diff_numeral_iff {m n : ℕ} :
    (∃ k : ℕ, vNum.{u} m \ vNum.{u} n = vNum.{u} k) ↔ n = 0 ∨ m ≤ n := by
  classical
  constructor
  · rintro ⟨k, hk⟩
    by_contra h
    rw [not_or, not_le] at h
    obtain ⟨hn, hnm⟩ := h
    -- `vNum n` survives the difference, so the difference is nonempty
    have hmem : vNum.{u} n ∈ vNum.{u} m \ vNum.{u} n := by
      rw [ZFSet.mem_sdiff]
      exact ⟨(vNum_mem_iff m (vNum n)).mpr ⟨n, hnm, rfl⟩, ZFSet.mem_irrefl (vNum n)⟩
    have hnonempty : vNum.{u} k ≠ (∅ : ZFSet.{u}) := by
      rw [← hk]
      intro hnil
      rw [hnil] at hmem
      exact ZFSet.notMem_empty _ hmem
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · exact absurd (by rw [h0]; rfl : vNum.{u} k = (∅ : ZFSet.{u})) hnonempty
      · exact hpos
    -- but `vNum 0` is in `vNum k` and not in the difference
    have h0k : vNum.{u} 0 ∈ vNum.{u} k := (vNum_mem_iff k (vNum 0)).mpr ⟨0, hkpos, rfl⟩
    rw [← hk] at h0k
    rw [ZFSet.mem_sdiff] at h0k
    exact h0k.2 ((vNum_mem_iff n (vNum 0)).mpr ⟨0, Nat.pos_of_ne_zero hn, rfl⟩)
  · rintro (rfl | h)
    · exact ⟨m, by rw [show vNum.{u} 0 = (∅ : ZFSet.{u}) from rfl, vNum_diff_empty m]⟩
    · exact ⟨0, by rw [vNum_diff_eq_empty h]; rfl⟩

end Von
