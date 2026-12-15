module

public import Von.SetTheory.HF
public import Von.SetTheory.RankTower
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Realising a finite relation as membership

Given a decidable relation `adj` on `ℕ`, build the hereditarily finite sets

    Von.build adj i  =  { build adj j : j < i, adj j i }

by strong recursion on `i`. This is the construction that turns an auxiliary structure into a material set: the index order
supplies well-foundedness, and adjacency supplies the members.

* `build_mem_iff` — membership is "an earlier adjacent index with the same set" (no injectivity needed)
* `build_hf` — every constructed set is hereditarily finite
* `build_injective` — along a path (`adj i (i+1)` for all `i`) the family is pairwise distinct
* `build_mem_iff_of_path` — **adjacency is membership**: `build k ∈ build i ↔ k < i ∧ adj k i`

These are the ingredients of the published theorem *every graph with a Hamiltonian path is a set graph*
(Omodeo–Policriti–Tomescu, *On Sets and Graphs*, 2017, ch. 4); the graph-theoretic packaging is task and is not
included here. No novelty is claimed for the construction itself.
-/

open ZFSet Classical
universe u

namespace Von

/-- The set attached to index `i`: its members are the sets attached to earlier adjacent indices. -/
public noncomputable def build (adj : ℕ → ℕ → Bool) (i : ℕ) : ZFSet.{u} :=
  Nat.strongRec (motive := fun _ => ZFSet.{u}) (fun i ih =>
    ZFSet.ofFinset ((((Finset.range i).filter (fun j => adj j i)).attach).image
      (fun p => ih p.1 (Finset.mem_range.mp (Finset.mem_filter.mp p.2).1)))) i

/-- The material set of an empty finset is empty. -/
public theorem ofFinset_empty : ZFSet.ofFinset (∅ : Finset ZFSet.{u}) = ∅ := by
  ext z
  rw [ZFSet.mem_ofFinset]
  simp

/-- **`build adj 0 = ∅`**: nothing precedes index `0`. -/
public theorem build_zero (adj : ℕ → ℕ → Bool) : build adj 0 = (∅ : ZFSet.{u}) := by
  rw [build, Nat.strongRec_eq]
  have hempty : (((Finset.range 0).filter (fun j => adj j 0)).attach).image
      (fun p => Nat.strongRec (motive := fun _ => ZFSet.{u}) (fun i ih =>
        ZFSet.ofFinset ((((Finset.range i).filter (fun j => adj j i)).attach).image
          (fun p => ih p.1 (Finset.mem_range.mp (Finset.mem_filter.mp p.2).1)))) p.1) = ∅ := by
    simp
  rw [hempty, ofFinset_empty]

/-- **Membership characterisation.** `build adj k` is a member of `build adj i` exactly when `k` is an earlier adjacent
index with the same attached set. No injectivity is needed in this form, which is why it comes before the path hypothesis. -/
public theorem build_mem_iff (adj : ℕ → ℕ → Bool) (i : ℕ) (y : ZFSet.{u}) :
    y ∈ build adj i ↔ ∃ k : ℕ, k < i ∧ adj k i = true ∧ build adj k = y := by
  rw [build, Nat.strongRec_eq, ZFSet.mem_ofFinset, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqy⟩
    obtain ⟨hk, hak⟩ := Finset.mem_filter.mp q.2
    exact ⟨q.1, Finset.mem_range.mp hk, hak, hqy⟩
  · rintro ⟨k, hk, hak, hky⟩
    refine ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hak⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact hky

/-- **Every constructed set is hereditarily finite.** -/
public theorem build_hf (adj : ℕ → ℕ → Bool) : ∀ i : ℕ, ZFSet.HF (build adj i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [build, Nat.strongRec_eq]
    refine ZFSet.HF.ofFinset ?_
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨q, _, rfl⟩ := hy
    exact ih q.1 (Finset.mem_range.mp (Finset.mem_filter.mp q.2).1)

/-- **Along a path, the constructed sets are pairwise distinct.** Consecutive adjacency makes `build i` a member of
`build (i+1)`, which separates the values: if `build j = build i` with `j < i`, then `build (i−1) ∈ build i = build j`
forces a smaller index to carry `build (i−1)`, contradicting the induction hypothesis. -/
public theorem build_injective (adj : ℕ → ℕ → Bool) (hpath : ∀ i : ℕ, adj i (i + 1) = true) :
    ∀ i j : ℕ, build adj i = build adj j → i = j := by
  have key : ∀ i : ℕ, ∀ j : ℕ, j < i → build adj j ≠ build adj i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro j hj hji
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact absurd hj (Nat.not_lt_zero j)
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        -- `build m` is a member of `build (m+1)`
        have hmem : build adj m ∈ build adj (m + 1) := by
          rw [build_mem_iff]
          exact ⟨m, Nat.lt_succ_self m, hpath m, rfl⟩
        rw [← hji] at hmem
        obtain ⟨k, hk, _, hkeq⟩ := (build_mem_iff adj j (build adj m)).mp hmem
        exact ih m (Nat.lt_succ_self m) k (by omega) hkeq
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (key j i hlt)
  · exact heq
  · exact absurd hij.symm (key i j hgt)

/-- **Adjacency is membership.** Along a path, the constructed family realises the relation exactly:
`build k ∈ build i ↔ k < i ∧ adj k i`. -/
public theorem build_mem_iff_of_path (adj : ℕ → ℕ → Bool) (hpath : ∀ i : ℕ, adj i (i + 1) = true)
    (i k : ℕ) : build adj k ∈ build adj i ↔ k < i ∧ adj k i = true := by
  constructor
  · intro h
    obtain ⟨k', hk', hak, hkeq⟩ := (build_mem_iff adj i (build adj k)).mp h
    have : k' = k := build_injective adj hpath k' k hkeq
    exact ⟨this ▸ hk', this ▸ hak⟩
  · rintro ⟨hk, hak⟩
    exact (build_mem_iff adj i (build adj k)).mpr ⟨k, hk, hak, rfl⟩


/-- **Undirected membership adjacency**: one of the two sets is a member of the other. -/
public def memAdj (u v : ZFSet.{u}) : Prop := u ∈ v ∨ v ∈ u

/-- Membership adjacency is symmetric. -/
public theorem memAdj_comm (u v : ZFSet.{u}) : memAdj u v ↔ memAdj v u := by
  unfold memAdj
  exact or_comm

/-- Membership adjacency is irreflexive (no set is a member of itself). -/
public theorem not_memAdj_self (u : ZFSet.{u}) : ¬ memAdj u u := by
  unfold memAdj
  intro h
  rcases h with h | h
  · exact absurd (ZFSet.rank_lt_of_mem h) (lt_irrefl _)
  · exact absurd (ZFSet.rank_lt_of_mem h) (lt_irrefl _)

/-- **The undirected graph of the constructed family is the symmetric closure of `adj`.** -/
public theorem build_memAdj (adj : ℕ → ℕ → Bool) (hpath : ∀ i : ℕ, adj i (i + 1) = true)
    (i k : ℕ) :
    memAdj (build adj i) (build adj k) ↔
      ((k < i ∧ adj k i = true) ∨ (i < k ∧ adj i k = true)) := by
  unfold memAdj
  rw [build_mem_iff_of_path adj hpath i k, build_mem_iff_of_path adj hpath k i]
  exact or_comm

/-- Adjacent indices in the constructed family are distinct. -/
public theorem build_memAdj_ne (adj : ℕ → ℕ → Bool)
    {i k : ℕ} (h : memAdj (build adj i) (build adj k)) : i ≠ k := by
  intro hik
  rw [hik] at h
  exact not_memAdj_self _ h


/-- **The complete relation gives the von Neumann numerals.** -/
public theorem build_lt (i : ℕ) :
    build (fun k i => decide (k < i)) i = vNum.{u} i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero =>
      have hzero : vNum.{u} (0 : ℕ) = (∅ : ZFSet.{u}) := rfl
      rw [hzero]
      exact build_zero _
    | succ n =>
      apply ZFSet.ext
      intro y
      constructor
      · intro hy
        obtain ⟨k, hk, -, hky⟩ := (build_mem_iff (fun k i => decide (k < i)) (n + 1) y).mp hy
        have hk' : build (fun k i => decide (k < i)) k = vNum.{u} k := ih k hk
        exact (vNum_mem_iff (n + 1) y).mpr ⟨k, hk, hky.symm.trans hk'⟩
      · intro hy
        obtain ⟨k, hk, hky⟩ := (vNum_mem_iff (n + 1) y).mp hy
        have hk' : build (fun k i => decide (k < i)) k = vNum.{u} k := ih k hk
        exact (build_mem_iff (fun k i => decide (k < i)) (n + 1) y).mpr
          ⟨k, hk, decide_eq_true_eq.mpr hk, by rw [hky, hk']⟩

/-- **The successor relation gives the Zermelo numerals.** -/
public theorem build_pred (i : ℕ) :
    build (fun k i => decide (k + 1 = i)) i = chain.{u} i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero =>
      have hzero : chain.{u} (0 : ℕ) = (∅ : ZFSet.{u}) := rfl
      rw [hzero]
      exact build_zero _
    | succ n =>
      have hstep : ∀ k : ℕ, decide (k + 1 = n + 1) = true → k = n := by
        intro k hk
        have : k + 1 = n + 1 := of_decide_eq_true hk
        omega
      apply ZFSet.ext
      intro y
      constructor
      · intro hy
        obtain ⟨k, -, hadj, hky⟩ := (build_mem_iff (fun k i => decide (k + 1 = i)) (n + 1) y).mp hy
        have hkn : k = n := hstep k hadj
        rw [hkn] at hky
        have hk' : build (fun k i => decide (k + 1 = i)) n = chain.{u} n := ih n (Nat.lt_succ_self n)
        have hy' : y = chain.{u} n := hky.symm.trans hk'
        rw [hy']
        simp [chain]
      · intro hy
        have hy1 : y ∈ ({chain.{u} n} : ZFSet.{u}) := by simpa [chain] using hy
        have hy' : y = chain.{u} n := by simpa using hy1
        have hk' : build (fun k i => decide (k + 1 = i)) n = chain.{u} n := ih n (Nat.lt_succ_self n)
        exact (build_mem_iff (fun k i => decide (k + 1 = i)) (n + 1) y).mpr
          ⟨n, Nat.lt_succ_self n, by simp, by rw [hy', hk']⟩

end Von
