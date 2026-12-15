module

public import Von.SetTheory.NumeralLattice

set_option autoImplicit false

/-!
# The two numeral systems, compared by their set operations

`VON-C-000145` recorded what the set operations compute on the **von Neumann** numerals `vNum n = {0, …, n−1}`: union is `max`,
intersection is `min`, and `⊆` is `≤` (`Von.vNum_subset_iff`). This module does the same for the **Zermelo** numerals
`chain 0 = ∅`, `chain (r+1) = {chain r}` and the answer is the opposite in every respect:

    mem_chain       :  0 < n  →  (x ∈ chain n  ↔  x = chain (n−1))
    chain_injective :  injective
    chain_subset_iff :  chain m ⊆ chain n  ↔  m = 0 ∨ m = n
    chain_union_not_chain :  m ≠ 0 → n ≠ 0 → m ≠ n →  chain m ∪ chain n is never a Zermelo numeral

So for the Zermelo numerals: **`⊆` is not `≤`** (it is equality, with `∅` below everything), the family is closed under *neither* union
nor intersection, and the only structural operation it supports is the singleton successor `x ↦ {x}`.

This is the mathematical content behind `VON-P-010` §8's remark that the two systems are two extremes of the membership graph: the
von Neumann numerals are *nested* (so union and intersection are arithmetic), the Zermelo numerals are *stacked* (so they are not).
The contrast is not about code values — `enc` separates them trivially — but about which operations are natural.
-/

open ZFSet Classical
universe u

namespace Von

/-- The only member of a nonempty Zermelo numeral is its predecessor. -/
public theorem mem_chain {n : ℕ} (hn : 0 < n) (x : ZFSet.{u}) :
    x ∈ chain.{u} n ↔ x = chain.{u} (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 from by omega]
  rw [show chain.{u} ((n - 1) + 1) = {chain.{u} (n - 1)} from rfl, ZFSet.mem_singleton]

/-- The Zermelo numerals are pairwise distinct. -/
public theorem chain_injective : Function.Injective (@chain.{u}) := by
  intro m n hmn
  have h := congrArg ZFSet.rank hmn
  rw [chain_rank, chain_rank, Nat.cast_inj] at h
  exact h

/-- **For the Zermelo numerals, inclusion is not the index order.**  `chain m ⊆ chain n` holds only when `m = n` or `m = 0` —
compare `Von.vNum_subset_iff : vNum m ⊆ vNum n ↔ m ≤ n`. -/
public theorem chain_subset_iff (m n : ℕ) :
    chain.{u} m ⊆ chain.{u} n ↔ m = 0 ∨ m = n := by
  classical
  constructor
  · intro hsub
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact Or.inl hm
    · refine Or.inr ?_
      have hmem : chain.{u} (m - 1) ∈ chain.{u} m := (mem_chain hm _).mpr rfl
      have hnk : chain.{u} (m - 1) ∈ chain.{u} n := hsub hmem
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, show chain.{u} 0 = (∅ : ZFSet.{u}) from rfl] at hnk
        exact absurd hnk (ZFSet.notMem_empty _)
      · have := (mem_chain hn _).mp hnk
        have : m - 1 = n - 1 := chain_injective this
        omega
  · rintro (rfl | rfl)
    · intro x hx
      rw [show chain.{u} 0 = (∅ : ZFSet.{u}) from rfl] at hx
      exact absurd hx (ZFSet.notMem_empty x)
    · exact subset_rfl

/-- **The union of two distinct nonempty Zermelo numerals is never a Zermelo numeral** — the family is closed under neither `∪` nor
`∩`, in contrast with `Von.vNum_union` and `Von.vNum_inter`. -/
public theorem chain_union_not_chain {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n)
    (k : ℕ) : chain.{u} m ∪ chain.{u} n ≠ chain.{u} k := by
  classical
  intro heq
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hm1 : chain.{u} (m - 1) ∈ chain.{u} m := (mem_chain hmpos _).mpr rfl
  have hn1 : chain.{u} (n - 1) ∈ chain.{u} n := (mem_chain hnpos _).mpr rfl
  have hmk : chain.{u} (m - 1) ∈ chain.{u} k := by
    rw [← heq]
    exact ZFSet.mem_union.mpr (Or.inl hm1)
  have hnk : chain.{u} (n - 1) ∈ chain.{u} k := by
    rw [← heq]
    exact ZFSet.mem_union.mpr (Or.inr hn1)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, show chain.{u} 0 = (∅ : ZFSet.{u}) from rfl] at hmk
    exact absurd hmk (ZFSet.notMem_empty _)
  · have e1 : m - 1 = k - 1 := chain_injective ((mem_chain hk _).mp hmk)
    have e2 : n - 1 = k - 1 := chain_injective ((mem_chain hk _).mp hnk)
    exact hmn (by omega)

/-- **The Zermelo intersection row.**  Unlike the union, the intersection of two Zermelo numerals is always *some* Zermelo numeral — but
degenerately: the common one when the indices agree, `∅ = chain 0` otherwise.  So the family is closed under `∩` and not under `∪`,
which is the opposite of the "both are informative" behaviour of the von Neumann numerals (`vNum_union`, `vNum_inter`). -/
public theorem chain_inter_eq (m n : ℕ) :
    chain.{u} m ∩ chain.{u} n = (if m = n then chain.{u} m else (∅ : ZFSet.{u})) := by
  classical
  ext x
  by_cases hmn : m = n
  · rw [if_pos hmn, hmn]
    exact ⟨fun h => (ZFSet.mem_inter.mp h).1, fun h => ZFSet.mem_inter.mpr ⟨h, h⟩⟩
  · rw [if_neg hmn]
    constructor
    · intro hx
      rw [ZFSet.mem_inter] at hx
      obtain ⟨h1, h2⟩ := hx
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, show chain.{u} 0 = (∅ : ZFSet.{u}) from rfl] at h1
        exact ((ZFSet.notMem_empty x) h1).elim
      · rcases Nat.eq_zero_or_pos n with hn | hn
        · rw [hn, show chain.{u} 0 = (∅ : ZFSet.{u}) from rfl] at h2
          exact ((ZFSet.notMem_empty x) h2).elim
        · have e1 : x = chain.{u} (m - 1) := (mem_chain hm x).mp h1
          have e2 : x = chain.{u} (n - 1) := (mem_chain hn x).mp h2
          have hmn1 : m - 1 = n - 1 := chain_injective (e1.symm.trans e2)
          omega
    · intro hx
      exact absurd hx (ZFSet.notMem_empty x)

/-- **Difference of Zermelo numerals.**  Since each nonempty one is a singleton, `\` either returns the left operand (distinct
indices) or nothing (equal indices): there is no informative subtraction. -/
public theorem chain_diff_eq (m n : ℕ) :
    chain.{u} m \ chain.{u} n = (if m = n then (∅ : ZFSet.{u}) else chain.{u} m) := by
  classical
  ext x
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl, ZFSet.mem_sdiff]
    exact ⟨fun h => absurd h.1 h.2, fun h => absurd h (ZFSet.notMem_empty x)⟩
  · rw [if_neg hmn]
    constructor
    · intro hx
      exact (ZFSet.mem_sdiff.mp hx).1
    · intro hx
      rw [ZFSet.mem_sdiff]
      refine ⟨hx, ?_⟩
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, show chain.{u} 0 = (∅ : ZFSet.{u}) from rfl] at hx
        exact absurd hx (ZFSet.notMem_empty x)
      · rcases Nat.eq_zero_or_pos n with hn | hn
        · rw [hn, show chain.{u} 0 = (∅ : ZFSet.{u}) from rfl]
          exact ZFSet.notMem_empty x
        · intro hxn
          have e1 : x = chain.{u} (m - 1) := (mem_chain hm x).mp hx
          have e2 : x = chain.{u} (n - 1) := (mem_chain hn x).mp hxn
          have hd : m - 1 = n - 1 := chain_injective (e1.symm.trans e2)
          omega

/-- **Symmetric difference of Zermelo numerals** is `∅` for equal indices and the union for distinct ones. -/
public theorem chain_sdiff_eq (m n : ℕ) :
    (chain.{u} m \ chain.{u} n) ∪ (chain.{u} n \ chain.{u} m)
      = (if m = n then (∅ : ZFSet.{u}) else chain.{u} m ∪ chain.{u} n) := by
  classical
  by_cases hmn : m = n
  · rw [if_pos hmn]
    rw [hmn, chain_diff_eq n n]
    ext y
    rw [ZFSet.mem_union]
    simp
  · rw [if_neg hmn, chain_diff_eq m n, chain_diff_eq n m, if_neg hmn, if_neg (Ne.symm hmn)]

/-- **No standard binary set operation maps two distinct nonempty Zermelo numerals to a Zermelo numeral.**  Union, difference and
symmetric difference all fail (`chain_union_not_chain`, `chain_diff_eq`, `chain_sdiff_eq`), and intersection only survives
degenerately (`chain_inter_eq`).  This closes the second open question of `VON-P-012` §7 for the four operations listed there. -/
public theorem chain_sdiff_not_chain {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) (k : ℕ) :
    (chain.{u} m \ chain.{u} n) ∪ (chain.{u} n \ chain.{u} m) ≠ chain.{u} k := by
  rw [chain_sdiff_eq, if_neg hmn]
  exact chain_union_not_chain hm hn hmn k

end Von
