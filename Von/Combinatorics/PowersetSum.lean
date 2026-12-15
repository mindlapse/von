module

public import Mathlib

set_option autoImplicit false

/-!
# Summing `2 ^ card` over the subsets of a finset

`∑_{t ⊆ s} 2 ^ |t| = 3 ^ |s|`: each element of `s` contributes one of three states — in `t`, in `s \ t`, or outside — so
the sum counts the three-state assignments.  The proof is the binomial theorem in disguise (induction on `s` with
`Finset.powerset_insert`, the new element doubling the old sum), but the stated form needs no binomial coefficients.

This is the counting half of `VON-C-000276`: over a universe `U`, the number of ordered pairs `x ⊆ y` is `∑_{y ⊆ U} 2 ^ |y|`,
hence `3 ^ |U|` — so in a population of `4 ^ |U|` ordered pairs, inclusion accounts for a fraction `(3 / 4) ^ |U|`.

* `Von.sum_two_pow_card_powerset`
-/

namespace Von

/-- **The general three-state identity.**  Summing `k ^ |t|` over the subsets of `s` gives `(k + 1) ^ |s|`: each element
of `s` is either in the subset, in its complement, or outside `s`, and the base `k` counts the ways to colour the elements of
`s \ t` — for `k = 2` this is the classical three-state count `3 ^ |s|`. 
Stated over an arbitrary commutative semiring, because the identity is used at `k = X` in `ℕ[X]` (`VON-C-000371`), where it
is the step of the chain-profile generating function; the `ℕ` case is the specialisation `R = ℕ`. -/
public theorem sum_pow_card_powerset {α : Type*} [DecidableEq α] {R : Type*} [CommSemiring R]
    (s : Finset α) (k : R) : (s.powerset.sum fun t => k ^ t.card) = (k + 1) ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht ht'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht'
        exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))
      have hinj : ∀ u ∈ s.powerset, ∀ v ∈ s.powerset, insert a u = insert a v → u = v := by
        intro u hu v hv huv
        have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
        have hav : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
        rw [← Finset.erase_insert hau, huv, Finset.erase_insert hav]
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · have hstep : (s.powerset.sum fun u => k ^ (insert a u).card)
            = k * (s.powerset.sum fun u => k ^ u.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro u hu
          have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
          rw [Finset.card_insert_of_notMem hau, pow_succ]
          ring
        rw [hstep, ih, Finset.card_insert_of_notMem ha, pow_succ]
        ring
      · exact hinj

/-- **The three-state identity** (`k = 2`): each element of `s` is in the subset, in the complement, or outside. -/
public theorem sum_two_pow_card_powerset {α : Type*} [DecidableEq α] (s : Finset α) :
    (s.powerset.sum fun t => 2 ^ t.card) = 3 ^ s.card := by
  have h := sum_pow_card_powerset (R := ℕ) s 2
  norm_num at h
  exact h

/-- **The comparable-pair count.**  Over the power set of `s`, the number of ordered pairs `x ⊆ y` is `3 ^ |s|`: group the
pairs by their second coordinate, where `y` contributes exactly `2 ^ |y|` choices of `x`, and apply the three-state identity. -/
public theorem card_subset_pairs {α : Type*} [DecidableEq α] (s : Finset α) :
    ((s.powerset.product s.powerset).filter (fun p => p.1 ⊆ p.2)).card = 3 ^ s.card := by
  rw [Finset.card_filter]
  change (∑ p ∈ s.powerset ×ˢ s.powerset, if p.1 ⊆ p.2 then (1 : ℕ) else 0) = 3 ^ s.card
  rw [Finset.sum_product, Finset.sum_comm]
  have hinner : ∀ y ∈ s.powerset,
      (∑ x ∈ s.powerset, if x ⊆ y then (1 : ℕ) else 0) = 2 ^ y.card := by
    intro y hy
    have hy' : y ⊆ s := Finset.mem_powerset.mp hy
    rw [← Finset.card_filter]
    have hfil : s.powerset.filter (fun x => x ⊆ y) = y.powerset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hy', h⟩⟩
    rw [hfil, Finset.card_powerset]
  rw [Finset.sum_congr rfl hinner]
  exact sum_two_pow_card_powerset s

/-- The number of chains `x₁ ⊆ … ⊆ x_m ⊆ s`, defined recursively rather than as a cardinality of a subtype: a
chain of length `m + 1` in `s` is a last member `t ⊆ s` together with a chain of length `m` in `t`.  This is the
same recursion the experiments use, and it avoids any `Fintype` bookkeeping. -/
public def chainCount {α : Type*} [DecidableEq α] : ℕ → Finset α → ℕ
  | 0, _ => 1
  | m + 1, s => s.powerset.sum fun t => chainCount m t

/-- **Chains in the Boolean lattice count `(m + 1) ^ |s|`.**  Grouping by the last member turns the count into
`Σ_{t ⊆ s} m ^ |t|`, which is the three-state identity at base `m`.  So the pair count (`m = 1`, `3 ^ |s|`) and the
subset count (`m = 0`, `2 ^ |s|`) are the two smallest cases of one family. -/
public theorem chainCount_eq_pow {α : Type*} [DecidableEq α] (m : ℕ) (s : Finset α) :
    chainCount m s = (m + 1) ^ s.card := by
  induction m generalizing s with
  | zero => simp [chainCount]
  | succ m ih =>
      rw [chainCount]
      rw [Finset.sum_congr rfl (fun t _ => ih t)]
      rw [sum_pow_card_powerset s (m + 1)]

end Von
