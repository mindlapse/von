import Mathlib

open Finset

theorem sum_two_pow_card_powerset {α : Type*} [DecidableEq α] (s : Finset α) :
    (s.powerset.sum fun t => 2 ^ t.card) = 3 ^ s.card := by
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
      · have hstep : (s.powerset.sum fun u => 2 ^ (insert a u).card)
            = 2 * (s.powerset.sum fun u => 2 ^ u.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro u hu
          have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
          rw [Finset.card_insert_of_notMem hau, pow_succ]
          ring
        rw [hstep, ih, Finset.card_insert_of_notMem ha]
        ring
      · exact hinj
