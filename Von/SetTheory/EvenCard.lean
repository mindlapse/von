module

public import Mathlib.Tactic

set_option autoImplicit false

/-!
# A fixed-point-free involution halves a finset

    Finset.even_card_of_involution :
      (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) →  Even s.card

Mathlib has no cardinality lemma of this shape. The proof is the obvious one — pick `a`, delete `a` and `f a`, and note that the
survivor is again `f`-invariant, since `f x = a` forces `x = f a` and `f x = f a` forces `x = a`.

It replaces, in `Von/SetTheory/VNumCharacterisation.lean`, a forty-line ad-hoc argument that built a canonical half by comparing
ranks (`VON-C-000136`). The general form applies to any symmetric off-diagonal relation: the rank comparison was never needed,
only the absence of fixed points.
-/

namespace Finset

/-- **A fixed-point-free involution leaves an even number of points.**

Proof by strong induction on the cardinality: pick `a`, pair it with `b = f a`, delete both. The survivor is again `f`-invariant,
since `f x = a` forces `x = b` and `f x = b` forces `x = a`, and both are deleted. -/
public theorem even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  have main : ∀ (n : ℕ) (t : Finset α), t.card = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even t.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t htcard hmem hinv hne
      rcases Finset.eq_empty_or_nonempty t with he | ⟨a, ha⟩
      · rw [he]
        exact ⟨0, rfl⟩
      · set b := f a with hbdef
        have hbt : b ∈ t := hmem a ha
        have hba : b ≠ a := hne a ha
        have hffa : f b = a := hinv a ha
        have hb_erase : b ∈ t.erase a := Finset.mem_erase.mpr ⟨hba, hbt⟩
        set t' := (t.erase a).erase b with ht'def
        -- the survivor is `f`-invariant
        have hmem' : ∀ x ∈ t', f x ∈ t' := by
          intro x hx
          have hx1 : x ∈ t.erase a := Finset.mem_of_mem_erase hx
          have hx2 : x ∈ t := Finset.mem_of_mem_erase hx1
          have hxa : x ≠ a := (Finset.mem_erase.mp hx1).1
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hxt : f x ∈ t := hmem x hx2
          have hfx_ne_a : f x ≠ a := by
            intro hfa
            have h2 : x = b := by
              calc x = f (f x) := (hinv x hx2).symm
                _ = f a := by rw [hfa]
                _ = b := hbdef.symm
            exact hxb h2
          have hfx_ne_b : f x ≠ b := by
            intro hfb
            have h2 : x = a := by
              calc x = f (f x) := (hinv x hx2).symm
                _ = f b := by rw [hfb]
                _ = a := hffa
            exact hxa h2
          exact Finset.mem_erase.mpr ⟨hfx_ne_b, Finset.mem_erase.mpr ⟨hfx_ne_a, hxt⟩⟩
        have hcard : t.card = t'.card + 2 := by
          have h1 : (t.erase a).card = t.card - 1 := Finset.card_erase_of_mem ha
          have h2 : t'.card = (t.erase a).card - 1 := Finset.card_erase_of_mem hb_erase
          have hpos : 0 < t.card := Finset.card_pos.mpr ⟨a, ha⟩
          have hpos2 : 1 ≤ (t.erase a).card := Finset.card_pos.mpr ⟨b, hb_erase⟩
          omega
        have hlt : t'.card < n := by omega
        have := ih t'.card hlt t' rfl hmem'
          (fun x hx => hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        rw [hcard]
        exact this.add even_two
  exact main s.card s rfl hmem hinv hne

end Finset
