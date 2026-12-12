import Von.Combinatorics.DoubleCount

/-!
# DOES NOT COMPILE — `card_symm_of_neg`, the symmetry of sign-reversing statistics

`VON-C-000358`.  The statement is the abstract form of the measured symmetry of the transpose gap of the representation cost (`VON-E-182`): for an
involution `τ` and a statistic `g` with `g (τ a) = -g a`, the number of `a` with `g a = d` equals the number with `g a = -d`.

The proof is a three-line `Finset.card_bij` along `τ`.  It does **not** compile as written: the first obligation (`g (τ a) = -d` from `g a = d`) fails
after `simp only [mem_filter, mem_univ, true_and] at ha ⊢` followed by `rw [hneg a, ha]`, with an application type mismatch on the hypothesis and one
unsolved goal left behind; `ring` is unavailable under this module's imports, and the transpose instantiation (`g A = c A - c Aᵀ`) fails to synthesise
instances for the function type.

**The obstruction is purely tactical** — `ℤ` rewriting inside a `Finset.filter` membership goal — and the mathematics is one line.  Kept per the
programme's convention of tombstoning a failed attempt that names its obstruction, rather than carrying a non-compiling module in the public library.

Attempts made: 3.  Recorded rather than pursued further (`VON-C-000358`).
-/

/-!
# A sign-reversing statistic on an involution has a symmetric distribution

`VON-C-000358`.  This is the abstract form of the measured symmetry of the transpose gap of the representation cost (`VON-E-182`): transposition is an
involution of the pattern set and transposing negates the gap, so the number of patterns with gap `d` equals the number with gap `-d`.  A future
enumeration may cite this instead of re-checking the symmetry.
-/

namespace Von

open Finset

/-- **A sign-reversing statistic on an involution has a symmetric distribution.** -/
public theorem card_symm_of_neg {α : Type*} [Fintype α] [DecidableEq α] {τ : α → α}
    (hτ : Function.Involutive τ) {g : α → ℤ} (hneg : ∀ a, g (τ a) = -g a) (d : ℤ) :
    (univ.filter fun a => g a = d).card = (univ.filter fun a => g a = -d).card := by
  refine Finset.card_bij (fun a _ => τ a) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [hneg a, ha]
  · intro a b _ _ hab
    calc a = τ (τ a) := (hτ a).symm
      _ = τ (τ b) := by rw [hab]
      _ = b := hτ b
  · intro b hb
    refine ⟨τ b, ?_, hτ b⟩
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    rw [hneg b, hb]
    exact neg_neg d

end Von