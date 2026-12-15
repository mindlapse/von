module

public import Mathlib

set_option autoImplicit false

/-!
# Helper lemmas for the interval-chain argument

Four small lemmas, factored out of the monolithic proof attempt (`VON-C-000259`). Two are arithmetic, two are about
`Finset`s; each has at most three hypotheses so that `omega` sees only what it needs.

* `below_then_above_false` / `above_then_below_false` — the two crossing orders, each contradicting one half of row
  intersection.
* `row_below_or_above` — a row is entirely below `w` or starts above it.
* `exists_crossing_pair` — over an interval, a predicate and its negation are realised on *consecutive* elements.
-/

open Finset

namespace Von

/-- Two rows crossing `w` in the order below-then-above contradict (B). -/
public theorem below_then_above_false {t lo' hiT w : ℕ}
    (h1 : t + hiT < w) (h2 : w < (t + 1) + lo') (h3 : lo' ≤ hiT) : False := by omega

/-- Two rows crossing `w` in the order above-then-below contradict (A). -/
public theorem above_then_below_false {t loT hi' w : ℕ}
    (h1 : w < t + loT) (h2 : (t + 1) + hi' < w) (h3 : loT ≤ hi') : False := by omega

/-- A row is either entirely below `w` or starts above it. -/
public theorem row_below_or_above {a b w : ℕ} (h : ¬ (b ≤ w ∧ w ≤ a)) : a < w ∨ w < b := by omega

/-- **Crossing pair.**  Over an interval `X`, a predicate and its negation that are both realised are realised
on *consecutive* elements: some `t` with `t, t+1 ∈ X`, one satisfying `P` and the other not. -/
public theorem exists_crossing_pair {X : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z, x ≤ z → z ≤ y → z ∈ X)
    (hpos : ∃ x ∈ X, P x) (hneg : ∃ x ∈ X, ¬ P x) :
    ∃ t, t ∈ X ∧ t + 1 ∈ X ∧ ((P t ∧ ¬ P (t + 1)) ∨ (¬ P t ∧ P (t + 1))) := by
  classical
  obtain ⟨x, hxX, hxP⟩ := hpos
  obtain ⟨y, hyX, hyN⟩ := hneg
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · -- x < y : take the last P-element below y
    set T := X.filter (fun p => P p ∧ p < y) with hTdef
    have hTne : T.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxX, hxP, hxy⟩⟩
    have htT : T.max' hTne ∈ T := T.max'_mem hTne
    obtain ⟨htX, htP, hty⟩ := Finset.mem_filter.mp htT
    have ht1X : T.max' hTne + 1 ∈ X :=
      hX (T.max' hTne) htX y hyX (T.max' hTne + 1) (by omega) (by omega)
    have ht1le : T.max' hTne + 1 ≤ y := by omega
    have hnot : ¬ P (T.max' hTne + 1) := by
      intro hc
      rcases lt_or_eq_of_le ht1le with h | h
      · have hmem : T.max' hTne + 1 ∈ T := Finset.mem_filter.mpr ⟨ht1X, hc, h⟩
        have := Finset.le_max' T _ hmem
        omega
      · rw [h] at hc; exact hyN hc
    exact ⟨_, htX, ht1X, Or.inl ⟨htP, hnot⟩⟩
  · subst hxy; exact absurd hxP hyN
  · -- y < x : take the first P-element above y
    set T := X.filter (fun p => P p ∧ y < p) with hTdef
    have hTne : T.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxX, hxP, hxy⟩⟩
    obtain ⟨hsX, hsP, hsy⟩ := Finset.mem_filter.mp (T.min'_mem hTne)
    have h1 : T.min' hTne - 1 + 1 = T.min' hTne := Nat.sub_add_cancel (by omega)
    have hpred : T.min' hTne - 1 ∈ X := by
      rw [← h1]; exact hX y hyX _ hsX _ (by omega) (by omega)
    have hnot : ¬ P (T.min' hTne - 1) := by
      intro hc
      have hne : T.min' hTne - 1 ≠ y := by
        intro h; exact hyN (h ▸ hc)
      have hmem : T.min' hTne - 1 ∈ T := Finset.mem_filter.mpr ⟨hpred, hc, by omega⟩
      have := Finset.min'_le T _ hmem
      omega
    exact ⟨T.min' hTne - 1, hpred, by rw [h1]; exact hsX, Or.inr ⟨hnot, by rw [h1]; exact hsP⟩⟩
/-- **The interval-chain lemma.**

Nonempty integer intervals over an interval of indices, with consecutive rows intersecting in both directions, have an interval as their union.
The proof partitions the rows at `w` and uses `exists_crossing_pair`: the crossing order below-then-above is killed by (B), and
above-then-below by (A). -/
public theorem exists_Icc_of_chain {X : Finset ℕ} {lo hi : ℕ → ℕ}
    (hne : ∀ x ∈ X, lo x ≤ hi x)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z, x ≤ z → z ≤ y → z ∈ X)
    (hA : ∀ x, x + 1 ∈ X → x ∈ X → lo x ≤ hi (x + 1))
    (hB : ∀ x, x + 1 ∈ X → x ∈ X → lo (x + 1) ≤ hi x)
    (hneX : X.Nonempty) :
    ∃ a b, X.biUnion (fun x => Finset.Icc (x + lo x) (x + hi x)) = Finset.Icc a b := by
  classical
  set S := X.biUnion (fun x => Finset.Icc (x + lo x) (x + hi x)) with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hneX
    exact ⟨x + lo x, Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ⟨le_rfl, by have := hne x hx; omega⟩⟩⟩
  refine ⟨S.min' hSne, S.max' hSne, ?_⟩
  ext w
  constructor
  · intro hw
    exact Finset.mem_Icc.mpr ⟨S.min'_le w hw, S.le_max' w hw⟩
  · intro hw
    rw [Finset.mem_Icc] at hw
    by_contra hwS
    set P : ℕ → Prop := fun x => x + lo x ≤ w with hPdef
    have hrow : ∀ x ∈ X, P x → x + hi x < w := by
      intro x hx hPx
      by_contra hc
      push_neg at hc
      exact hwS (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ⟨by rw [hPdef] at hPx; exact hPx, hc⟩⟩)
    obtain ⟨x1, hx1X, hs1⟩ := Finset.mem_biUnion.mp (S.min'_mem hSne)
    have hx1P : P x1 := by
      rw [hPdef]; rw [Finset.mem_Icc] at hs1; omega
    obtain ⟨x2, hx2X, hs2⟩ := Finset.mem_biUnion.mp (S.max'_mem hSne)
    have hx2N : ¬ P x2 := by
      intro hc
      rw [hPdef] at hc
      rw [Finset.mem_Icc] at hs2
      exact hwS (Finset.mem_biUnion.mpr ⟨x2, hx2X, Finset.mem_Icc.mpr ⟨hc, by omega⟩⟩)
    obtain ⟨t, htX, ht1X, hcase⟩ := exists_crossing_pair hX ⟨x1, hx1X, hx1P⟩ ⟨x2, hx2X, hx2N⟩
    rcases hcase with ⟨hPt, hNt1⟩ | ⟨hNt, hPt1⟩
    · exact below_then_above_false (hrow t htX hPt) (by rw [hPdef] at hNt1; omega) (hB t ht1X htX)
    · exact above_then_below_false (by rw [hPdef] at hNt; omega) (hrow _ ht1X hPt1) (hA t ht1X htX)


end Von
