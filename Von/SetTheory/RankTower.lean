module

public import Mathlib.Tactic
public import Von.SetTheory.Ackermann
public import Von.SetTheory.ZFFinite
public import Von.SetTheory.TransitiveClosure

/-!
# The rank of a hereditarily finite set is the iterated logarithm of its Ackermann code

Write `A x` for the Ackermann code of a hereditarily finite set (`Von.enc`) and `T r` for the tower of
twos `T 0 = 0`, `T (r+1) = 2 ^ T r`, i.e. `0, 1, 2, 4, 16, 65536, …`.

* `EncTower_le_enc` : `rank x = r → T r ≤ A x` — the code is at least a tower of height `rank x`.
* `EncTower_rank_tight` : at every height `r` some hereditarily finite set has `rank x = r` and
  `A x = T r` exactly — the bound is attained, by the transitive chain `∅, {∅}, {{∅}}, …`.

Together these are the precise sense in which the rank is the *iterated logarithm* of the code: `rank`
is the largest `r` with `T r ≤ A x`, and that maximum is met.  (`C-000006` in the project's register.)

The lower bound is proved by induction on the code rather than the rank, because membership strictly
decreases `enc` — that is the one structural fact the recursion needs.  The step uses that `rank x = r ≥ 1`
forces some `y ∈ x` with `(r - 1 : Ordinal) ≤ rank y` (contrapositive of `ZFSet.rank_le_iff`), after which
`enc y` is a set bit of `enc x` and `2 ^ enc y ≤ enc x`.

Note that the argument is entirely about `enc` and `ZFSet.rank`; nothing here is specific to the
von Neumann numerals, and the bound is stated for arbitrary hereditarily finite sets.
-/

@[expose] public section

open ZFSet

universe u

namespace Von

/-- `Tower r` = a tower of `r` twos: `0, 1, 2, 4, 16, 65536, …`. -/
def EncTower : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 ^ EncTower r

@[simp] theorem EncTower_zero : EncTower 0 = 0 := rfl
@[simp] theorem EncTower_succ (r : ℕ) : EncTower (r + 1) = 2 ^ EncTower r := rfl

theorem le_two_pow_self : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have h : n ≤ 2 ^ n := le_two_pow_self n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc n + 1 ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_two]

theorem EncTower_mono : Monotone EncTower := by
  apply monotone_nat_of_le_succ
  intro r
  rw [EncTower_succ]
  exact le_two_pow_self _


/-- **The code dominates a tower of twos in the rank.**  If `rank x = r` then `EncTower r ≤ enc x`.

Induction is on the code, not on the rank: membership strictly decreases `enc`, which is all the
recursion needs.  The step is that `r ≥ 1` forces some `y ∈ x` with `(r - 1 : Ordinal) ≤ rank y`
(contrapositive of `ZFSet.rank_le_iff`), and `enc y` is then a set bit of `enc x`, so `2 ^ enc y ≤ enc x`.

The rank is passed as an explicit natural rather than via `Ordinal.toNat`, which this Mathlib revision
does not have. -/
theorem EncTower_le_enc_aux :
    ∀ (n : ℕ) (x : ZFSet.{u}) (hx : ZFSet.HF x), enc x hx ≤ n →
      ∀ (r : ℕ), ZFSet.rank x = (r : Ordinal.{u}) → EncTower r ≤ enc x hx := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hle r hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · -- an element of rank at least `r - 1` must exist
      have hex : ∃ y, y ∈ x ∧ ¬ (ZFSet.rank y < ((r - 1 : ℕ) : Ordinal.{u})) := by
        by_contra hcon
        push Not at hcon
        have hle' : ZFSet.rank x ≤ ((r - 1 : ℕ) : Ordinal.{u}) :=
          ZFSet.rank_le_iff.mpr fun y hy => hcon y hy
        rw [hr] at hle'
        have : r ≤ r - 1 := by exact_mod_cast hle'
        omega
      obtain ⟨y, hyx, hyr⟩ := hex
      have hyhy : ZFSet.HF y := hx.mem hyx
      have hyle : ((r - 1 : ℕ) : Ordinal.{u}) ≤ ZFSet.rank y := not_lt.mp hyr
      -- `rank y` is a natural too, and at least `r - 1`
      obtain ⟨s, hs⟩ := Ordinal.lt_omega0.mp (HF.rank_lt_omega hyhy)
      have hsr : r - 1 ≤ s := by
        have hcast : ((r - 1 : ℕ) : Ordinal.{u}) ≤ (s : Ordinal.{u}) := by rw [← hs]; exact hyle
        exact_mod_cast hcast
      have hlt : enc y hyhy < enc x hx := enc_lt_enc_of_mem hx hyx
      have hih : EncTower s ≤ enc y hyhy :=
        ih _ (lt_of_lt_of_le hlt hle) y hyhy le_rfl s hs
      -- `enc y` is a set bit of `enc x`
      have hbit : 2 ^ enc y hyhy ≤ enc x hx := by
        apply Nat.two_pow_le_of_mem_bitIndices
        rw [Nat.mem_bitIndices]
        exact (testBit_enc (hx := hx)).mpr ⟨y, hyx, hyhy, rfl⟩
      rw [show r = (r - 1) + 1 from (Nat.sub_add_cancel hrpos).symm, EncTower_succ]
      calc 2 ^ EncTower (r - 1) ≤ 2 ^ EncTower s :=
            Nat.pow_le_pow_right (by norm_num) (EncTower_mono hsr)
        _ ≤ 2 ^ enc y hyhy := Nat.pow_le_pow_right (by norm_num) hih
        _ ≤ enc x hx := hbit

/-- **The tower bound.**  For a hereditarily finite set of rank `r`, the Ackermann code is at least a
tower of `r` twos: `0, 1, 2, 4, 16, 65536, …`. -/
theorem EncTower_le_enc (x : ZFSet.{u}) (hx : ZFSet.HF x) (r : ℕ)
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : EncTower r ≤ enc x hx :=
  EncTower_le_enc_aux (enc x hx) x hx le_rfl r hr


/-! ### Sharpness: the transitive chain attains the bound

Without this half the tower bound is only an inequality.  The chain `∅, {∅}, {{∅}}, …` has `rank = r`
and `enc = EncTower r` simultaneously, so the bound is met at every height — which is what makes
`rank` an *iterated logarithm* of the code rather than merely bounded by one. -/

/-- The transitive chain of singletons. -/
def chain : ℕ → ZFSet.{u}
  | 0 => ∅
  | r + 1 => {chain r}

theorem chain_hf : ∀ r, ZFSet.HF (chain r)
  | 0 => ZFSet.hf_empty
  | r + 1 => ZFSet.hf_singleton _ (chain_hf r)

theorem chain_rank : ∀ r, ZFSet.rank (chain r) = (r : Ordinal.{u})
  | 0 => by simp [chain]
  | r + 1 => by
    have h : ZFSet.rank (chain (r + 1)) = Order.succ (ZFSet.rank (chain r)) := by
      simp only [chain]
      exact ZFSet.rank_singleton _
    rw [h, chain_rank r, Nat.cast_succ]
    rfl

theorem chain_enc : ∀ (r : ℕ), enc (chain r) (chain_hf r) = EncTower r
  | 0 => by
    have h : enc (chain 0) (chain_hf 0) = enc (∅ : ZFSet) ZFSet.hf_empty :=
      enc_proof_irrel (chain_hf 0) ZFSet.hf_empty
    rw [h, enc_empty, EncTower_zero]
  | r + 1 => by
    have h : enc (chain (r + 1)) (chain_hf (r + 1)) =
        enc ({chain r} : ZFSet) (ZFSet.hf_singleton (chain r) (chain_hf r)) :=
      enc_proof_irrel _ _
    rw [h, enc_singleton (chain_hf r), chain_enc r, EncTower_succ]

/-- **The tower bound is attained.**  At every height `r` there is a hereditarily finite set whose rank is
`r` and whose Ackermann code is exactly `EncTower r`.  So `rank` is the iterated logarithm of the code in
the sharp sense: `EncTower r ≤ enc x` whenever `rank x = r`, with equality for some `x` at every `r`. -/
theorem EncTower_rank_tight (r : ℕ) :
    ∃ (x : ZFSet.{u}) (hx : ZFSet.HF x), ZFSet.rank x = (r : Ordinal.{u}) ∧ EncTower r = enc x hx :=
  ⟨chain r, chain_hf r, chain_rank r, (chain_enc r).symm⟩


/-- `Σ_{i < N} 2 ^ i = 2 ^ N - 1`. -/
theorem sum_range_two_pow (N : ℕ) : (Finset.range N).sum (fun i => 2 ^ i) = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- **The code is below the next tower step.**  If `rank x = r` then `enc x < EncTower (r + 1)`.

The set bits of `enc x` are exactly the codes of the elements of `x` (`Von.bitIndices_enc`, `Von.codes`),
and each of those is `< EncTower r` by induction, so `enc x ≤ Σ_{i < EncTower r} 2 ^ i = EncTower (r+1) - 1`. -/
theorem enc_lt_EncTower_succ_aux :
    ∀ (n : ℕ) (x : ZFSet.{u}) (hx : ZFSet.HF x), enc x hx ≤ n →
      ∀ (r : ℕ), ZFSet.rank x = (r : Ordinal.{u}) → enc x hx < EncTower (r + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hle r hr
    have hsub : codes hx ⊆ Finset.range (EncTower r) := by
      intro i hi
      rw [mem_codes] at hi
      obtain ⟨y, hyx, hy, rfl⟩ := hi
      obtain ⟨s, hs⟩ := Ordinal.lt_omega0.mp (HF.rank_lt_omega hy)
      have hrank : ZFSet.rank y < (r : Ordinal.{u}) := hr ▸ ZFSet.rank_lt_of_mem hyx
      have hsr : s < r := by
        have hcast : (s : Ordinal.{u}) < (r : Ordinal.{u}) := by rw [← hs]; exact hrank
        exact_mod_cast hcast
      have hIH : enc y hy < EncTower (s + 1) :=
        ih _ (lt_of_lt_of_le (enc_lt_enc_of_mem hx hyx) hle) y hy le_rfl s hs
      exact Finset.mem_range.mpr (lt_of_lt_of_le hIH (EncTower_mono (Nat.succ_le_of_lt hsr)))
    calc enc x hx = ∑ i ∈ codes hx, 2 ^ i := enc_eq_sum_codes hx
      _ ≤ ∑ i ∈ Finset.range (EncTower r), 2 ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
      _ = 2 ^ EncTower r - 1 := sum_range_two_pow _
      _ < 2 ^ EncTower r := by have := Nat.one_le_two_pow (n := EncTower r); omega
      _ = EncTower (r + 1) := rfl

/-- The two-sided version: `EncTower r ≤ enc x < EncTower (r + 1)` when `rank x = r`. -/
theorem EncTower_le_enc_lt (x : ZFSet.{u}) (hx : ZFSet.HF x) (r : ℕ)
    (hr : ZFSet.rank x = (r : Ordinal.{u})) :
    EncTower r ≤ enc x hx ∧ enc x hx < EncTower (r + 1) :=
  ⟨EncTower_le_enc x hx r hr, enc_lt_EncTower_succ_aux (enc x hx) x hx le_rfl r hr⟩


/-- **The rank is exactly the iterated logarithm of the code.**  With `EncTower 0 = 0` and
`EncTower (r+1) = 2 ^ EncTower r`, and `rank x = r`:

    EncTower s ≤ enc x  ↔  s ≤ r

so `rank x` is *the largest* `r` whose tower fits below the code — and by `EncTower_le_enc_lt` it is also
the *smallest* `r` whose next tower step clears it.  Both bounds are attained, so this is an equality of
invariants, not an estimate. -/
theorem rank_eq_largest (x : ZFSet.{u}) (hx : ZFSet.HF x) (r : ℕ)
    (hr : ZFSet.rank x = (r : Ordinal.{u})) :
    ∀ s : ℕ, EncTower s ≤ enc x hx ↔ s ≤ r := by
  intro s
  obtain ⟨hlower, hupper⟩ := EncTower_le_enc_lt x hx r hr
  constructor
  · intro hs
    by_contra hcon
    push Not at hcon
    have h1 : EncTower (r + 1) ≤ EncTower s := EncTower_mono (by omega)
    omega
  · intro hs
    exact le_trans (EncTower_mono hs) hlower


/-- **The general form of the tower bound**, with no witness hypothesis: `T r ≤ A x ↔ r ≤ rank x`.

`rank_eq_largest` states this under `rank x = r`; here `r` is an independent parameter, which is what makes
the statement usable for *counting*.  The proof is the two-sided bound `T (rank x) ≤ A x < T (rank x + 1)`
plus monotonicity of `T`: a tower at height above `rank x` has already exceeded the code. -/
theorem EncTower_le_iff {x : ZFSet.{u}} (hx : ZFSet.HF x) (r : ℕ) :
    EncTower r ≤ enc x hx ↔ (r : Ordinal.{u}) ≤ ZFSet.rank x := by
  obtain ⟨s, hs⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega hx)
  have hsr : (r : Ordinal.{u}) ≤ ZFSet.rank x ↔ r ≤ s := by
    rw [hs]; exact Nat.cast_le
  rw [hsr]
  exact rank_eq_largest x hx s hs r

/-- **Rank is bounded by the code, and conversely**: a hereditarily finite set has rank below `r` exactly
when its code is below the `r`-th tower. -/
theorem rank_lt_iff_enc_lt {x : ZFSet.{u}} (hx : ZFSet.HF x) (r : ℕ) :
    ZFSet.rank x < (r : Ordinal.{u}) ↔ enc x hx < EncTower r := by
  rw [← not_le, ← not_le, EncTower_le_iff hx r]

/-- **The sets of rank below `r` are an initial segment of the codes.**  A natural number `n` is the code of
a set of rank below `r` exactly when `n < T r`.

Consequently there are **exactly `T r`** hereditarily finite sets of rank below `r`, and — through the
finite Mostowski collapse (`VON-C-000003`) — exactly `T r` rooted extensional accessible acyclic graphs of
height below `r`, up to rooted isomorphism.  This is an enumeration theorem obtained by composing three
bridges: graphs ↔ sets (`VON-C-000003`), sets ↔ numbers (`VON-C-000002`), and rank ↔ tower
(`VON-C-000006`). -/
theorem rank_decAux_lt_iff (n r : ℕ) :
    ZFSet.rank (decAux n).1 < (r : Ordinal.{u}) ↔ n < EncTower r := by
  rw [rank_lt_iff_enc_lt (decAux n).2 r, enc_decAux]


/-- **There are exactly `T r` hereditarily finite sets of rank below `r`.**

Explicitly, the sets of rank below `r` are in bijection with `Fin (T r)`, by sending a set to its Ackermann
code.  The bijection is `x ↦ A x` with inverse `n ↦ dec n`; both directions are already known to be inverse
(`Von.enc_decAux`, `Von.enc_injective`) and `rank_lt_iff_enc_lt` says the code lands in `Fin (T r)`.

Combined with the finite Mostowski collapse (`VON-C-000003`, rooted extensional accessible acyclic graphs up
to rooted isomorphism are exactly the hereditarily finite sets) and with `Von.tcGraph`, this counts such
graphs by height: exactly `T r` of height below `r`.  The graph-theoretic phrasing is not separately
formalized here; it is the same cardinality transported across the graph ↔ set bridge. -/
noncomputable def hfRankLtEquivFin (r : ℕ) :
    {x : ZFSet.{u} // ZFSet.HF x ∧ ZFSet.rank x < (r : Ordinal.{u})} ≃ Fin (EncTower r) where
  toFun x := ⟨enc x.1 x.2.1, (rank_lt_iff_enc_lt x.2.1 r).mp x.2.2⟩
  invFun n := ⟨(decAux (n : ℕ)).1, (decAux (n : ℕ)).2,
    (rank_decAux_lt_iff (n : ℕ) r).mpr n.2⟩
  left_inv x := by
    apply Subtype.ext
    have h : enc (decAux (enc x.1 x.2.1)).1 (decAux (enc x.1 x.2.1)).2 = enc x.1 x.2.1 := enc_decAux _
    exact enc_injective (decAux (enc x.1 x.2.1)).2 x.2.1 h
  right_inv n := by
    apply Fin.ext
    exact enc_decAux (n : ℕ)

/-- The count, as a statement about cardinality. -/
theorem card_hfRankLt (r : ℕ) :
    Nat.card {x : ZFSet.{u} // ZFSet.HF x ∧ ZFSet.rank x < (r : Ordinal.{u})} = EncTower r := by
  rw [Nat.card_congr (hfRankLtEquivFin r), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Sets of rank exactly `k` are the codes in `[T k, T (k+1))`.** -/
noncomputable def hfRankEqEquivIco (k : ℕ) :
    {x : ZFSet.{u} // ZFSet.HF x ∧ ZFSet.rank x = (k : Ordinal.{u})} ≃
      ↥(Finset.Ico (EncTower k) (EncTower (k + 1))) where
  toFun x := ⟨enc x.1 x.2.1, by
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · rw [EncTower_le_iff x.2.1 k]
      exact x.2.2.ge
    · have hr : ZFSet.rank x.1 < ((k + 1 : ℕ) : Ordinal.{u}) := by
        rw [x.2.2]
        exact_mod_cast Nat.lt_succ_self k
      exact (rank_lt_iff_enc_lt x.2.1 (k + 1)).mp hr⟩
  invFun n := ⟨(decAux (n : ℕ)).1, (decAux (n : ℕ)).2, by
    obtain ⟨s, hs⟩ := Ordinal.lt_omega0.mp (ZFSet.HF.rank_lt_omega (decAux (n : ℕ)).2)
    have h1 : s < k + 1 := by
      have h := (rank_decAux_lt_iff (n : ℕ) (k + 1)).mpr (Finset.mem_Ico.mp n.2).2
      rw [hs] at h
      exact Nat.cast_lt.mp h
    have h2 : ¬ s < k := by
      intro hlt
      have h : ZFSet.rank (decAux (n : ℕ)).1 < (k : Ordinal.{u}) := by
        rw [hs]; exact_mod_cast hlt
      exact absurd ((rank_decAux_lt_iff (n : ℕ) k).mp h) (not_lt.mpr (Finset.mem_Ico.mp n.2).1)
    rw [hs, show s = k by omega]⟩
  left_inv x := by
    apply Subtype.ext
    have h : enc (decAux (enc x.1 x.2.1)).1 (decAux (enc x.1 x.2.1)).2 = enc x.1 x.2.1 :=
      enc_decAux _
    exact enc_injective (decAux (enc x.1 x.2.1)).2 x.2.1 h
  right_inv n := by
    apply Subtype.ext
    exact enc_decAux (n : ℕ)

/-- **Level sizes**: exactly `T (k+1) − T k` hereditarily finite sets have rank `k`. -/
theorem card_hfRankEq (k : ℕ) :
    Nat.card {x : ZFSet.{u} // ZFSet.HF x ∧ ZFSet.rank x = (k : Ordinal.{u})} =
      EncTower (k + 1) - EncTower k := by
  rw [Nat.card_congr (hfRankEqEquivIco k), Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico]

/-- Every set reachable from a hereditarily finite set is hereditarily finite. -/
theorem HF.of_reach {x : ZFSet.{u}} (h : ZFSet.HF x) {y : ZFSet.{u}} (hy : ZFSet.Reach x y) : ZFSet.HF y :=
  ⟨Classical.choose h, ZFSet.Reach.mem_choose h hy, (Classical.choose_spec h).2⟩

set_option linter.style.haveILetI false in
/-- **Vertex count is bounded by the level size**: `|tc x| ≤ T (rank x + 1)`. -/
theorem card_tc_le_tower {x : ZFSet.{u}} (h : ZFSet.HF x) {k : ℕ}
    (hk : ZFSet.rank x = (k : Ordinal.{u})) : (ZFSet.tc x h).card ≤ EncTower (k + 1) := by
  have key : Function.Injective (fun v : ↥(ZFSet.tc x h) =>
      (⟨v.1, HF.of_reach h (ZFSet.mem_tc.mp v.2), by
        have hle := ZFSet.rank_le_of_mem_tc h v.2
        rw [hk] at hle
        exact lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self k)⟩ :
        {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < ((k + 1 : ℕ) : Ordinal.{u})})) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun z : {y : ZFSet.{u} // ZFSet.HF y ∧
      ZFSet.rank y < ((k + 1 : ℕ) : Ordinal.{u})} => (z : ZFSet.{u})) hab)
  haveI : Finite {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < ((k + 1 : ℕ) : Ordinal.{u})} :=
    Finite.of_equiv _ (hfRankLtEquivFin (k + 1)).symm
  have hinj : Nat.card ↥(ZFSet.tc x h) ≤
      Nat.card {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < ((k + 1 : ℕ) : Ordinal.{u})} :=
    Nat.card_le_card_of_injective _ key
  rw [Nat.card_congr (hfRankLtEquivFin (k + 1)), Nat.card_fin] at hinj
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hinj

/-- **Any vertex other than the root has strictly smaller rank.**  A reachable `v ≠ x` is reached in at least
one step, so `v ∈ y` for some `y` reachable from `x`; then `rank v < rank y ≤ rank x`. -/
theorem rank_lt_of_reach_of_ne {x : ZFSet.{u}} (h : ZFSet.HF x) {v : ZFSet.{u}}
    (hv : ZFSet.Reach x v) (hne : v ≠ x) : ZFSet.rank v < ZFSet.rank x := by
  cases hv with
  | refl => exact absurd rfl hne
  | step hy hz =>
    exact lt_of_lt_of_le (ZFSet.rank_lt_of_mem hz)
      (ZFSet.rank_le_of_mem_tc h (ZFSet.mem_tc.mpr hy))

set_option linter.style.haveILetI false in
/-- **The sharp width bound**: `|tc x| ≤ 1 + T (rank x)`.

Proof by erasing the root: `x ∈ tc x`, so `|tc x| = |tc x \ {x}| + 1`, and on `tc x \ {x}` the identity map
into `{y // HF y ∧ rank y < rank x}` is injective — which is exactly the strictness that
`VON-C-000040`'s `T (rank x + 1)` bound could not see.  That type has `T r` elements. -/
theorem card_tc_le_succ_tower {x : ZFSet.{u}} (h : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : (ZFSet.tc x h).card ≤ 1 + EncTower r := by
  classical
  have hx : x ∈ ZFSet.tc x h := ZFSet.self_mem_tc h
  have key : Function.Injective (fun v : ↥((ZFSet.tc x h).erase x) =>
      (⟨v.1, HF.of_reach h (ZFSet.mem_tc.mp (Finset.mem_of_mem_erase v.2)), by
        rw [← hr]
        exact rank_lt_of_reach_of_ne h (ZFSet.mem_tc.mp (Finset.mem_of_mem_erase v.2))
          (Finset.ne_of_mem_erase v.2)⟩ :
        {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (r : Ordinal.{u})})) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun z => (z : {y : ZFSet.{u} // ZFSet.HF y ∧
      ZFSet.rank y < (r : Ordinal.{u})}).val) hab)
  haveI : Finite {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (r : Ordinal.{u})} :=
    Finite.of_equiv _ (hfRankLtEquivFin r).symm
  have hinj : Nat.card ↥((ZFSet.tc x h).erase x) ≤
      Nat.card {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (r : Ordinal.{u})} :=
    Nat.card_le_card_of_injective _ key
  rw [Nat.card_congr (hfRankLtEquivFin r), Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_coe] at hinj
  have hsplit : (ZFSet.tc x h).card = ((ZFSet.tc x h).erase x).card + 1 :=
    (Finset.card_erase_add_one hx).symm
  omega

/-- `r ≤ T r` — the tower dominates its index. -/
theorem le_EncTower_self : ∀ r : ℕ, r ≤ EncTower r
  | 0 => Nat.zero_le _
  | r + 1 => by
    have h : r ≤ EncTower r := le_EncTower_self r
    have h2 : EncTower r < EncTower (r + 1) := by
      rw [show EncTower (r + 1) = 2 ^ EncTower r from rfl]
      exact Nat.lt_two_pow_self
    omega

/-- **Domination**: the width-derived tower is never smaller than the rank-derived one. -/
theorem EncTower_succ_le_succ_tower (r : ℕ) : EncTower (r + 1) ≤ EncTower (1 + EncTower r) :=
  EncTower_mono (by have := le_EncTower_self r; omega)

/-- **The code bound from the rank characterisation alone**: no width, no graph. -/
theorem enc_lt_EncTower_succ_rank {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : enc x hx < EncTower (r + 1) :=
  (rank_lt_iff_enc_lt hx (r + 1)).mp (by rw [hr]; exact_mod_cast Nat.lt_succ_self r)

/-- **The width bound is dominated by the rank bound.**  Both bound `A x`; the rank-derived one is sharper for
every `x`, because its exponent `r + 1` is at most the width-derived exponent `1 + T r`. -/
theorem enc_lt_EncTower_succ_tower_via_rank {x : ZFSet.{u}} (hx : ZFSet.HF x) {r : ℕ}
    (hr : ZFSet.rank x = (r : Ordinal.{u})) : enc x hx < EncTower (1 + EncTower r) :=
  lt_of_lt_of_le (enc_lt_EncTower_succ_rank hx hr) (EncTower_succ_le_succ_tower r)

/-- **`tc` is extensive** — the root is always a vertex. -/
theorem tc_extensive {x : ZFSet.{u}} (hx : ZFSet.HF x) : x ∈ ZFSet.tc x hx :=
  ZFSet.self_mem_tc hx

/-- **`tc` is monotone away from the root**. -/
theorem tc_mono {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y) (hxy : x ⊆ y) :
    ∀ v ∈ ZFSet.tc x hx, v ≠ x → v ∈ ZFSet.tc y hy :=
  fun _ hv hne => ZFSet.mem_tc.mpr (ZFSet.Reach.mono_of_ne hxy (ZFSet.mem_tc.mp hv) hne)

/-- **`tc` is idempotent in the sense of transitivity**: two reachability steps compose. -/
theorem tc_trans {x v w : ZFSet.{u}} (hx : ZFSet.HF x) (hv : v ∈ ZFSet.tc x hx)
    (hw : w ∈ ZFSet.tc v (HF.of_reach hx (ZFSet.mem_tc.mp hv))) : w ∈ ZFSet.tc x hx :=
  ZFSet.mem_tc.mpr (ZFSet.Reach.trans (ZFSet.mem_tc.mp hv) (ZFSet.mem_tc.mp hw))

/-- **`tc x` is inside every transitive superset of `x`** — the *minimality* half of the closure-operator
characterisation.  Only the root may lie outside `y`, since `x ⊆ y` says nothing about `x` itself. -/
theorem tc_subset_of_transitive {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hxy : x ⊆ y)
    (hy : y.IsTransitive) : ∀ v ∈ ZFSet.tc x hx, v = x ∨ v ∈ y := by
  intro v hv
  suffices h : ∀ w, ZFSet.Reach x w → w = x ∨ w ∈ y by
    exact h v (ZFSet.mem_tc.mp hv)
  intro w hw
  induction hw with
  | refl => exact Or.inl rfl
  | @step a ha z hz ih =>
    rcases ih with haz | hay
    · rw [haz] at hz
      exact Or.inr (hxy hz)
    · exact Or.inr (hy a hay hz)

/-- The set coded by `n`, at a fixed universe. -/
noncomputable def Dec (n : ℕ) : ZFSet.{u} := (decAux n).1

/-- The coded set is hereditarily finite. -/
theorem Dec_hf (n : ℕ) : ZFSet.HF (Dec.{u} n) := (decAux n).2

/-- Its code is `n` back again. -/
theorem enc_Dec (n : ℕ) : enc (Dec.{u} n) (Dec_hf n) = n := enc_decAux n

/-- **The characterisation.**  For a family of codes `C`, numeric order reflects inclusion on `C` if and only
if the corresponding sets are totally ordered by inclusion. -/
theorem reflects_iff_chain (C : Set ℕ) :
    (∀ m ∈ C, ∀ n ∈ C, m ≤ n → Dec.{u} m ⊆ Dec.{u} n) ↔
      (∀ m ∈ C, ∀ n ∈ C, Dec.{u} m ⊆ Dec.{u} n ∨ Dec.{u} n ⊆ Dec.{u} m) := by
  constructor
  · intro h m hm n hn
    rcases le_total m n with hmn | hnm
    · exact Or.inl (h m hm n hn hmn)
    · exact Or.inr (h n hn m hm hnm)
  · intro h m hm n hn hmn
    rcases h m hm n hn with hsub | hsub
    · exact hsub
    · have hle : enc (Dec.{u} n) (Dec_hf n) ≤ enc (Dec.{u} m) (Dec_hf m) :=
        enc_mono (Dec_hf n) (Dec_hf m) hsub
      rw [enc_Dec, enc_Dec] at hle
      rw [le_antisymm hmn hle]

/-- **Every `⊆`-chain of sets reflects** — the `←` direction on its own, i.e. the ordinal hypothesis of
`VON-C-000019` was never the operative condition. -/
theorem reflects_of_chain (C : Set ℕ)
    (h : ∀ m ∈ C, ∀ n ∈ C, Dec.{u} m ⊆ Dec.{u} n ∨ Dec.{u} n ⊆ Dec.{u} m) :
    ∀ m ∈ C, ∀ n ∈ C, m ≤ n → Dec.{u} m ⊆ Dec.{u} n :=
  (reflects_iff_chain C).mpr h

/-- **On a chain the code order and inclusion agree strictly**: `A` is an *order embedding*, not merely
order-preserving and reflecting the weak order. -/
theorem ssubset_iff_lt_of_chain (C : Set ℕ)
    (h : ∀ m ∈ C, ∀ n ∈ C, Dec.{u} m ⊆ Dec.{u} n ∨ Dec.{u} n ⊆ Dec.{u} m)
    {m n : ℕ} (hm : m ∈ C) (hn : n ∈ C) : Dec.{u} m ⊂ Dec.{u} n ↔ m < n := by
  constructor
  · intro hsub
    have hle : m ≤ n := by
      have h' := enc_mono (Dec_hf m) (Dec_hf n) hsub.1
      rwa [enc_Dec, enc_Dec] at h'
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [heq] at hsub
    exact hsub.2 (subset_refl _)
  · intro hlt
    refine ⟨reflects_of_chain C h m hm n hn hlt.le, fun hnm => ?_⟩
    have hnm' : n ≤ m := by
      have h' := enc_mono (Dec_hf n) (Dec_hf m) hnm
      rwa [enc_Dec, enc_Dec] at h'
    omega


/-- **Members of `V_{k+1}` are subsets of `V_k`, hence small.** -/
theorem card_le_tower_of_rank_le {S : ZFSet.{u}} (hS : ZFSet.HF S) {k : ℕ}
    (h : ZFSet.rank S ≤ (k : Ordinal.{u})) : (ZFSet.elems S hS).card ≤ EncTower k := by
  classical
  have hmem : ∀ y ∈ S, ZFSet.HF y ∧ ZFSet.rank y < (k : Ordinal.{u}) := by
    intro y hy
    refine ⟨HF.mem hS hy, ?_⟩
    exact (ZFSet.rank_le_iff.mp h) hy
  have key : Function.Injective (fun y : ↥(S.elems hS) =>
      (⟨y.1, (hmem y.1 (ZFSet.mem_elems.mp y.2)).1,
        (hmem y.1 (ZFSet.mem_elems.mp y.2)).2⟩ :
        {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (k : Ordinal.{u})})) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun z => (z : {y : ZFSet.{u} // ZFSet.HF y ∧
      ZFSet.rank y < (k : Ordinal.{u})}).val) hab)
  haveI : Finite {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (k : Ordinal.{u})} :=
    Finite.of_equiv _ (hfRankLtEquivFin k).symm
  have hinj : Nat.card ↥(S.elems hS) ≤
      Nat.card {y : ZFSet.{u} // ZFSet.HF y ∧ ZFSet.rank y < (k : Ordinal.{u})} :=
    Nat.card_le_card_of_injective _ key
  rw [Nat.card_congr (hfRankLtEquivFin k), Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_coe] at hinj
  exact hinj

/-- **A chain of subsets of an `n`-element set has at most `n + 1` members.**  The reusable core of the height
bound: map each member to its cardinality, which strictly increases along the chain, so the image is a subset of
`{0, …, n}` with as many elements as the chain. -/
theorem finset_chain_card_le {α : Type*} [DecidableEq α] {s : Finset α} {C : Finset (Finset α)}
    (hsub : ∀ a ∈ C, a ⊆ s) (hchain : ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a) : C.card ≤ s.card + 1 := by
  classical
  have hstep : ∀ a ∈ C, ∀ b ∈ C, a ⊆ b → a ≠ b → a.card < b.card := by
    intro a ha b hb hab hne
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab, hne⟩)
  have hinj : ∀ a ∈ C, ∀ b ∈ C, a.card = b.card → a = b := by
    intro a ha b hb heq
    rcases hchain a ha b hb with hab | hba
    · by_contra hne
      exact absurd heq (hstep a ha b hb hab hne).ne
    · by_contra hne
      exact absurd heq.symm (hstep b hb a ha hba (Ne.symm hne)).ne
  have himg : (C.image Finset.card).card = C.card := Finset.card_image_iff.mpr (by
    intro a ha b hb heq
    exact hinj a ha b hb heq)
  have hbound : ∀ n ∈ C.image Finset.card, n ≤ s.card := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.card_le_card (hsub a ha)
  have hle : C.image Finset.card ⊆ Finset.range (s.card + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound n hn))
  calc C.card = (C.image Finset.card).card := himg.symm
    _ ≤ (Finset.range (s.card + 1)).card := Finset.card_le_card hle
    _ = s.card + 1 := Finset.card_range _

/-- `⊆` on sets transfers to `⊆` on their element finsets. -/
theorem elems_subset_of_subset {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (h : S ⊆ T) : ZFSet.elems S hS ⊆ ZFSet.elems T hT :=
  fun _ hy => ZFSet.mem_elems.mpr (h (ZFSet.mem_elems.mp hy))

/-- A proper inclusion strictly increases the element count. -/
theorem elems_card_lt_of_ssubset {S T : ZFSet.{u}} (hS : ZFSet.HF S) (hT : ZFSet.HF T)
    (hsub : S ⊆ T) (hne : S ≠ T) : (ZFSet.elems S hS).card < (ZFSet.elems T hT).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨elems_subset_of_subset hS hT hsub, ?_⟩)
  intro heq
  exact hne (ZFSet.ext fun y => by
    rw [← ZFSet.mem_elems (h := hS), ← ZFSet.mem_elems (h := hT), heq])

/-- **A `⊆`-chain inside `V_{k+1}` has at most `T k + 1` members.** -/
theorem chain_card_le {C : Finset ZFSet.{u}} {k : ℕ}
    (hC : ∀ S ∈ C, ZFSet.HF S ∧ ZFSet.rank S ≤ (k : Ordinal.{u}))
    (hchain : ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S) : C.card ≤ EncTower k + 1 := by
  classical
  have hrank : ∀ S ∈ C, ZFSet.rank S ≤ (k : Ordinal.{u}) := fun S hS => (hC S hS).2
  set f : ↥C → ℕ := fun x => (ZFSet.elems x.1 (hC x.1 x.2).1).card with hf
  have hbound : ∀ x : ↥C, f x ≤ EncTower k :=
    fun x => card_le_tower_of_rank_le (hC x.1 x.2).1 (hrank x.1 x.2)
  have hinj : ∀ x ∈ C.attach, ∀ y ∈ C.attach, f x = f y → x = y := by
    intro x _ y _ heq
    rcases hchain x.1 x.2 y.1 y.2 with hsub | hsub
    · by_contra hne
      have hlt := elems_card_lt_of_ssubset (hC x.1 x.2).1 (hC y.1 y.2).1 hsub (fun h => hne (Subtype.ext h))
      change f x < f y at hlt
      exact absurd heq (ne_of_lt hlt)
    · by_contra hne
      have hlt := elems_card_lt_of_ssubset (hC y.1 y.2).1 (hC x.1 x.2).1 hsub
        (fun h => hne (Subtype.ext h.symm))
      change f y < f x at hlt
      exact absurd heq.symm (ne_of_lt hlt)
  have himg : (C.attach.image f).card = C.card := by
    rw [Finset.card_image_iff.mpr hinj, Finset.card_attach]
  have hle : C.attach.image f ⊆ Finset.range (EncTower k + 1) := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound x))
  calc C.card = (C.attach.image f).card := himg.symm
    _ ≤ (Finset.range (EncTower k + 1)).card := Finset.card_le_card hle
    _ = EncTower k + 1 := Finset.card_range _

/-- The von Neumann numerals: `n = {0, 1, …, n−1}`. -/
public def vNum : ℕ → ZFSet.{u}
  | 0 => ∅
  | (n + 1) => insert (vNum n) (vNum n)

public theorem vNum_hf : ∀ n : ℕ, ZFSet.HF (vNum n)
  | 0 => ZFSet.hf_empty
  | (n + 1) => ZFSet.HF.insert (vNum_hf n) (vNum_hf n)

/-- `vNum n` is not a member of itself. -/
public theorem vNum_self_notMem (n : ℕ) : vNum.{u} n ∉ vNum.{u} n := by
  intro hmem
  exact absurd (ZFSet.rank_lt_of_mem hmem) (not_lt.mpr (le_refl _))

/-- The von Neumann numeral `n` has exactly `n` elements. -/
public theorem vNum_card : ∀ n : ℕ, (ZFSet.elems (vNum n) (vNum_hf n)).card = n
  | 0 => by
    refine Finset.card_eq_zero.mpr (Finset.ext fun z => ⟨fun hz => ?_, fun hz => by simp at hz⟩)
    exact absurd (ZFSet.mem_elems.mp hz) (ZFSet.notMem_empty z)
  | (n + 1) => by
    classical
    have hset : ZFSet.elems (vNum (n + 1)) (vNum_hf (n + 1))
        = insert (vNum n) (ZFSet.elems (vNum n) (vNum_hf n)) := by
      refine Finset.ext fun z => ?_
      show z ∈ ZFSet.elems (insert (vNum n) (vNum n)) (vNum_hf (n + 1))
          ↔ z ∈ insert (vNum n) (ZFSet.elems (vNum n) (vNum_hf n))
      rw [ZFSet.mem_elems_insert (vNum_hf n) (vNum_hf (n + 1)), Finset.mem_insert]
    rw [hset, Finset.card_insert_of_notMem (by
      intro hmem
      exact vNum_self_notMem n (ZFSet.mem_elems.mp hmem)), vNum_card n]

/-- **Membership in a von Neumann numeral**: its elements are exactly the earlier numerals. -/
public theorem vNum_mem_iff : ∀ (n : ℕ) (v : ZFSet.{u}), v ∈ vNum n ↔ ∃ j, j < n ∧ v = vNum j
  | 0, v => by
    constructor
    · intro h
      exact absurd h (ZFSet.notMem_empty v)
    · rintro ⟨j, hj, -⟩
      exact absurd hj (Nat.not_lt_zero j)
  | (n + 1), v => by
    have hstep : v ∈ vNum (n + 1) ↔ v = vNum n ∨ v ∈ vNum n := by
      show v ∈ insert (vNum n) (vNum n) ↔ v = vNum n ∨ v ∈ vNum n
      rw [ZFSet.mem_insert_iff]
    rw [hstep, vNum_mem_iff n v]
    constructor
    · rintro (rfl | ⟨j, hj, hv⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, hv⟩
    · rintro ⟨j, hj, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact Or.inr ⟨j, hj', hv⟩
      · exact Or.inl hv

/-- **The von Neumann numerals are transitive.** -/
public theorem vNum_transitive (n : ℕ) : ∀ v ∈ vNum n, ∀ w ∈ v, w ∈ vNum n := by
  intro v hv w hw
  obtain ⟨j, hj, rfl⟩ := (vNum_mem_iff n v).mp hv
  obtain ⟨i, hi, rfl⟩ := (vNum_mem_iff j w).mp hw
  exact (vNum_mem_iff n (vNum i)).mpr ⟨i, lt_trans hi hj, rfl⟩

/-- **The von Neumann numerals are injective**: the index is recoverable from the set. -/
public theorem vNum_injective {n m : ℕ} (h : vNum.{u} n = vNum.{u} m) : n = m := by
  -- `setCard` is a plain function of the set, so rewriting a set *equality* is legal here;
  -- `elems`'s `HF` argument is what usually blocks the rewrite.
  have h1 : ZFSet.setCard (vNum.{u} n) = ZFSet.setCard (vNum.{u} m) := by rw [h]
  rw [ZFSet.setCard_eq (vNum_hf n), ZFSet.setCard_eq (vNum_hf m), vNum_card, vNum_card] at h1
  exact h1

/-- **The numerals have rank their index.** -/
public theorem vNum_rank : ∀ n : ℕ, ZFSet.rank (vNum.{u} n) = (n : Ordinal.{u}) := by
  intro n
  refine le_antisymm ?_ ?_
  · -- `rank (vNum n) ≤ n`
    rw [ZFSet.rank_le_iff]
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (vNum_mem_iff n y).mp hy
    rw [vNum_rank k]
    exact_mod_cast hk
  · -- `n ≤ rank (vNum n)`
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact zero_le
    · have hmem : vNum.{u} (n - 1) ∈ vNum.{u} n := by
        refine (vNum_mem_iff n _).mpr ⟨n - 1, ?_, rfl⟩
        omega
      have hlt : ((n - 1 : ℕ) : Ordinal.{u}) < ZFSet.rank (vNum.{u} n) := by
        rw [← vNum_rank (n - 1)]
        exact ZFSet.rank_lt_of_mem hmem
      have hsucc : ((n : ℕ) : Ordinal.{u}) = Order.succ ((n - 1 : ℕ) : Ordinal.{u}) := by
        conv_lhs => rw [show n = (n - 1).succ from by omega]
        rw [Ordinal.natCast_succ]
      rw [hsucc]
      exact Order.succ_le_iff.mpr hlt

end Von
