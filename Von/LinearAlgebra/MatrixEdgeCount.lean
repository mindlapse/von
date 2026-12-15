module

public import Von.LinearAlgebra.MembershipMatrix
public import Von.SetTheory.VNumCharacterisation
public import Von.SetTheory.EncInclusion
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Von.LinearAlgebra.ZeroOneLemma
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Von.LinearAlgebra.MatrixCast

set_option autoImplicit false

/-!
# The entry sum of the membership matrix is the edge count

    entrySum_memMatrixTC :  ∑ a, ∑ b, (memMatrixTC x h ℕ) a b  =  edgeCount x h

This transports the `E`-programme into the matrix bridge: the quantitative invariant `E`, which carries the ladder
`width − 1 ≤ E ≤ C(width,2)`, the rank-profile refinement and the numeral characterisation, is exactly the total weight of the
`0/1` membership matrix. Every theorem about `E` is therefore a theorem about entry sums of these matrices.

Two infrastructure facts were needed and are now in the library: `Von.sum_tcVerts` (sums over `tcVerts` are sums over `tc x h`)
and `Von.mem_vertexMembers` (membership in `vertexMembers`, since that definition is opaque across module boundaries).
-/

open ZFSet Classical
open scoped BigOperators
universe u

variable {x : ZFSet.{u}}

namespace Von

/-- `(tc x h).filter (· ∈ a)` is `vertexMembers`, stated without unfolding the opaque definition. -/
public theorem filter_mem_eq_vertexMembers {x : ZFSet.{u}} (h : ZFSet.HF x) (a : ZFSet.{u}) :
    (ZFSet.tc x h).filter (fun v => v ∈ a) = vertexMembers x h a := by
  classical
  ext z
  rw [Finset.mem_filter, mem_vertexMembers h]

/-- **The membership matrix's entry sum is the edge count.** -/
public theorem entrySum_memMatrixTC {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∑ a : tcVerts x h, ∑ b : tcVerts x h, memMatrixTC x h ℕ a b) = ZFSet.edgeCount x h := by
  classical
  have hterm : ∀ (b a : tcVerts x h),
      memMatrixTC x h ℕ a b = if ((a : ZFSet.{u}) ∈ (b : ZFSet.{u})) then (1 : ℕ) else 0 := by
    intro b a
    by_cases hmem : ((a : ZFSet.{u}) ∈ (b : ZFSet.{u}))
    · simp only [memMatrixTC, adjMatrix, tcGraph, hmem, if_true]
    · simp only [memMatrixTC, adjMatrix, tcGraph, hmem, if_false]
  calc ∑ a : tcVerts x h, ∑ b : tcVerts x h, memMatrixTC x h ℕ a b
      = ∑ a : tcVerts x h, ∑ b : tcVerts x h,
          (if ((a : ZFSet.{u}) ∈ (b : ZFSet.{u})) then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm b a
    _ = ∑ b : tcVerts x h, ∑ a : tcVerts x h,
          (if ((a : ZFSet.{u}) ∈ (b : ZFSet.{u})) then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ b : tcVerts x h, (ZFSet.elems (b : ZFSet.{u}) (ZFSet.HF.of_mem_tc h b.2)).card := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sum_tcVerts x h (fun v => if v ∈ (b : ZFSet.{u}) then (1 : ℕ) else 0)]
        rw [← Finset.card_filter, filter_mem_eq_vertexMembers h (b : ZFSet.{u})]
        exact congrArg Finset.card (vertexMembers_eq_elems h b.2)
    _ = ∑ b : tcVerts x h, (enc (b : ZFSet.{u}) (ZFSet.HF.of_mem_tc h b.2)).bitIndices.length := by
        exact Finset.sum_congr rfl fun b _ => card_eq_bitIndices_length (ZFSet.HF.of_mem_tc h b.2)
    _ = ZFSet.edgeCount x h := (edgeCount_eq_sum_bitIndices x h).symm

/-- **The matrix bound, transported from the set theorem.**  `E ≤ width(width−1)` becomes: the total weight of the `0/1`
membership matrix is at most `n(n−1)`, where `n` is the number of vertices.  (The strictly-triangular shape of the matrix
against the `∈`-order is what forces this; no linear-algebra input is used.) -/
public theorem two_mul_entrySum_le (x : ZFSet.{u}) (h : ZFSet.HF x) :
    2 * (∑ a : tcVerts x h, ∑ b : tcVerts x h, memMatrixTC x h ℕ a b)
      ≤ (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1) := by
  rw [entrySum_memMatrixTC h]
  exact two_mul_edgeCount_le x h

/-- **The matrix characterisation, transported.**  The entry sum is maximal (`2·sum = n(n−1)`) exactly for the numerals — so
"the `0/1` membership matrix is as heavy as a strictly upper-triangular matrix can be" characterises the von Neumann numerals. -/
public theorem two_mul_entrySum_eq_iff (x : ZFSet.{u}) (h : ZFSet.HF x) :
    2 * (∑ a : tcVerts x h, ∑ b : tcVerts x h, memMatrixTC x h ℕ a b)
        = (ZFSet.tc x h).card * ((ZFSet.tc x h).card - 1)
      ↔ ∃ n : ℕ, x = vNum.{u} n := by
  rw [entrySum_memMatrixTC h]
  exact two_mul_edgeCount_eq_iff h

/-- **The membership matrix is transitive as a relation exactly on the numerals.** -/
public theorem memMatrix_transitive_iff_numeral {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (∀ a b c : tcVerts x h, memMatrixTC x h ℕ a b ≠ 0 →
        memMatrixTC x h ℕ b c ≠ 0 → memMatrixTC x h ℕ a c ≠ 0)
      ↔ ∃ n : ℕ, x = vNum.{u} n := by
  classical
  have hne : ∀ (p q : tcVerts x h), memMatrixTC x h ℕ p q ≠ 0 ↔ ((p : ZFSet.{u}) ∈ (q : ZFSet.{u})) := by
    intro p q
    constructor
    · intro hp
      by_contra hnot
      apply hp
      simp only [memMatrixTC, adjMatrix, tcGraph, hnot, if_false]
    · intro hp
      rw [show memMatrixTC x h ℕ p q = if ((p : ZFSet.{u}) ∈ (q : ZFSet.{u})) then (1 : ℕ) else 0 from by
        by_cases hpq : ((p : ZFSet.{u}) ∈ (q : ZFSet.{u}))
        · simp only [memMatrixTC, adjMatrix, tcGraph, hpq, if_true]
        · simp only [memMatrixTC, adjMatrix, tcGraph, hpq, if_false]]
      rw [if_pos hp]
      exact one_ne_zero
  rw [← transitive_vertices_iff_vNum h]
  constructor
  · intro hmat v hv y hy z hz
    have hytc : y ∈ ZFSet.tc x h := ZFSet.tc_closed h hv hy
    have hztc : z ∈ ZFSet.tc x h := ZFSet.tc_closed h hytc hz
    have h1 : memMatrixTC x h ℕ ⟨z, hztc⟩ ⟨y, hytc⟩ ≠ 0 := (hne _ _).mpr hz
    have h2 : memMatrixTC x h ℕ ⟨y, hytc⟩ ⟨v, hv⟩ ≠ 0 := (hne _ _).mpr hy
    exact (hne _ _).mp (hmat ⟨z, hztc⟩ ⟨y, hytc⟩ ⟨v, hv⟩ h1 h2)
  · intro htrans a b c hab hbc
    exact (hne a c).mpr
      ((ZFSet.isTransitive_iff_mem_trans.mp (htrans (c : ZFSet.{u}) c.2)) ((hne a b).mp hab) ((hne b c).mp hbc))

/-- **No vertex of the closure contains the root.** -/
public theorem not_mem_of_mem_tc {x : ZFSet.{u}} (h : ZFSet.HF x) {a : ZFSet.{u}}
    (ha : a ∈ ZFSet.tc x h) : x ∉ a := by
  intro hxa
  have h1 : ZFSet.rank x < ZFSet.rank a := ZFSet.rank_lt_of_mem hxa
  have h2 : ZFSet.rank a ≤ ZFSet.rank x := ZFSet.rank_le_of_mem_tc h ha
  exact absurd h1 (not_lt.mpr h2)

/-- **The root's row of the membership matrix is identically zero.** -/
public theorem row_root_eq_zero {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℚ).row ⟨x, ZFSet.self_mem_tc h⟩ = 0 := by
  funext a
  have hnm : x ∉ (a : ZFSet.{u}) := not_mem_of_mem_tc h a.2
  show (if x ∈ (a : ZFSet.{u}) then (1 : ℚ) else 0) = 0
  simp only [hnm, ite_false]

/-- **The rank of the membership matrix is at most `width − 1`.** -/
public theorem rank_memMatrixTC_le {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℚ).rank ≤ (ZFSet.tc x h).card - 1 := by
  classical
  set root : tcVerts x h := ⟨x, ZFSet.self_mem_tc h⟩ with hroot
  set s : Finset (tcVerts x h) := Finset.univ.erase root with hs
  have hz : Function.support (memMatrixTC x h ℚ).row ⊆ s := by
    intro b hb
    rw [Finset.mem_coe, hs, Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ b⟩
    rintro rfl
    simp only [Function.mem_support] at hb
    rw [show (memMatrixTC x h ℚ).row root = 0 from row_root_eq_zero h] at hb
    exact hb rfl
  have hcard : s.card = (ZFSet.tc x h).card - 1 := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ, Fintype.card_coe]
  calc (memMatrixTC x h ℚ).rank ≤ s.card := Matrix.rank_le_card_of_support_subset _ s hz
    _ = (ZFSet.tc x h).card - 1 := hcard

/-- Set rank is monotone along a membership chain, **up to the length of the chain**.  The bound `j ≤ m` is
essential: a chain that increases for every natural number cannot exist in a hereditarily finite set, so the unrestricted
statement would be vacuous (see `VON-C-000154`). -/
public theorem rank_mono_of_chain {a : ℕ → ZFSet.{u}} {m : ℕ} (hn : ∀ i, i < m → a i ∈ a (i + 1)) :
    ∀ i j, i ≤ j → j ≤ m → ZFSet.rank (a i) ≤ ZFSet.rank (a j) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k _ ih =>
    intro hk
    exact (ih (by omega)).trans (le_of_lt (ZFSet.rank_lt_of_mem (hn k (by omega))))

/-- **A membership chain of length `m` forces the matrix rank to be at least `m`.**

The chain is only required to be a chain **on `0, …, m`**: `a i ∈ a (i+1)` for `i < m`.  Requiring it for all `i : ℕ` would make the
hypothesis unsatisfiable in a hereditarily finite set, and the theorem vacuous. -/
public theorem chain_le_rank {x : ZFSet.{u}} (h : ZFSet.HF x) {a : ℕ → ZFSet.{u}} {m : ℕ}
    (hmem : ∀ i, i ≤ m → a i ∈ ZFSet.tc x h) (hn : ∀ i, i < m → a i ∈ a (i + 1)) :
    m ≤ (memMatrixTC x h ℚ).rank := by
  classical
  have hmono := fun i j hij hjm => rank_mono_of_chain hn i j hij hjm
  -- the triangular submatrix
  set row : Fin m → tcVerts x h := fun i => ⟨a (i : ℕ), hmem (i : ℕ) (by omega)⟩ with hrow
  set col : Fin m → tcVerts x h :=
    fun j => ⟨a ((j : ℕ) + 1), hmem ((j : ℕ) + 1) (by omega)⟩ with hcol
  have htri : Matrix.BlockTriangular ((memMatrixTC x h ℚ).submatrix row col) id := by
    intro i j hji
    have hji' : (j : ℕ) < (i : ℕ) := hji
    have hij : ((j : ℕ) + 1) ≤ (i : ℕ) := by omega
    have him : (i : ℕ) ≤ m := by omega
    have hlt : ZFSet.rank (a ((j : ℕ) + 1)) ≤ ZFSet.rank (a (i : ℕ)) := hmono _ _ hij him
    have hnm : ¬ (a (i : ℕ) ∈ a ((j : ℕ) + 1)) :=
      fun hc => absurd (ZFSet.rank_lt_of_mem hc) (not_lt.mpr hlt)
    show ((memMatrixTC x h ℚ).submatrix row col) i j = 0
    show (if a (i : ℕ) ∈ a ((j : ℕ) + 1) then (1 : ℚ) else 0) = 0
    simp only [hnm, ite_false]
  have hdet : ((memMatrixTC x h ℚ).submatrix row col).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro i _
    show (if a (i : ℕ) ∈ a ((i : ℕ) + 1) then (1 : ℚ) else 0) = 1
    simp only [hn (i : ℕ) (by omega), ite_true]
  have hrank : ((memMatrixTC x h ℚ).submatrix row col).rank = m := by
    have hne : ((memMatrixTC x h ℚ).submatrix row col).det ≠ 0 := by
      rw [hdet]; exact one_ne_zero
    rw [Matrix.rank_of_det_ne_zero hne, Fintype.card_fin]
  calc m = ((memMatrixTC x h ℚ).submatrix row col).rank := hrank.symm
    _ ≤ (memMatrixTC x h ℚ).rank := Matrix.rank_submatrix_le _ _ _

/-- **A nonempty set has matrix rank at least one.**  This is `chain_le_rank` at `m = 1`, so it certifies non-vacuity. -/
public theorem one_le_rank_of_ne_empty {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x ≠ ∅) :
    1 ≤ (memMatrixTC x h ℚ).rank := by
  classical
  -- pick a member
  have hex : ∃ y, y ∈ x := by
    by_contra hcon
    apply hx
    ext y
    exact ⟨fun hy => absurd ⟨y, hy⟩ hcon, fun hf => by simp at hf⟩
  obtain ⟨y, hy⟩ := hex
  have hy_tc : y ∈ ZFSet.tc x h := ZFSet.mem_tc_of_mem h hy
  -- the chain y ∈ x
  let a : ℕ → ZFSet.{u} := fun i => if i = 0 then y else x
  have hmem : ∀ i, i ≤ 1 → a i ∈ ZFSet.tc x h := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simpa [a] using hy_tc
    · have h1 : i = 1 := by omega
      subst h1; simpa [a] using ZFSet.self_mem_tc h
  have hn : ∀ i, i < 1 → a i ∈ a (i + 1) := by
    intro i hi
    have h0 : i = 0 := by omega
    subst h0
    show (if (0 : ℕ) = 0 then y else x) ∈ (if (0 : ℕ) + 1 = 0 then y else x)
    simp [hy]
  exact chain_le_rank h hmem hn

/-- A membership chain of length `n` starting at `z` reverses into an **increasing** chain of length `n` ending at `z`. -/
public theorem exists_upChain :
    ∀ n, ∀ z : ZFSet.{u}, ZFSet.MemChain z n →
      ∃ a : ℕ → ZFSet.{u}, a n = z ∧ ∀ i, i < n → a i ∈ a (i + 1) := by
  intro n
  induction n with
  | zero =>
    intro z _
    exact ⟨fun _ => z, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro z hc
    rcases hc with ⟨y, hy, hyc⟩
    obtain ⟨a', htop, hstep⟩ := ih y hyc
    refine ⟨fun i => if i = n + 1 then z else a' i, by simp, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have h1 : i ≠ n + 1 := by omega
      have h2 : i + 1 ≠ n + 1 := by omega
      have hi' : i < n := by omega
      show (if i = n + 1 then z else a' i) ∈ (if i + 1 = n + 1 then z else a' (i + 1))
      rw [ite_eq_right h1, ite_eq_right h2]
      exact hstep i hi'
    · have hieq : i = n := by omega
      have hn1 : (n : ℕ) ≠ n + 1 := by omega
      rw [hieq]
      show (if n = n + 1 then z else a' n) ∈ (if n + 1 = n + 1 then z else a' (n + 1))
      rw [ite_eq_right hn1, ite_eq_left rfl, htop]
      exact hy

/-- **Every `n` below the set rank is at most the matrix rank.** -/
public theorem nat_le_rank_memMatrixTC {x : ZFSet.{u}} (h : ZFSet.HF x) {n : ℕ}
    (hn : (n : Ordinal.{u}) ≤ ZFSet.rank x) : n ≤ (memMatrixTC x h ℚ).rank := by
  classical
  obtain ⟨a, htop, hstep⟩ := exists_upChain n x ((ZFSet.memChain_iff x n).mpr hn)
  refine chain_le_rank h ?_ hstep
  intro i hi
  -- `a i` is reached from `a n = x` by descending through membership, so it lies in `tc x`
  have key : ∀ (d i : ℕ), i + d = n → a i ∈ ZFSet.tc x h := by
    intro d
    induction d with
    | zero =>
      intro i hsum
      have hix : i = n := by omega
      subst hix
      rw [htop]
      exact ZFSet.self_mem_tc h
    | succ d ihd =>
      intro i hsum
      have hlt : i < n := by omega
      have hmem : a i ∈ a (i + 1) := hstep i hlt
      have hnext : a (i + 1) ∈ ZFSet.tc x h := ihd (i + 1) (by omega)
      exact ZFSet.tc_closed h hnext hmem
  exact key (n - i) i (by omega)

/-- **The sandwich, lower end: the set rank is at most the matrix rank.** -/
public theorem rank_le_rank_memMatrixTC {x : ZFSet.{u}} (h : ZFSet.HF x) :
    ZFSet.rank x ≤ ((memMatrixTC x h ℚ).rank : Ordinal.{u}) := by
  classical
  obtain ⟨n, hn⟩ := h.exists_rank_le_nat
  have hex : ∃ k : ℕ, ZFSet.rank x ≤ (k : Ordinal.{u}) := ⟨n, hn⟩
  set N := Nat.find hex with hN
  have hNle : ZFSet.rank x ≤ (N : Ordinal.{u}) := Nat.find_spec hex
  have hNmin : ∀ k : ℕ, ZFSet.rank x ≤ (k : Ordinal.{u}) → N ≤ k :=
    fun k hk => Nat.find_min' hex hk
  have hrank_eq : ZFSet.rank x = (N : Ordinal.{u}) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0] at hNle ⊢
      exact le_antisymm hNle zero_le
    · have hprev : ¬ (ZFSet.rank x ≤ ((N - 1 : ℕ) : Ordinal.{u})) := by
        intro hle
        have hcontra := hNmin (N - 1) hle
        omega
      have hlt : ((N - 1 : ℕ) : Ordinal.{u}) < ZFSet.rank x := not_le.mp hprev
      have hsucc : ((N : ℕ) : Ordinal.{u}) = Order.succ (((N - 1 : ℕ) : Ordinal.{u})) := by
        conv_lhs => rw [show N = (N - 1) + 1 from by omega]
        rw [Nat.cast_add_one, Order.succ_eq_add_one]
      rw [hsucc] at hNle ⊢
      exact le_antisymm hNle (Order.succ_le_iff.mpr hlt)
  have hnat : N ≤ (memMatrixTC x h ℚ).rank := nat_le_rank_memMatrixTC h (le_of_eq hrank_eq.symm)
  rw [hrank_eq]
  exact_mod_cast hnat

/-- **Every `i ≤ N` occurs as the rank of a vertex of the closure**, when `rank x = ↑N`. -/
public theorem exists_mem_tc_rank_eq {x : ZFSet.{u}} (h : ZFSet.HF x) {N : ℕ}
    (hN : ZFSet.rank x = (N : Ordinal.{u})) :
    ∀ i, i ≤ N → ∃ v ∈ ZFSet.tc x h, ZFSet.rank v = (i : Ordinal.{u}) := by
  classical
  -- the maximal chain
  have hchain : ZFSet.MemChain x N := (ZFSet.memChain_iff x N).mpr (le_of_eq hN.symm)
  obtain ⟨a, htop, hstep⟩ := exists_upChain N x hchain
  -- chain elements lie in the closure
  have hmem : ∀ i, i ≤ N → a i ∈ ZFSet.tc x h := by
    intro i hi
    have key : ∀ (d i : ℕ), i + d = N → a i ∈ ZFSet.tc x h := by
      intro d
      induction d with
      | zero =>
        intro i hsum
        have hix : i = N := by omega
        subst hix
        rw [htop]
        exact ZFSet.self_mem_tc h
      | succ d ihd =>
        intro i hsum
        have hlt : i < N := by omega
        exact ZFSet.tc_closed h (ihd (i + 1) (by omega)) (hstep i hlt)
    exact key (N - i) i (by omega)
  -- lower bound: the ranks increase, so `↑i ≤ rank (a i)`
  have hlower : ∀ i, i ≤ N → (i : Ordinal.{u}) ≤ ZFSet.rank (a i) := by
    intro i
    induction i with
    | zero => intro _; exact zero_le
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have hlt : ZFSet.rank (a k) < ZFSet.rank (a (k + 1)) := ZFSet.rank_lt_of_mem (hstep k hkN)
      have hsucc : ((k + 1 : ℕ) : Ordinal.{u}) = Order.succ (k : Ordinal.{u}) := by
        rw [Nat.cast_add_one, Order.succ_eq_add_one]
      rw [hsucc]
      exact Order.succ_le_iff.mpr (lt_of_le_of_lt (ih (by omega)) hlt)
  -- upper bound: the top is `↑N`, so `rank (a i) ≤ ↑i`
  have hupper : ∀ (d i : ℕ), i + d = N → ZFSet.rank (a i) ≤ (i : Ordinal.{u}) := by
    intro d
    induction d with
    | zero =>
      intro i hsum
      have hix : i = N := by omega
      subst hix
      rw [htop, hN]
    | succ d ihd =>
      intro i hsum
      have hilt : i < N := by omega
      have hlt : ZFSet.rank (a i) < ZFSet.rank (a (i + 1)) := ZFSet.rank_lt_of_mem (hstep i hilt)
      have hib : ZFSet.rank (a (i + 1)) ≤ ((i + 1 : ℕ) : Ordinal.{u}) := ihd (i + 1) (by omega)
      have hsucc : ((i + 1 : ℕ) : Ordinal.{u}) = Order.succ (i : Ordinal.{u}) := by
        rw [Nat.cast_add_one, Order.succ_eq_add_one]
      rw [hsucc] at hib
      exact Order.lt_succ_iff.mp (lt_of_lt_of_le hlt hib)
  intro i hi
  exact ⟨a i, hmem i hi, le_antisymm (hupper (N - i) i (by omega)) (hlower i hi)⟩

/-- **Every ordinal at most a natural number is a natural number.** -/
public theorem exists_natCast_of_le {o : Ordinal.{u}} :
    ∀ (N : ℕ), o ≤ (N : Ordinal.{u}) → ∃ i ≤ N, o = (i : Ordinal.{u}) := by
  intro N
  induction N with
  | zero =>
    intro h
    refine ⟨0, le_rfl, le_antisymm h zero_le⟩
  | succ N ih =>
    intro h
    rcases lt_or_ge o ((N : Ordinal.{u}) + 1) with hlt | hge
    · have hlt' : o < Order.succ (N : Ordinal.{u}) := by
        rw [Order.succ_eq_add_one]; exact hlt
      obtain ⟨i, hiN, rfl⟩ := ih (Order.lt_succ_iff.mp hlt')
      exact ⟨i, Nat.le_succ_of_le hiN, rfl⟩
    · refine ⟨N + 1, le_rfl, le_antisymm h ?_⟩
      rw [Nat.cast_add_one]
      exact hge

/-- **A hereditarily finite set has a natural rank.** -/
public theorem exists_rank_eq_natCast {x : ZFSet.{u}} (h : ZFSet.HF x) :
    ∃ N : ℕ, ZFSet.rank x = (N : Ordinal.{u}) := by
  obtain ⟨n, hn⟩ := h.exists_rank_le_nat
  obtain ⟨N, _, hN⟩ := exists_natCast_of_le n hn
  exact ⟨N, hN⟩

/-- **Distinct ranks bound the width by the height.** -/
public theorem card_le_rank_succ_of_distinct {x : ZFSet.{u}} (h : ZFSet.HF x) {N : ℕ}
    (hN : ZFSet.rank x = (N : Ordinal.{u}))
    (hinj : ∀ u v : tcVerts x h, ZFSet.rank (u : ZFSet.{u}) = ZFSet.rank (v : ZFSet.{u}) → u = v) :
    (ZFSet.tc x h).card ≤ N + 1 := by
  classical
  have hle : ∀ v : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) ≤ (N : Ordinal.{u}) := by
    intro v
    rw [← hN]
    exact ZFSet.rank_le_of_mem_tc h v.2
  choose i hi_le hi_eq using fun v : tcVerts x h => exists_natCast_of_le N (hle v)
  have hinj' : Function.Injective
      (fun v : tcVerts x h => (⟨i v, Nat.lt_succ_of_le (hi_le v)⟩ : Fin (N + 1))) := by
    intro u v huv
    rw [Fin.mk.injEq] at huv
    exact hinj u v (by rw [hi_eq u, hi_eq v, huv])
  have hcard := Fintype.card_le_of_injective _ hinj'
  simpa [Fintype.card_fin, Fintype.card_coe] using hcard

/-- **Sharply many distinct ranks give maximal matrix rank.**  This is the easy half of `VON-E-046`'s H1. -/
public theorem rank_eq_card_sub_one_of_distinct {x : ZFSet.{u}} (h : ZFSet.HF x) {N : ℕ}
    (hN : ZFSet.rank x = (N : Ordinal.{u}))
    (hinj : ∀ u v : tcVerts x h, ZFSet.rank (u : ZFSet.{u}) = ZFSet.rank (v : ZFSet.{u}) → u = v) :
    (memMatrixTC x h ℚ).rank = (ZFSet.tc x h).card - 1 := by
  classical
  have hcard : (ZFSet.tc x h).card ≤ N + 1 := card_le_rank_succ_of_distinct h hN hinj
  have hlower : (ZFSet.tc x h).card - 1 ≤ (memMatrixTC x h ℚ).rank := by
    have hpos : 0 < (ZFSet.tc x h).card := Finset.card_pos.mpr ⟨x, ZFSet.self_mem_tc h⟩
    have h1 : (ZFSet.tc x h).card - 1 ≤ N := by omega
    exact h1.trans (nat_le_rank_memMatrixTC h (le_of_eq hN.symm))
  have hupper : (memMatrixTC x h ℚ).rank ≤ (ZFSet.tc x h).card - 1 := rank_memMatrixTC_le h
  exact le_antisymm hupper hlower

/-- **The sharpness criterion, easy half, without the numerical side condition.** -/
public theorem rank_eq_card_sub_one_of_injective_rank {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hinj : ∀ u v : tcVerts x h, ZFSet.rank (u : ZFSet.{u}) = ZFSet.rank (v : ZFSet.{u}) → u = v) :
    (memMatrixTC x h ℚ).rank = (ZFSet.tc x h).card - 1 := by
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  exact rank_eq_card_sub_one_of_distinct h hN hinj

/-- **The columns of the membership matrix are injective**: two vertices with the same member set coincide. -/
public theorem col_memMatrixTC_injective {x : ZFSet.{u}} (h : ZFSet.HF x) :
    Function.Injective (memMatrixTC x h ℚ).col := by
  classical
  intro u v huv
  apply Subtype.ext
  apply ZFSet.ext
  intro a
  by_cases ha : a ∈ ZFSet.tc x h
  · have hcol := congrFun huv ⟨a, ha⟩
    by_cases h1 : tcGraph x h ⟨a, ha⟩ u <;> by_cases h2 : tcGraph x h ⟨a, ha⟩ v
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · have hcol' : (adjMatrix (tcGraph x h) ℚ) ⟨a, ha⟩ u
          = (adjMatrix (tcGraph x h) ℚ) ⟨a, ha⟩ v := hcol
      rw [adjMatrix, if_pos h1] at hcol'
      rw [adjMatrix, if_neg h2] at hcol'
      norm_num at hcol'
    · have hcol' : (adjMatrix (tcGraph x h) ℚ) ⟨a, ha⟩ u
          = (adjMatrix (tcGraph x h) ℚ) ⟨a, ha⟩ v := hcol
      rw [adjMatrix, if_neg h1] at hcol'
      rw [adjMatrix, if_pos h2] at hcol'
      norm_num at hcol'
    · exact ⟨fun hc => absurd hc h1, fun hc => absurd hc h2⟩
  · have h1 : a ∉ (u : ZFSet.{u}) := fun hc => ha (ZFSet.tc_closed h u.2 hc)
    have h2 : a ∉ (v : ZFSet.{u}) := fun hc => ha (ZFSet.tc_closed h v.2 hc)
    exact ⟨fun hc => absurd hc h1, fun hc => absurd hc h2⟩

/-- **The width floor.**  `|tc x| ≤ 2 ^ rank(A)`, hence `nullity ≥ width − log₂ width`. -/
public theorem width_le_two_pow_rank {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (ZFSet.tc x h).card ≤ 2 ^ (memMatrixTC x h ℚ).rank := by
  classical
  set A := memMatrixTC x h ℚ with hA
  set W : Submodule ℚ (tcVerts x h → ℚ) := Submodule.span ℚ (Set.range A.col) with hW
  have hfin : Module.finrank ℚ W = A.rank := by
    rw [hW, ← Matrix.rank_eq_finrank_span_cols A]
  have hinj : Function.Injective A.col := col_memMatrixTC_injective h
  set S : Finset (tcVerts x h → ℚ) := Finset.univ.image A.col with hS
  have hScard : S.card = (ZFSet.tc x h).card := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hmem : ∀ v ∈ S, v ∈ W := by
    intro v hv
    rw [hS, Finset.mem_image] at hv
    obtain ⟨b, _, rfl⟩ := hv
    exact Submodule.subset_span ⟨b, rfl⟩
  have h01 : ∀ v ∈ S, ∀ i : tcVerts x h, v i = 0 ∨ v i = 1 := by
    intro v hv i
    rw [hS, Finset.mem_image] at hv
    obtain ⟨b, _, rfl⟩ := hv
    show A i b = 0 ∨ A i b = 1
    by_cases hc : tcGraph x h i b
    · right; simp only [hA, memMatrixTC, adjMatrix, if_pos hc]
    · left; simp only [hA, memMatrixTC, adjMatrix, if_neg hc]
  have hbound : S.card ≤ 2 ^ A.rank := by
    have := card_zero_one_le W A.rank (le_of_eq hfin) S hmem h01
    simpa using this
  rw [← hScard]
  exact hbound

/-- **Member-set and up-set indicator spans have equal dimension.** -/
public theorem finrank_span_cols_eq_rows {x : ZFSet.{u}} (h : ZFSet.HF x) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (memMatrixTC x h ℚ).col))
      = Module.finrank ℚ (Submodule.span ℚ (Set.range (memMatrixTC x h ℚ).row)) := by
  rw [← Matrix.rank_eq_finrank_span_cols (memMatrixTC x h ℚ),
    ← Matrix.rank_eq_finrank_span_row (memMatrixTC x h ℚ)]

/-- **Elementwise form of `A *ᵥ c`.**  The `ite` keeps the predicate as `tcGraph` so that the `Decidable` instance matches the one
used in the definition (`VON-C-000162`'s lesson, mechanised). -/
public theorem memMatrixTC_mulVec_apply {x : ZFSet.{u}} (h : ZFSet.HF x) (c : tcVerts x h → ℚ)
    (a : tcVerts x h) :
    (memMatrixTC x h ℚ).mulVec c a
      = ∑ v : tcVerts x h, (if tcGraph x h a v then c v else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, memMatrixTC, adjMatrix]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

/-- Membership and `tcGraph` agree. -/
public theorem tcGraph_iff {x : ZFSet.{u}} (h : ZFSet.HF x) (a v : tcVerts x h) :
    tcGraph x h a v ↔ (a : ZFSet.{u}) ∈ (v : ZFSet.{u}) := Iff.rfl

/-- **Entrywise form with membership decidability.**  `memMatrixTC_apply` states an entry as `if a ∈ v then 1 else 0` rather than through
`tcGraph`.  The two propositions are the same (`tcGraph_iff` is `Iff.rfl`), but the *instances* are not interchangeable: `DecidableEq ZFSet`
is not a global instance, so `Decidable (↑a ∈ ↑b)` is not synthesised at a statement position unless `Classical.propDecidable` is local.

This corrects a recorded diagnosis: the earlier blocker was described as a mismatch between `propDecidable (tcGraph x h a b)` and
`Decidable (a ∈ ↑u)`; in fact elaboration failed one step earlier, at the statement itself.  Branching on the proposition first, with the
classical instance in scope, settles both forms at once — which is what unblocks `Matrix.submatrix` computations. -/
public theorem memMatrixTC_apply {x : ZFSet.{u}} (h : ZFSet.HF x) (a b : tcVerts x h) :
    memMatrixTC x h ℚ a b = if (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) then 1 else 0 := by
  classical
  by_cases hp : (a : ZFSet.{u}) ∈ (b : ZFSet.{u})
  · have hg : tcGraph x h a b := (tcGraph_iff h a b).mpr hp
    simp only [memMatrixTC, adjMatrix, hg, hp]
  · have hg : ¬ tcGraph x h a b := fun hc => hp ((tcGraph_iff h a b).mp hc)
    simp only [memMatrixTC, adjMatrix, hg, hp]



/-- **`ker A` is the space of balanced weight systems.** -/
public theorem memMatrixTC_mulVec_eq_zero_iff {x : ZFSet.{u}} (h : ZFSet.HF x)
    (c : tcVerts x h → ℚ) :
    (memMatrixTC x h ℚ).mulVec c = 0
      ↔ ∀ a : tcVerts x h, ∑ v : tcVerts x h, (if tcGraph x h a v then c v else 0) = 0 := by
  constructor
  · intro hc a
    have := congrFun hc a
    simpa only [memMatrixTC_mulVec_apply h c a, Pi.zero_apply] using this
  · intro hc
    funext a
    rw [memMatrixTC_mulVec_apply h c a, hc a]
    rfl

/-- **The empty set belongs to every closure.** -/
public theorem empty_mem_tc {x : ZFSet.{u}} (h : ZFSet.HF x) : (∅ : ZFSet.{u}) ∈ ZFSet.tc x h := by
  classical
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  obtain ⟨v, hv, hvr⟩ := exists_mem_tc_rank_eq h hN 0 (Nat.zero_le N)
  have hv0 : v = ∅ := by
    by_contra hne
    have hex : ∃ y, y ∈ v := by
      by_contra hcon
      apply hne
      ext y
      exact ⟨fun hy => absurd ⟨y, hy⟩ hcon, fun hf => by simp at hf⟩
    obtain ⟨y, hy⟩ := hex
    have hlt : ZFSet.rank y < ZFSet.rank v := ZFSet.rank_lt_of_mem hy
    rw [hvr] at hlt
    exact absurd hlt (not_lt.mpr (zero_le))
  rwa [hv0] at hv

/-- **The empty set's indicator is in the kernel**: the column of `∅` vanishes. -/
public theorem memMatrixTC_mulVec_single_empty {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℚ).mulVec
      (Pi.single (⟨∅, empty_mem_tc h⟩ : tcVerts x h) (1 : ℚ)) = 0 := by
  classical
  rw [memMatrixTC_mulVec_eq_zero_iff h]
  intro a
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : v = (⟨∅, empty_mem_tc h⟩ : tcVerts x h)
  · subst hv
    have hnm : ¬ tcGraph x h a ⟨∅, empty_mem_tc h⟩ := by
      show ¬ ((a : ZFSet.{u}) ∈ (∅ : ZFSet.{u}))
      simp
    simp only [hnm, ite_false]
  · simp only [Pi.single_eq_of_ne hv]
    split <;> rfl

/-- **The kernel is nontrivial**: the empty set's indicator is a nonzero kernel vector.  This is the first half of the counting bound
`nullity ≥ |L_r|`: `nullity ≥ 1` for every hereditarily finite `x`, with no hypothesis at all. -/
public theorem ker_memMatrixTC_ne_bot {x : ZFSet.{u}} (h : ZFSet.HF x) :
    LinearMap.ker (memMatrixTC x h ℚ).mulVecLin ≠ ⊥ := by
  classical
  refine Submodule.ne_bot_iff _ |>.mpr
    ⟨Pi.single (⟨∅, empty_mem_tc h⟩ : tcVerts x h) (1 : ℚ), ?_, ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact memMatrixTC_mulVec_single_empty h
  · intro hzero
    have hval := congrFun hzero (⟨∅, empty_mem_tc h⟩ : tcVerts x h)
    rw [Pi.single_eq_same, Pi.zero_apply] at hval
    exact one_ne_zero hval

/-- A vertex of rank zero is the empty set. -/
public theorem eq_empty_of_rank_eq_zero {v : ZFSet.{u}} (hv : ZFSet.rank v = (0 : Ordinal.{u})) :
    v = ∅ := by
  by_contra hne
  have hex : ∃ y, y ∈ v := by
    by_contra hcon
    apply hne
    ext y
    exact ⟨fun hy => absurd ⟨y, hy⟩ hcon, fun hf => by simp at hf⟩
  obtain ⟨y, hy⟩ := hex
  have hlt : ZFSet.rank y < ZFSet.rank v := ZFSet.rank_lt_of_mem hy
  rw [hv] at hlt
  exact absurd hlt (not_lt.mpr zero_le)

/-- **Level reduction.**  Weight systems decouple by level. -/
public theorem kernel_level_reduction {x : ZFSet.{u}} (h : ZFSet.HF x) {c : tcVerts x h → ℚ}
    (hc : (memMatrixTC x h ℚ).mulVec c = 0) {r : ℕ}
    (hsup : ∀ v : tcVerts x h, c v ≠ 0 → ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u}))
    {a : tcVerts x h} (ha : ZFSet.rank (a : ZFSet.{u}) = ((r - 1 : ℕ) : Ordinal.{u})) :
    ∑ v : tcVerts x h,
      (if tcGraph x h a v ∧ ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u}) then c v else 0) = 0 := by
  classical
  have h0 : ∑ v : tcVerts x h, (if tcGraph x h a v then c v else 0) = 0 :=
    (memMatrixTC_mulVec_eq_zero_iff h c).mp hc a
  have hsum : (∑ v : tcVerts x h,
        (if tcGraph x h a v ∧ ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u}) then c v else 0))
      = ∑ v : tcVerts x h, (if tcGraph x h a v then c v else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hg : tcGraph x h a v
    · by_cases hv0 : c v = 0
      · simp [hg, hv0]
      · have hlt : ZFSet.rank (a : ZFSet.{u}) < ZFSet.rank (v : ZFSet.{u}) := ZFSet.rank_lt_of_mem hg
        have hle : ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u}) := hsup v hv0
        have heq : ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u}) := by
          rcases Nat.eq_zero_or_pos r with hr0 | hrpos
          · rw [hr0] at hle ⊢
            exact le_antisymm hle zero_le
          · have hsucc : ((r : ℕ) : Ordinal.{u}) = Order.succ (((r - 1 : ℕ) : Ordinal.{u})) := by
              conv_lhs => rw [show r = (r - 1) + 1 from by omega]
              rw [Nat.cast_add_one, Order.succ_eq_add_one]
            have hsa : Order.succ (((r - 1 : ℕ) : Ordinal.{u})) ≤ ZFSet.rank (v : ZFSet.{u}) := by
              refine Order.succ_le_iff.mpr ?_
              rw [← ha]
              exact hlt
            rw [hsucc] at hle ⊢
            exact le_antisymm hle hsa
        simp [hg, heq]
    · simp [hg]
  rw [hsum, h0]

/-- Along a non-trivial descending chain the rank strictly drops. -/
public theorem rank_lt_of_reach_ne {x : ZFSet.{u}} (h : ZFSet.HF x) {v : ZFSet.{u}}
    (hr : ZFSet.Reach x v) (hne : v ≠ x) : ZFSet.rank v < ZFSet.rank x := by
  induction hr with
  | refl => exact absurd rfl hne
  | step hy hz ih =>
    exact lt_of_lt_of_le (ZFSet.rank_lt_of_mem hz)
      (ZFSet.rank_le_of_mem_tc h (ZFSet.mem_tc.mpr hy))

/-- **The root is the only vertex of maximal rank.** -/
public theorem eq_root_of_rank_eq {x : ZFSet.{u}} (h : ZFSet.HF x) {v : ZFSet.{u}}
    (hv : v ∈ ZFSet.tc x h) (hr : ZFSet.rank v = ZFSet.rank x) : v = x := by
  by_contra hne
  have hlt := rank_lt_of_reach_ne h (ZFSet.mem_tc.mp hv) hne
  exact absurd hr (ne_of_lt hlt)

/-- **The root carries zero weight in every balanced weight system.** -/
public theorem kernel_weight_root_eq_zero {x : ZFSet.{u}} (h : ZFSet.HF x) (hx : x ≠ ∅)
    {c : tcVerts x h → ℚ} (hc : (memMatrixTC x h ℚ).mulVec c = 0) :
    c ⟨x, ZFSet.self_mem_tc h⟩ = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · exfalso
      apply hx
      have : ZFSet.rank x = (0 : Ordinal.{u}) := by rw [hN, h0]; simp
      exact eq_empty_of_rank_eq_zero this
    · exact hpos
  have hcast : ((N : ℕ) : Ordinal.{u}) = Order.succ (((N - 1 : ℕ) : Ordinal.{u})) := by
    conv_lhs => rw [show N = (N - 1) + 1 from by omega]
    rw [Nat.cast_add_one, Order.succ_eq_add_one]
  -- a member of `x` of rank `↑(N-1)`
  have hlt : ((N - 1 : ℕ) : Ordinal.{u}) < ZFSet.rank x := by
    rw [hN, hcast]
    exact Order.lt_succ_iff.mpr le_rfl
  obtain ⟨y, hy, hyge⟩ := (ZFSet.lt_rank_iff).mp hlt
  have hyrank : ZFSet.rank y = ((N - 1 : ℕ) : Ordinal.{u}) := by
    have hmem : ZFSet.rank y < ZFSet.rank x := ZFSet.rank_lt_of_mem hy
    rw [hN, hcast] at hmem
    exact le_antisymm (Order.lt_succ_iff.mp hmem) hyge
  -- the level reduction at `y`
  have hred := kernel_level_reduction h hc
    (r := N) (fun v _ => by
      have hv := ZFSet.rank_le_of_mem_tc h v.2
      rwa [hN] at hv)
    (a := ⟨y, ZFSet.mem_tc_of_mem h hy⟩) (by simpa using hyrank)
  -- the collapsed sum is exactly the root's weight
  have hcollapse : (∑ v : tcVerts x h,
        (if tcGraph x h (⟨y, ZFSet.mem_tc_of_mem h hy⟩ : tcVerts x h) v
            ∧ ZFSet.rank (v : ZFSet.{u}) = ((N : ℕ) : Ordinal.{u}) then c v else 0))
      = c ⟨x, ZFSet.self_mem_tc h⟩ := by
    have hcond : tcGraph x h (⟨y, ZFSet.mem_tc_of_mem h hy⟩ : tcVerts x h)
        ⟨x, ZFSet.self_mem_tc h⟩
        ∧ ZFSet.rank ((⟨x, ZFSet.self_mem_tc h⟩ : tcVerts x h) : ZFSet.{u})
            = ((N : ℕ) : Ordinal.{u}) := ⟨hy, by simpa using hN⟩
    rw [Finset.sum_eq_single (⟨x, ZFSet.self_mem_tc h⟩ : tcVerts x h)]
    · rw [if_pos hcond]
    · intro v _ hvcase
      by_cases hg : tcGraph x h (⟨y, ZFSet.mem_tc_of_mem h hy⟩ : tcVerts x h) v
          ∧ ZFSet.rank (v : ZFSet.{u}) = ((N : ℕ) : Ordinal.{u})
      · exfalso
        obtain ⟨-, hg2⟩ := hg
        exact hvcase (Subtype.ext (eq_root_of_rank_eq h v.2 (by rw [hN]; exact hg2)))
      · simp only [hg, ite_false]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hcollapse] at hred
  exact hred

/-- **A singleton level carries no weight** (for levels above the bottom). -/
public theorem kernel_weight_eq_zero_of_singleton_level {x : ZFSet.{u}} (h : ZFSet.HF x)
    {c : tcVerts x h → ℚ} (hc : (memMatrixTC x h ℚ).mulVec c = 0) {r : ℕ} (hrpos : 0 < r)
    (hsup : ∀ w : tcVerts x h, c w ≠ 0 → ZFSet.rank (w : ZFSet.{u}) ≤ (r : Ordinal.{u}))
    {v : tcVerts x h} (hrv : ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u}))
    (huniq : ∀ w : tcVerts x h, ZFSet.rank (w : ZFSet.{u}) = (r : Ordinal.{u}) → w = v) :
    c v = 0 := by
  classical
  by_contra hcv
  -- a member of `v` of rank `↑(r-1)`
  have hcast : ((r : ℕ) : Ordinal.{u}) = Order.succ (((r - 1 : ℕ) : Ordinal.{u})) := by
    conv_lhs => rw [show r = (r - 1) + 1 from by omega]
    rw [Nat.cast_add_one, Order.succ_eq_add_one]
  have hlt : ((r - 1 : ℕ) : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) := by
    rw [hrv, hcast]
    exact Order.lt_succ_iff.mpr le_rfl
  obtain ⟨y, hy, hyge⟩ := (ZFSet.lt_rank_iff).mp hlt
  have hyrank : ZFSet.rank y = ((r - 1 : ℕ) : Ordinal.{u}) := by
    have hmem : ZFSet.rank y < ZFSet.rank (v : ZFSet.{u}) := ZFSet.rank_lt_of_mem hy
    rw [hrv, hcast] at hmem
    exact le_antisymm (Order.lt_succ_iff.mp hmem) hyge
  -- the level reduction at that member
  have hred := kernel_level_reduction h hc hsup
    (a := ⟨y, ZFSet.tc_closed h v.2 hy⟩) (by simpa using hyrank)
  -- the collapsed sum is `c v`
  have hcond : tcGraph x h (⟨y, ZFSet.tc_closed h v.2 hy⟩ : tcVerts x h) v
      ∧ ZFSet.rank (v : ZFSet.{u}) = ((r : ℕ) : Ordinal.{u}) := ⟨hy, hrv⟩
  have hcollapse : (∑ w : tcVerts x h,
        (if tcGraph x h (⟨y, ZFSet.tc_closed h v.2 hy⟩ : tcVerts x h) w
            ∧ ZFSet.rank (w : ZFSet.{u}) = ((r : ℕ) : Ordinal.{u}) then c w else 0)) = c v := by
    rw [Finset.sum_eq_single v]
    · rw [if_pos hcond]
    · intro w _ hwcase
      by_cases hg : tcGraph x h (⟨y, ZFSet.tc_closed h v.2 hy⟩ : tcVerts x h) w
          ∧ ZFSet.rank (w : ZFSet.{u}) = ((r : ℕ) : Ordinal.{u})
      · exact absurd (huniq w hg.2) hwcase
      · simp only [hg, ite_false]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hcollapse] at hred
  exact hcv hred

/-- **A nonzero weight system's top weighted level is either the bottom or repeated.** -/
public theorem exists_two_of_weight_ne_zero {x : ZFSet.{u}} (h : ZFSet.HF x)
    {c : tcVerts x h → ℚ} (hc : (memMatrixTC x h ℚ).mulVec c = 0) {r : ℕ}
    (hsup : ∀ w : tcVerts x h, c w ≠ 0 → ZFSet.rank (w : ZFSet.{u}) ≤ (r : Ordinal.{u}))
    {v : tcVerts x h} (hcv : c v ≠ 0) (hrv : ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})) :
    r = 0 ∨ ∃ w : tcVerts x h, w ≠ v ∧ ZFSet.rank (w : ZFSet.{u}) = (r : Ordinal.{u}) := by
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    by_contra hcon
    have huniq : ∀ w : tcVerts x h, ZFSet.rank (w : ZFSet.{u}) = (r : Ordinal.{u}) → w = v := by
      intro w hw
      by_contra hne
      exact hcon ⟨w, hne, hw⟩
    exact hcv (kernel_weight_eq_zero_of_singleton_level h hc (Nat.pos_of_ne_zero hr0) hsup hrv huniq)

/-- **Support step of the counting bound.**  If no level strictly above `r` is repeated, every kernel vector vanishes above level `r`.
This is the hypothesis the counting argument needs in order to restrict to vectors supported on levels `≤ r`; the descent is the same
one as in `support_rank_zero_of_inj`, stopped at `r` instead of at `0`. -/
public theorem support_rank_le_of_no_repeat_above (h : ZFSet.HF x) (r : ℕ)
    (hinj : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w)
    {c : tcVerts x h → ℚ} (hc : (memMatrixTC x h ℚ).mulVec c = 0)
    {v : tcVerts x h} (hv : c v ≠ 0) :
    ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u}) := by
  classical
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  have key : ∀ k, ∀ n, r ≤ n → n ≤ N → N - n = k →
      ∀ w : tcVerts x h, c w ≠ 0 → ZFSet.rank (w : ZFSet.{u}) ≤ (n : Ordinal.{u}) := by
    intro k
    induction k with
    | zero =>
      intro n hr hn hk w hw
      have hnN : n = N := by omega
      subst hnN
      rw [← hN]
      exact ZFSet.rank_le_of_mem_tc h w.2
    | succ k ih =>
      intro n hr hn hk w hw
      have hPn1 : ∀ w : tcVerts x h, c w ≠ 0 →
          ZFSet.rank (w : ZFSet.{u}) ≤ ((n + 1 : ℕ) : Ordinal.{u}) :=
        ih (n + 1) (by omega) (by omega) (by omega)
      by_contra hcon
      simp only [not_le] at hcon
      obtain ⟨i, hi, hrank⟩ := exists_natCast_of_le (o := ZFSet.rank (w : ZFSet.{u})) (n + 1) (hPn1 w hw)
      have hgt : ((n : ℕ) : Ordinal.{u}) < ((i : ℕ) : Ordinal.{u}) := by rw [hrank] at hcon; exact hcon
      have hni : n < i := by exact_mod_cast hgt
      have hieq : i = n + 1 := by omega
      subst hieq
      have htwo := exists_two_of_weight_ne_zero h hc hPn1 hw hrank
      rcases htwo with hr0 | ⟨w', hw'ne, hw'rank⟩
      · omega
      · exact hw'ne (hinj w' w (n + 1) (by omega) hw'rank hrank)
  by_cases hrN : r ≤ N
  · exact key (N - r) r le_rfl hrN (by omega) v hv
  · simp only [not_le] at hrN
    have h1 : ZFSet.rank (v : ZFSet.{u}) ≤ ((N : ℕ) : Ordinal.{u}) := by
      rw [← hN]; exact ZFSet.rank_le_of_mem_tc h v.2
    have h2 : ((N : ℕ) : Ordinal.{u}) ≤ ((r : ℕ) : Ordinal.{u}) := by exact_mod_cast le_of_lt hrN
    exact le_trans h1 h2

/-- **Support lemma.**  If the ranks on `tc x` are injective, every kernel vector vanishes off level 0 — the `r = 0` case of
`support_rank_le_of_no_repeat_above`.  This is the step that makes the kernel one-dimensional when the rank profile is sharp. -/
public theorem support_rank_zero_of_inj {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hinj : ∀ v w : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) = ZFSet.rank (w : ZFSet.{u}) → v = w)
    {c : tcVerts x h → ℚ} (hc : (memMatrixTC x h ℚ).mulVec c = 0)
    {v : tcVerts x h} (hv : c v ≠ 0) :
    ZFSet.rank (v : ZFSet.{u}) = (0 : Ordinal.{u}) := by
  have hle := support_rank_le_of_no_repeat_above h 0
    (fun v w s _ hv' hw' => hinj v w (by rw [hv', hw'])) hc hv
  exact le_antisymm (by simpa using hle) zero_le

/-- **The kernel is one-dimensional when no rank repeats.**  By `support_rank_zero_of_inj` every kernel vector is a multiple of the empty
set's indicator, and that indicator is in the kernel, so `ker A = span{e_∅}` and its dimension is one.  This is the verified form of the law
measured in `VON-E-046` — sharpness is exactly `nullity = 1` — and the base case of the counting bound . -/
public theorem finrank_ker_memMatrixTC_eq_one {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hinj : ∀ v w : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) = ZFSet.rank (w : ZFSet.{u}) → v = w) :
    Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) = 1 := by
  classical
  set i0 : tcVerts x h := ⟨∅, empty_mem_tc h⟩ with hi0
  set e : tcVerts x h → ℚ := Pi.single i0 (1 : ℚ) with he
  have hek : e ∈ LinearMap.ker (memMatrixTC x h ℚ).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, he, hi0]
    exact memMatrixTC_mulVec_single_empty h
  have hne : e ≠ 0 := by
    intro hz
    have := congrFun hz i0
    rw [he, Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  have hle : LinearMap.ker (memMatrixTC x h ℚ).mulVecLin ≤ Submodule.span ℚ {e} := by
    intro c hc
    have hc0 : (memMatrixTC x h ℚ).mulVec c = 0 := by
      have := LinearMap.mem_ker.mp hc
      rwa [Matrix.mulVecLin_apply] at this
    rw [Submodule.mem_span_singleton]
    refine ⟨c i0, ?_⟩
    funext v
    by_cases hv : v = i0
    · subst hv
      simp only [he, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · have hzero : c v = 0 := by
        by_contra hne'
        have hr := support_rank_zero_of_inj h hinj hc0 hne'
        have hveq : v = i0 := by
          refine Subtype.ext ?_
          rw [hi0]
          exact eq_empty_of_rank_eq_zero hr
        exact hv hveq
      simp only [he, Pi.smul_apply, Pi.single_eq_of_ne hv, smul_eq_mul, mul_zero, hzero]
  have hge : Submodule.span ℚ {e} ≤ LinearMap.ker (memMatrixTC x h ℚ).mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact hek
  rw [le_antisymm hle hge, finrank_span_singleton]
  exact hne

/-- **Vacuous rows.**  If `c` vanishes above level `r`, then the constraint at any vertex of rank `≥ r` holds automatically: every vertex
containing it has strictly greater rank, hence zero weight.  With `support_rank_le_of_no_repeat_above` this pins `ker A` inside the kernel of a
truncated matrix — the two halves of step 2 of the counting argument. -/
public theorem mulVec_eq_zero_of_rank_ge (h : ZFSet.HF x) (r : ℕ)
    {c : tcVerts x h → ℚ}
    (hc : ∀ v : tcVerts x h, (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) → c v = 0)
    {a : tcVerts x h} (ha : (r : Ordinal.{u}) ≤ ZFSet.rank (a : ZFSet.{u})) :
    (memMatrixTC x h ℚ).mulVec c a = 0 := by
  classical
  rw [memMatrixTC_mulVec_apply h c a]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hg : tcGraph x h a v
  · have hmem : (a : ZFSet.{u}) ∈ (v : ZFSet.{u}) := (tcGraph_iff h a v).mp hg
    have hlt : ZFSet.rank (a : ZFSet.{u}) < ZFSet.rank (v : ZFSet.{u}) := ZFSet.rank_lt_of_mem hmem
    rw [if_pos hg, hc v (lt_of_le_of_lt ha hlt)]
  · rw [if_neg hg]

/-- **Truncation identity, coordinatewise form.**  When no level strictly above `r` is repeated, a vector is a kernel vector of `A` exactly
when it vanishes above level `r` **and** satisfies the constraints at vertices of rank `< r`.

This is `VON-C-000176` (`VON-P-013` §7.5) in Lean form, stated without `submatrix` bookkeeping: the kernel of the whole matrix is determined by
the rows below level `r` together with the vanishing condition, so the rows of rank `≥ r` carry no information about the nullity.  Applied at
the highest repeated level it gives `nullity(A) = nullity(A[rank < r, rank ≤ r])`. -/
public theorem mulVec_eq_zero_iff_truncated (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w)
    {c : tcVerts x h → ℚ} :
    (memMatrixTC x h ℚ).mulVec c = 0 ↔
      (∀ v : tcVerts x h, (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) → c v = 0) ∧
      (∀ a : tcVerts x h, ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u}) →
        (memMatrixTC x h ℚ).mulVec c a = 0) := by
  classical
  constructor
  · intro hc0
    refine ⟨?_, fun a _ => by rw [hc0]; rfl⟩
    intro v hv
    by_contra hne
    exact absurd (support_rank_le_of_no_repeat_above h r hrep hc0 hne) (not_le.mpr hv)
  · rintro ⟨hvanish, hlow⟩
    funext a
    by_cases ha : ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})
    · exact hlow a ha
    · simp only [not_lt] at ha
      exact mulVec_eq_zero_of_rank_ge h r hvanish ha

/-- Vectors vanishing strictly above level `r`.  The truncation identity (`mulVec_eq_zero_iff_truncated`) says `ker A` is where this
submodule meets the constraints of the levels below `r`, so its dimension is what the counting bound counts. -/
public def vanishAbove (x : ZFSet.{u}) (h : ZFSet.HF x) (r : ℕ) : Submodule ℚ (tcVerts x h → ℚ) where
  carrier := {c | ∀ v : tcVerts x h, (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) → c v = 0}
  add_mem' := by
    intro a b ha hb v hv
    rw [Pi.add_apply, ha v hv, hb v hv, add_zero]
  zero_mem' := by
    intro v _
    rfl
  smul_mem' := by
    intro k a ha v hv
    rw [Pi.smul_apply, ha v hv, smul_zero]

/-- Restriction of a weight system to the levels strictly above `r`. -/
public noncomputable def projAbove (x : ZFSet.{u}) (h : ZFSet.HF x) (r : ℕ) :
    (tcVerts x h → ℚ) →ₗ[ℚ] ({v : tcVerts x h // (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u})} → ℚ) :=
  LinearMap.pi fun v => LinearMap.proj v.1

public theorem ker_projAbove {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ) :
    LinearMap.ker (projAbove x h r) = vanishAbove x h r := by
  refine Submodule.ext fun c => ?_
  constructor
  · intro hc v hv
    have := congrFun (LinearMap.mem_ker.mp hc) ⟨v, hv⟩
    simpa [projAbove] using this
  · intro hc
    rw [LinearMap.mem_ker]
    funext w
    simpa [projAbove] using hc w.1 w.2

public theorem surjective_projAbove {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ) :
    Function.Surjective (projAbove x h r) := by
  intro g
  let c : tcVerts x h → ℚ :=
    fun v => if hv : (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}) then g ⟨v, hv⟩ else 0
  refine ⟨c, ?_⟩
  funext w
  simp only [projAbove, LinearMap.pi_apply, LinearMap.proj_apply, c]
  exact dif_pos w.2

/-- **Dimension of the vanishing submodule**: the space of functions on the levels `≤ r`.  Rank–nullity plus surjectivity of the
restriction map; this is the dimension count the counting bound needs. -/
public theorem finrank_vanishAbove {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ) :
    Module.finrank ℚ (vanishAbove x h r)
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} := by
  classical
  rw [← ker_projAbove h r]
  have hrn := LinearMap.finrank_range_add_finrank_ker (projAbove x h r)
  rw [show Module.finrank ℚ (tcVerts x h → ℚ) = Fintype.card (tcVerts x h) from
    Module.finrank_fintype_fun_eq_card ℚ] at hrn
  have hrange : Module.finrank ℚ (LinearMap.range (projAbove x h r))
      = Fintype.card {v : tcVerts x h // (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u})} := by
    rw [LinearMap.range_eq_top.mpr (surjective_projAbove h r), finrank_top,
      Module.finrank_fintype_fun_eq_card ℚ]
  rw [hrange] at hrn
  have hcomp : Fintype.card {v : tcVerts x h // ¬ ((r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}))}
      = Fintype.card (tcVerts x h)
        - Fintype.card {v : tcVerts x h // (r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u})} :=
    Fintype.card_subtype_compl _
  have hcongr : Fintype.card {v : tcVerts x h // ¬ ((r : Ordinal.{u}) < ZFSet.rank (v : ZFSet.{u}))}
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun v => not_lt))
  omega

/-- **The kernel sits inside the vanishing submodule.**  Under "no repeated level above `r`", every kernel vector vanishes above level `r` —
the containment that combines with `mulVec_eq_zero_iff_truncated` to identify `ker A` with `vanishAbove x h r ⊓ ker(Tlow)`. -/
public theorem ker_le_vanishAbove {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w)
    {c : tcVerts x h → ℚ} (hc : (memMatrixTC x h ℚ).mulVec c = 0) :
    c ∈ vanishAbove x h r := by
  intro v hv
  by_contra hne
  exact absurd (support_rank_le_of_no_repeat_above h r hrep hc hne) (not_le.mpr hv)

/-- The constraints at the levels below `r`. -/
public noncomputable def Tlow (x : ZFSet.{u}) (h : ZFSet.HF x) (r : ℕ) :
    (tcVerts x h → ℚ) →ₗ[ℚ]
      ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ) :=
  LinearMap.pi fun a => (LinearMap.proj a.1).comp ((memMatrixTC x h ℚ).mulVecLin)

/-- **`ker A` is the vanishing submodule meet the constraints below `r`.**  This is the truncation identity turned into a statement about
submodules, and the shape in which the counting bound consumes it: the kernel is cut out by `|levels ≤ r|` unknowns and `|levels < r|`
constraints. -/
public theorem ker_eq_inf {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w) :
    LinearMap.ker (memMatrixTC x h ℚ).mulVecLin
      = vanishAbove x h r ⊓ LinearMap.ker (Tlow x h r) := by
  classical
  refine Submodule.ext fun c => ?_
  constructor
  · intro hc
    have hc0 : (memMatrixTC x h ℚ).mulVec c = 0 := by
      have := LinearMap.mem_ker.mp hc; rwa [Matrix.mulVecLin_apply] at this
    refine ⟨ker_le_vanishAbove h r hrep hc0, ?_⟩
    refine LinearMap.mem_ker.mpr ?_
    funext a
    have h0 : (memMatrixTC x h ℚ).mulVecLin c = 0 := LinearMap.mem_ker.mp hc
    simpa [Tlow] using congrFun h0 a.1
  · rintro ⟨hcW, hcT⟩
    have hc0 : (memMatrixTC x h ℚ).mulVec c = 0 := by
      rw [mulVec_eq_zero_iff_truncated h r hrep]
      refine ⟨hcW, fun a ha => ?_⟩
      have h1 : (Tlow x h r) c ⟨a, ha⟩ = 0 := by
        have := LinearMap.mem_ker.mp hcT
        exact congrFun this ⟨a, ha⟩
      simpa [Tlow, Matrix.mulVecLin_apply] using h1
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hc0

/-- **Cardinality split by level.**  The vertices of rank `≤ r` are those of rank `< r` plus those of rank exactly `r`. -/
public theorem card_lt_add_card_eq {h : ZFSet.HF x} (r : ℕ) :
    Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})}
      + Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}
      = Fintype.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) ≤ (r : Ordinal.{u})} := by
  classical
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (f :=
    { toFun := fun s => match s with
        | Sum.inl a => ⟨a.1, le_of_lt a.2⟩
        | Sum.inr b => ⟨b.1, le_of_eq b.2⟩
      invFun := fun v => if h : (v.1 : ZFSet.{u}).rank < (r : Ordinal.{u}) then Sum.inl ⟨v.1, h⟩
                        else Sum.inr ⟨v.1, le_antisymm v.2 (not_lt.mp h)⟩
      left_inv := by
        intro s
        rcases s with a | b
        · simp [a.2]
        · have h1 : ¬ ((b.1 : ZFSet.{u}).rank < (r : Ordinal.{u})) := by
            rw [b.2]; exact not_lt.mpr le_rfl
          simp [h1]
      right_inv := by
        intro v
        by_cases h : (v.1 : ZFSet.{u}).rank < (r : Ordinal.{u})
        · simp [h]
        · have h2 : (v.1 : ZFSet.{u}).rank = (r : Ordinal.{u}) := le_antisymm v.2 (not_lt.mp h)
          simp [h, h2] })

/-- **Counting bound: `|level r| ≤ nullity(A)`.**  If no rank level strictly above `r` is repeated, the nullity of the membership matrix is at
least the size of level `r`.  This is `VON-C-000173` (`VON-P-013` §7.3), the theorem that implies the sharpness criterion's converse: with no
repeated level the bound gives `1 ≤ nullity`, and any repeated level gives `nullity ≥ 2`.

Assembled from `ker_eq_inf` (the kernel is cut out by the constraints below `r`), `finrank_vanishAbove` (their domain has dimension `#(levels ≤ r)`),
the cardinality split, and rank–nullity. -/
public theorem card_level_le_finrank_ker (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s →
      ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) → ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w) :
    Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}
      ≤ Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let f : ↥(vanishAbove x h r) →ₗ[ℚ]
      ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ) :=
    (Tlow x h r).comp (vanishAbove x h r).subtype
  have hfib : Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin)
      = Module.finrank ℚ (LinearMap.ker f) := by
    rw [ker_eq_inf h r hrep, LinearMap.ker_comp]
    refine LinearEquiv.finrank_eq ?_
    exact { toFun := fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩,
            invFun := fun c => ⟨c.1.1, c.1.2, c.2⟩,
            left_inv := fun c => rfl,
            right_inv := fun c => rfl,
            map_add' := fun a b => rfl,
            map_smul' := fun k a => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hW := finrank_vanishAbove h r
  have hcod : Module.finrank ℚ
      ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ)
      = Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} :=
    Module.finrank_fintype_fun_eq_card ℚ
  have hrle : Module.finrank ℚ (LinearMap.range f)
      ≤ Fintype.card {a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} := by
    have hmono : Module.finrank ℚ (LinearMap.range f)
        ≤ Module.finrank ℚ (⊤ : Submodule ℚ
            ({a : tcVerts x h // ZFSet.rank (a : ZFSet.{u}) < (r : Ordinal.{u})} → ℚ)) :=
      Submodule.finrank_mono le_top
    rw [finrank_top, hcod] at hmono
    exact hmono
  have hsplit := card_lt_add_card_eq (h := h) r
  rw [hfib]
  omega

/-- **Zero-diagonal 3×3 determinant.**  Only the two 3-cycles contribute.  The algebraic core of the principal-minor statement
(`VON-C-000196`, `VON-C-000198`): a principal 3×3 minor of the membership matrix has zero diagonal by irreflexivity, so its determinant is the sum
of the two cyclic products — which is why a `2` would require a membership 3-cycle, forbidden by well-foundedness. -/
public theorem det_fin_three_of_diag_zero (M : Matrix (Fin 3) (Fin 3) ℚ)
    (h0 : M 0 0 = 0) (h1 : M 1 1 = 0) (h2 : M 2 2 = 0) :
    M.det = M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 := by
  rw [Matrix.det_fin_three]
  rw [h0, h1, h2]
  ring

/-- **Principal 3×3 minors of a cycle-free `0/1` matrix are unimodular.**  Zero diagonal (irreflexivity) plus no membership 3-cycle in either
direction (well-foundedness) forces `det ∈ {0, 1}`. -/
public theorem det_fin_three_of_diag_zero_mem (M : Matrix (Fin 3) (Fin 3) ℚ)
    (h0 : M 0 0 = 0) (h1 : M 1 1 = 0) (h2 : M 2 2 = 0)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hcyc1 : ¬(M 0 1 = 1 ∧ M 1 2 = 1 ∧ M 2 0 = 1))
    (hcyc2 : ¬(M 0 2 = 1 ∧ M 1 0 = 1 ∧ M 2 1 = 1)) :
    M.det = 0 ∨ M.det = 1 := by
  rw [det_fin_three_of_diag_zero M h0 h1 h2]
  have hp : M 0 1 * M 1 2 * M 2 0 = 0 ∨ M 0 1 * M 1 2 * M 2 0 = 1 := by
    rcases hb 0 1 with x | x <;> rcases hb 1 2 with y | y <;> rcases hb 2 0 with z | z <;> simp [x, y, z]
  have hq : M 0 2 * M 1 0 * M 2 1 = 0 ∨ M 0 2 * M 1 0 * M 2 1 = 1 := by
    rcases hb 0 2 with x | x <;> rcases hb 1 0 with y | y <;> rcases hb 2 1 with z | z <;> simp [x, y, z]
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inl (by rw [hp, hq]; norm_num)
  · exact Or.inr (by rw [hp, hq]; norm_num)
  · exact Or.inr (by rw [hp, hq]; norm_num)
  · exfalso
    apply hcyc1
    rcases hb 0 1 with x | x <;> rcases hb 1 2 with y | y <;> rcases hb 2 0 with z | z <;>
      simp [x, y, z] at hp ⊢

section

attribute [local instance] Classical.propDecidable Classical.decEq

/-- **No permutation is supported by an acyclic relation.**  If every entry `M (σ i) i` were non-zero, `r` would strictly decrease under the bijection
`σ` — impossible, since `r` attains a minimum on a finite index set. -/
public theorem exists_zero_of_acyclic {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : Type*} [Zero R] {α : Type*} [LinearOrder α] {M : Matrix ι ι R} {r : ι → α}
    (hlt : ∀ i j, M i j ≠ 0 → r i < r j) (σ : Equiv.Perm ι) :
    ∃ i, M (σ i) i = 0 := by
  by_contra hcon
  push_neg at hcon
  have hstep : ∀ y, r (σ y) < r y := fun y => hlt (σ y) y (hcon y)
  obtain ⟨y₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι) r Finset.univ_nonempty
  exact absurd (hstep y₀) (not_lt.mpr (hmin (σ y₀) (Finset.mem_univ (σ y₀))))

/-- **Acyclic support forces zero determinant** — with no separate hypothesis on the diagonal: `M i i ≠ 0` would give `r i < r i`, so acyclicity already
implies the diagonal vanishes.  In `det = ∑ σ, sign σ • ∏ i, M (σ i) i`, every term has a zero factor by `exists_zero_of_acyclic`. -/
public theorem det_eq_zero_of_acyclic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {R : Type*} [CommRing R] {α : Type*} [LinearOrder α] (M : Matrix ι ι R) (r : ι → α)
    (hlt : ∀ i j, M i j ≠ 0 → r i < r j) :
    M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero ?_
  intro σ _
  obtain ⟨i, hi⟩ := exists_zero_of_acyclic hlt σ
  have hprod : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (s := Finset.univ) (i := i) (Finset.mem_univ i) hi
  rw [hprod, smul_zero]

/-- **Acyclic support forces zero permanent — so there is no perfect matching.**  The same argument as `det_eq_zero_of_acyclic`, without signs: the
obstruction is combinatorial, not a cancellation.  For a `0/1` matrix this says the bipartite graph of the relation has no perfect matching. -/
public theorem permanent_eq_zero_of_acyclic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {R : Type*} [CommSemiring R] {α : Type*} [LinearOrder α] (M : Matrix ι ι R) (r : ι → α)
    (hlt : ∀ i j, M i j ≠ 0 → r i < r j) :
    M.permanent = 0 := by
  rw [Matrix.permanent]
  refine Finset.sum_eq_zero ?_
  intro σ _
  obtain ⟨i, hi⟩ := exists_zero_of_acyclic hlt σ
  have hprod : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (s := Finset.univ) (i := i) (Finset.mem_univ i) hi
  rw [hprod]

/-- **The membership matrix is singular.**  `memMatrixTC` is square on `tcVerts x h` and its support strictly increases ZFSet rank, so
`det_eq_zero_of_acyclic` applies with `r = ZFSet.rank`; the diagonal condition is automatic. -/
public theorem det_memMatrixTC_eq_zero {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℚ).det = 0 := by
  classical
  haveI : Nonempty (tcVerts x h) := ⟨⟨x, ZFSet.self_mem_tc h⟩⟩
  exact det_eq_zero_of_acyclic (memMatrixTC x h ℚ) (fun v : tcVerts x h => ZFSet.rank v.val) (by
    intro i j hij
    rw [memMatrixTC_apply] at hij
    split at hij
    · next hmem => exact ZFSet.rank_lt_of_mem hmem
    · exact absurd hij (by norm_num))

/-- **The membership bipartite graph has no perfect matching.**  `permanent = 0` for the `0/1` membership matrix: no bijection pairs every vertex
with a member of it.  This is the sign-free form of `det_memMatrixTC_eq_zero`. -/
public theorem permanent_memMatrixTC_eq_zero {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℚ).permanent = 0 := by
  classical
  haveI : Nonempty (tcVerts x h) := ⟨⟨x, ZFSet.self_mem_tc h⟩⟩
  exact permanent_eq_zero_of_acyclic (memMatrixTC x h ℚ) (fun v : tcVerts x h => ZFSet.rank v.val) (by
    intro i j hij
    rw [memMatrixTC_apply] at hij
    split at hij
    · next hmem => exact ZFSet.rank_lt_of_mem hmem
    · exact absurd hij (by norm_num))

end

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)

/-- The **truncated multiplication map**: `c ↦ (A *ᵥ c)` read only at the rows of rank `< r`. -/
public noncomputable def truncMulVec :
    (tcVerts x h → ℚ) →ₗ[ℚ] ({a : tcVerts x h // (a : ZFSet.{u}).rank < (r : Ordinal.{u})} → ℚ) where
  toFun c a := (memMatrixTC x h ℚ).mulVec c a.1
  map_add' c d := by ext a; simp [Matrix.mulVec_add]
  map_smul' k c := by ext a; simp [Matrix.mulVec_smul]

/-- **Kernel decomposition, step 1 of the counting-bound assembly.** Under "no repeated level above `r`", a vector is killed by `A`
exactly when it is supported below level `r` and its truncated image vanishes. -/
public theorem ker_eq_vanishAbove_inf_ker_truncMulVec
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → (v : ZFSet.{u}).rank = (s : Ordinal.{u}) →
      (w : ZFSet.{u}).rank = (s : Ordinal.{u}) → v = w) :
    LinearMap.ker (memMatrixTC x h ℚ).mulVecLin
      = vanishAbove x h r ⊓ LinearMap.ker (truncMulVec (x := x) h r) := by
  classical
  refine le_antisymm ?_ ?_
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    refine Submodule.mem_inf.mpr ⟨ker_le_vanishAbove h r hrep hc, ?_⟩
    rw [LinearMap.mem_ker]
    ext a
    exact congrFun hc a.1
  · intro c hc
    obtain ⟨hcW, hcK⟩ := Submodule.mem_inf.mp hc
    rw [LinearMap.mem_ker] at hcK ⊢
    funext a
    by_cases hlt : (a : ZFSet.{u}).rank < (r : Ordinal.{u})
    · exact congrFun hcK ⟨a, hlt⟩
    · refine mulVec_eq_zero_of_rank_ge h r ?_ (not_lt.mp hlt)
      intro v hv
      exact hcW v hv


end

section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)

/-- **Nullity is unchanged by truncation** — the literal statement of `VON-C-000176`: the kernel of `A` and the kernel of the truncated map (rows of
rank `< r`, vectors supported at levels `≤ r`) have the same dimension. -/
public theorem finrank_ker_truncMulVec_eq
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → (v : ZFSet.{u}).rank = (s : Ordinal.{u}) →
      (w : ZFSet.{u}).rank = (s : Ordinal.{u}) → v = w) :
    Module.finrank ℚ (LinearMap.ker ((truncMulVec (x := x) h r).comp (vanishAbove x h r).subtype))
      = Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) := by
  classical
  set W : Submodule ℚ (tcVerts x h → ℚ) := vanishAbove x h r
  set psi : W →ₗ[ℚ] ({a : tcVerts x h // (a : ZFSet.{u}).rank < (r : Ordinal.{u})} → ℚ) :=
    (truncMulVec (x := x) h r).comp W.subtype
  have hmap : Submodule.map W.subtype (LinearMap.ker psi) = LinearMap.ker (memMatrixTC x h ℚ).mulVecLin := by
    rw [ker_eq_vanishAbove_inf_ker_truncMulVec h r hrep]
    ext c
    constructor
    · intro hc
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc
      exact Submodule.mem_inf.mpr ⟨w.2, hw⟩
    · intro hc
      obtain ⟨hcW, hcK⟩ := Submodule.mem_inf.mp hc
      exact Submodule.mem_map.mpr ⟨⟨c, hcW⟩, hcK, rfl⟩
  rw [← hmap, Submodule.finrank_map_subtype_eq]


end

variable (h : ZFSet.HF x) (r : ℕ)

/-- **The truncation identity, in finrank form.** Under "no repeated level above `r`", the nullity of `A` plus the rank of the
truncated multiplication map on the low part equals the dimension of that low part:

    finrank (ker A) + finrank (range of (A·) restricted to levels ≤ r, read at levels < r) = #{v // rank v ≤ r}

This is the Lean content of the truncation theorem: the kernel of `A` is accounted for entirely inside the levels `≤ r`. -/
public theorem finrank_ker_add_finrank_range_truncMulVec
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → (v : ZFSet.{u}).rank = (s : Ordinal.{u}) →
      (w : ZFSet.{u}).rank = (s : Ordinal.{u}) → v = w) :
    Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin)
        + Module.finrank ℚ (((truncMulVec (x := x) h r).comp (vanishAbove x h r).subtype).range)
      = Module.finrank ℚ (vanishAbove x h r) := by
  classical
  set W : Submodule ℚ (tcVerts x h → ℚ) := vanishAbove x h r
  set psi : W →ₗ[ℚ] ({a : tcVerts x h // (a : ZFSet.{u}).rank < (r : Ordinal.{u})} → ℚ) :=
    (truncMulVec (x := x) h r).comp W.subtype
  have hrn : Module.finrank ℚ ↥psi.range + Module.finrank ℚ ↥psi.ker = Module.finrank ℚ ↥W :=
    LinearMap.finrank_range_add_finrank_ker psi
  have hmap : Submodule.map W.subtype (LinearMap.ker psi) = LinearMap.ker (memMatrixTC x h ℚ).mulVecLin := by
    rw [ker_eq_vanishAbove_inf_ker_truncMulVec h r hrep]
    ext c
    constructor
    · intro hc
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc
      exact Submodule.mem_inf.mpr ⟨w.2, hw⟩
    · intro hc
      obtain ⟨hcW, hcK⟩ := Submodule.mem_inf.mp hc
      exact Submodule.mem_map.mpr ⟨⟨c, hcW⟩, hcK, rfl⟩
  have hfk : Module.finrank ℚ ↥psi.ker
      = Module.finrank ℚ ↥(LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  rw [← hfk, add_comm]
  exact hrn


section

attribute [local instance] Classical.propDecidable Classical.decEq

/-- **The membership entry over an arbitrary coefficient semiring.**  The `ℚ` of `memMatrixTC_apply` was notation: `adjMatrix` needs only `[Semiring R]`.
The local classical instances above are what let the *statement* elaborate, since `adjMatrix` wants `[DecidableRel (tcGraph x h)]`
(`VON-C-000178`). -/
public theorem memMatrixTC_apply_gen {x : ZFSet.{u}} (h : ZFSet.HF x) {R : Type*} [Semiring R]
    (a b : tcVerts x h) :
    memMatrixTC x h R a b = if (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) then 1 else 0 := by
  classical
  by_cases hp : (a : ZFSet.{u}) ∈ (b : ZFSet.{u})
  · have hg : tcGraph x h a b := (tcGraph_iff h a b).mpr hp
    simp only [memMatrixTC, adjMatrix, hg, hp]
  · have hg : ¬ tcGraph x h a b := fun hc => hp ((tcGraph_iff h a b).mp hc)
    simp only [memMatrixTC, adjMatrix, hg, hp]

/-- **The membership matrix over `ℤ` is singular** — the acyclic theorem needs no field, so this settles singularity where the kernel lattice and the
coefficient bound of `VON-C-000165` live. -/
public theorem det_memMatrixTC_eq_zero_int {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℤ).det = 0 := by
  classical
  haveI : Nonempty (tcVerts x h) := ⟨⟨x, ZFSet.self_mem_tc h⟩⟩
  exact det_eq_zero_of_acyclic (memMatrixTC x h ℤ) (fun v : tcVerts x h => ZFSet.rank v.val) (by
    intro i j hij
    rw [memMatrixTC_apply_gen] at hij
    split at hij
    · next hmem => exact ZFSet.rank_lt_of_mem hmem
    · exact absurd hij (by norm_num))

/-- **The membership matrix over `ℤ` has zero permanent** — no perfect matching, integrally. -/
public theorem permanent_memMatrixTC_eq_zero_int {x : ZFSet.{u}} (h : ZFSet.HF x) :
    (memMatrixTC x h ℤ).permanent = 0 := by
  classical
  haveI : Nonempty (tcVerts x h) := ⟨⟨x, ZFSet.self_mem_tc h⟩⟩
  exact permanent_eq_zero_of_acyclic (memMatrixTC x h ℤ) (fun v : tcVerts x h => ZFSet.rank v.val) (by
    intro i j hij
    rw [memMatrixTC_apply_gen] at hij
    split at hij
    · next hmem => exact ZFSet.rank_lt_of_mem hmem
    · exact absurd hij (by norm_num))

end

section

attribute [local instance] Classical.propDecidable Classical.decEq

/-- **Injective rank bounds every level by one.**  The counting bound and the nullity-one theorem compose: `#{v // rank v = r} ≤ nullity A = 1`.
The argument has been used informally since `VON-C-000187`; it is a theorem here, and states its cardinality with `Nat.card` so that it composes
without an instance clash (`VON-C-000227`). -/
public theorem card_level_le_one_of_inj {x : ZFSet.{u}} (h : ZFSet.HF x)
    (hinj : ∀ v w : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) = ZFSet.rank (w : ZFSet.{u}) → v = w)
    (r : ℕ) :
    Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} ≤ 1 := by
  classical
  have hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) →
      ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w := by
    intro v w s _ hv hw
    exact hinj v w (hv.trans hw.symm)
  have h1 := card_level_le_finrank_ker h r hrep
  have h2 := finrank_ker_memMatrixTC_eq_one h hinj
  rw [h2] at h1
  exact h1

/-- **A nullity of one forbids a repeated top level.**  At the highest repeated level `r`, the counting bound gives
`#{v // rank v = r} ≤ nullity A`; if the nullity is `1` then the level has at most one element — so the level that was supposed to be *repeated* is
not.  This is the heart of `VON-C-000187`'s sharpness argument, and it shows the "does a repeated level of size `k` force `k` dimensions?" question is
the wrong question: only `|L_r| ≥ 2 > 1` is needed. -/
public theorem card_level_le_one_of_finrank_ker_eq_one {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)
    (hrep : ∀ v w : tcVerts x h, ∀ s : ℕ, r < s → ZFSet.rank (v : ZFSet.{u}) = (s : Ordinal.{u}) →
      ZFSet.rank (w : ZFSet.{u}) = (s : Ordinal.{u}) → v = w)
    (h1 : Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) = 1) :
    Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} ≤ 1 := by
  have hb := card_level_le_finrank_ker h r hrep
  rw [h1] at hb
  exact hb

/-- **A level of cardinality at most one determines its elements.**  The reusable half of the sharpness converse: once a level has been shown to hold at
most one element (`card_level_le_one_of_finrank_ker_eq_one`), any two vertices at that level coincide.  `Nat.card` is converted to `Fintype.card` once,
here, so that no consumer has to contend with the instance (`VON-C-000227`). -/
public theorem eq_of_card_level_le_one {x : ZFSet.{u}} (h : ZFSet.HF x) (r : ℕ)
    (hc : Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} ≤ 1)
    {v w : tcVerts x h} (hv : ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u}))
    (hw : ZFSet.rank (w : ZFSet.{u}) = (r : Ordinal.{u})) : v = w := by
  classical
  rw [Nat.card_eq_fintype_card] at hc
  have hsub : (⟨v, hv⟩ : {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})}) =
      ⟨w, hw⟩ := Fintype.card_le_one_iff.mp hc _ _
  exact congrArg Subtype.val hsub

/-- **Nullity one forces injective rank.**  The converse of `finrank_ker_memMatrixTC_eq_one`, and with it the equivalence
`nullity A = 1 ↔ ranks injective`.

Proof: downward induction from the top level, `motive k := ∀ r ≤ N, N - r ≤ k → #{v // rank v = r} ≤ 1`. At the top level the counting bound's
hypothesis is vacuous; one rung down, every higher level is already known to hold at most one element, hence injective, which is exactly that
hypothesis. No supremum or "highest repeated level" is constructed (`VON-C-000230`). -/
public theorem inj_of_finrank_ker_eq_one {x : ZFSet.{u}} (h : ZFSet.HF x)
    (h1 : Module.finrank ℚ (LinearMap.ker (memMatrixTC x h ℚ).mulVecLin) = 1) :
    ∀ v w : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) = ZFSet.rank (w : ZFSet.{u}) → v = w := by
  classical
  obtain ⟨N, hN⟩ := exists_rank_eq_natCast h
  have hle : ∀ v : tcVerts x h, ZFSet.rank (v : ZFSet.{u}) ≤ (N : Ordinal.{u}) := by
    intro v; rw [← hN]; exact ZFSet.rank_le_of_mem_tc h v.2
  have key : ∀ k r : ℕ, r ≤ N → N - r ≤ k →
      Nat.card {v : tcVerts x h // ZFSet.rank (v : ZFSet.{u}) = (r : Ordinal.{u})} ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro r hrN hr
      have hrE : r = N := by omega
      refine card_level_le_one_of_finrank_ker_eq_one h r ?_ h1
      intro v w s hs hv hw
      have hlt : (N : Ordinal.{u}) < (s : Ordinal.{u}) := by
        rw [← hrE]; exact_mod_cast hs
      exact absurd hlt (not_lt.mpr (by rw [← hw]; exact hle w))
    | succ k ih =>
      intro r hrN hr
      by_cases hsmall : N - r ≤ k
      · exact ih r hrN hsmall
      · push_neg at hsmall
        have hNr : N - r = k + 1 := by omega
        refine card_level_le_one_of_finrank_ker_eq_one h r ?_ h1
        intro v w s hrs hv hw
        have hsN : s ≤ N := by
          have := hle w; rw [hw] at this; exact_mod_cast this
        exact eq_of_card_level_le_one h s (ih s hsN (by omega)) hv hw
  intro v w hvw
  obtain ⟨n, _, hn⟩ := exists_natCast_of_le (o := ZFSet.rank (v : ZFSet.{u})) (N + 1) (by
    exact le_trans (hle v) (by exact_mod_cast Nat.le_succ N))
  have hnN : n ≤ N := by
    have : (n : Ordinal.{u}) ≤ (N : Ordinal.{u}) := by rw [← hn]; exact hle v
    exact_mod_cast this
  have hv' : ZFSet.rank (v : ZFSet.{u}) = (n : Ordinal.{u}) := hn
  rw [hvw] at hn
  exact eq_of_card_level_le_one h n (key (N - n) n hnN (by omega)) hv' hn

/-- **`rank` is attained**: a set of rank `k+1` has a member of rank `k`.**  Consequences: every vertex at level `k+1` is comparable with at least
one vertex at level `k`, so the comparable count between adjacent levels has a forced minimum — which is what confines the attainable region of
cross-level incomparable counts (`VON-C-000238`). -/
public theorem exists_mem_rank_eq {v : ZFSet.{u}} {k : ℕ}
    (hv : ZFSet.rank v = ((k + 1 : ℕ) : Ordinal.{u})) :
    ∃ u ∈ v, ZFSet.rank u = (k : Ordinal.{u}) := by
  by_contra h
  push_neg at h
  have hle : ZFSet.rank v ≤ (k : Ordinal.{u}) := by
    rw [ZFSet.rank_le_iff]
    intro u hu
    have h1 : ZFSet.rank u < ((k + 1 : ℕ) : Ordinal.{u}) := by
      rw [← hv]; exact ZFSet.rank_lt_of_mem hu
    obtain ⟨n, _, hn⟩ := exists_natCast_of_le (o := ZFSet.rank u) (k + 1) (le_of_lt h1)
    have hn1 : n < k + 1 := by
      rw [hn] at h1
      exact_mod_cast h1
    have hnk : n ≠ k := by
      intro hnk
      exact h u hu (by rw [hn, hnk])
    have : n < k := by omega
    rw [hn]
    exact_mod_cast this
  rw [hv] at hle
  exact absurd hle (not_le.mpr (by exact_mod_cast Nat.lt_succ_self k))

end

end Von
