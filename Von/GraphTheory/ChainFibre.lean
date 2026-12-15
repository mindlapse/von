/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
module

public import Von.GraphTheory.InternedTree

set_option autoImplicit false

@[expose] public section

/-!
# Counting the chain-profile trees: `|chainLevel n| = 2 ^ n.choose 2`

`VON-C-000370`.  The level profile of a code `t` is the function `h ↦ #{c ∈ closure t : H c = h}` (`Von.profile`).
A *chain profile* at level `n` is the profile of a tree with exactly one node at each level `0, …, n`.  `VON-E-141`/`-142`
measured that a chain-profile fibre has `2 ^ C(n,2)` members and that its edge-count distribution is `(1+q)^C(n,2)`
(`VON-C-000329`); this module **proves** the counting half, as a recursion rather than a measurement.

The construction.  A tree of level `n` has one node `v_n` per level.  To go one level up one chooses *any* subset `S`
of the closure of `v_n` that omits `v_n` — those are the `n` optional memberships `v_0, …, v_{n-1}` — and takes
`code (insert v_n S)` as the new top.  So

    chainLevel 0 = {0},   chainLevel (n+1) = ⋃_{v ∈ chainLevel n} {code (insert v S) : S ⊆ closure v \ {v}}

and the steps are pairwise disjoint because the new top's children contain exactly one node of height `n` (namely
`v`).  Hence `|chainLevel (n+1)| = |chainLevel n| * 2^n`, i.e. `|chainLevel n| = ∏_{r<n} 2^r = 2 ^ n.choose 2`.

**The family is exactly the fibre**: `mem_chainLevel_iff_chainProfile`, both directions.  The forward direction is
`profile_of_mem_chainLevel`; the converse identifies, for the unique kid `w` of `v` at level `n`, the closure of `w` with
the part of the closure of `v` below level `n` — heights are injective on a chain profile, and `exists_subtree_height`
supplies a node at every level.  `VON-E-201` measured the same equality over all 65,536 trees of height `≤ 4` (0 violations).

**Measured complements** (`VON-E-201`): (i) the edge count is binomial,
`|{t ∈ chainLevel n : E t = n + k}| = C(C(n,2), k)` for `n ≤ 5`, which is `VON-C-000329`'s `(1+q)^C(n,2)` counted on this
family; (ii) the two ends of that binomial are the two classical numerals — `E (chain n) = n` and `E (vNum n) = n(n+1)/2` —
so the chain profile interpolates between the Zermelo and von Neumann encodings with the edge count as coordinate.

The file is one `@[expose] public section` because its exported equation lemmas (`chainLevel_zero`, `chainLevel_succ`) are
`rfl` proofs, and an exported `rfl` theorem requires the definition's body to be exposed.  Nothing unfolds `code`'s body:
every fact used is an exported lemma of `InternedTree` (`kids_code`, `height_code`, `subtree_le`, `kid_lt`, `closure`).
-/

namespace Von

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- A subtree is the node itself, or lies below one of its kids.  (`Subtree` is an inductive type in
`InternedTree`; this is its case split, which that module did not need but every closure computation does.) -/
public theorem subtree_cases {b t : ℕ} (h : Subtree b t) : b = t ∨ ∃ c ∈ kids t, Subtree b c := by
  cases h with
  | self => exact Or.inl rfl
  | kid hc hb => exact Or.inr ⟨_, hc, hb⟩

/-- The empty tree's subtree set is the singleton `{0}`. -/
public theorem closure_zero : closure 0 = {0} := by
  ext c
  rw [mem_closure_iff, Finset.mem_singleton]
  constructor
  · intro h
    have hle : c ≤ 0 := subtree_le h
    omega
  · rintro rfl
    exact Subtree.self 0

/-- **Adding members below the top.**  If every new member already lies in the closure of `v`, the subtree set of the new
top is the old subtree set together with the new top — nothing below changes, because a subtree of a member is a subtree
of `v`. -/
public theorem closure_code_insert {v : ℕ} {S : Finset ℕ} (hS : S ⊆ closure v) :
    closure (code (insert v S)) = insert (code (insert v S)) (closure v) := by
  ext c
  rw [mem_closure_iff, Finset.mem_insert, mem_closure_iff]
  constructor
  · intro h
    rcases subtree_cases h with rfl | ⟨k, hk, hsub⟩
    · exact Or.inl rfl
    · rw [kids_code] at hk
      rcases Finset.mem_insert.mp hk with rfl | hkS
      · exact Or.inr hsub
      · exact Or.inr (subtree_trans hsub (mem_closure_iff.mp (hS hkS)))
  · rintro (rfl | hsub)
    · exact Subtree.self _
    · refine Subtree.kid (b := c) (c := v) ?_ hsub
      rw [kids_code]
      exact Finset.mem_insert_self v S

/-- **One level up.**  The new tops above `v`: give `v` any set of extra members drawn from its own closure (excluding
`v`, which is a member already). -/
public noncomputable def chainStep (v : ℕ) : Finset ℕ :=
  (((closure v).erase v).powerset).image fun S => code (insert v S)

/-- **The chain-profile levels.**  `chainLevel n` is the set of codes whose level profile is one node at each of the
levels `0, …, n`.  It is defined recursively, which is what makes the cardinality a product of the number of choices
at each level. -/
public noncomputable def chainLevel : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => (chainLevel n).biUnion chainStep

/-- The base equation, exported because `chainLevel`'s body is not reducible outside this module. -/
public theorem chainLevel_zero : chainLevel 0 = {0} := rfl

/-- The step equation, exported for the same reason. -/
public theorem chainLevel_succ (n : ℕ) : chainLevel (n + 1) = (chainLevel n).biUnion chainStep := rfl

/-- The invariant carried by the recursion: `v` is the top of a tree with exactly one node at each level `0, …, n`.
The four components are exactly what the step needs: the top's height, the height bound below, injectivity of height on
the closure (one node per level), and the closure's cardinality. -/
public def IsChainTop (n v : ℕ) : Prop :=
  H v = n ∧ (∀ c ∈ closure v, H c ≤ n) ∧
    (∀ c ∈ closure v, ∀ c' ∈ closure v, H c = H c' → c = c') ∧
    (closure v).card = n + 1

/-- The empty tree is the one tree of level `0`. -/
public theorem isChainTop_zero : IsChainTop 0 0 := by
  have hcl : closure 0 = {0} := closure_zero
  refine ⟨height_eq_zero_iff.mpr rfl, ?_, ?_, ?_⟩
  · intro c hc
    rw [hcl, Finset.mem_singleton] at hc
    rw [hc, height_eq_zero_iff.mpr rfl]
  · intro c hc c' hc' _
    rw [hcl, Finset.mem_singleton] at hc hc'
    rw [hc, hc']
  · rw [hcl]
    rfl

/-- **The step preserves the invariant.**  The new top has height `n+1` (its children are `v` and members strictly
below `v`), the closure grows by exactly one node, and no height is repeated because the new node is the only one at
height `n+1`. -/
public theorem isChainTop_code_insert {n v : ℕ} {S : Finset ℕ}
    (hv : IsChainTop n v) (hS : S ⊆ (closure v).erase v) :
    IsChainTop (n + 1) (code (insert v S)) := by
  obtain ⟨hvH, hvle, hvinj, hvcard⟩ := hv
  set w : ℕ := code (insert v S) with hwdef
  have hSsub : S ⊆ closure v := hS.trans (Finset.erase_subset v (closure v))
  have hvmem : v ∈ closure v := mem_closure_iff.mpr (Subtree.self v)
  have hkids : kids w = insert v S := by rw [hwdef]; exact kids_code _
  have hwout : w ∉ closure v := by
    have hvkid : v ∈ kids w := by rw [hkids]; exact Finset.mem_insert_self v S
    have hlt : v < w := kid_lt hvkid
    intro hc
    have hle : w ≤ v := subtree_le (mem_closure_iff.mp hc)
    omega
  have hclos : closure w = insert w (closure v) := by
    rw [hwdef]; exact closure_code_insert hSsub
  have hHw : H w = n + 1 := by
    rw [hwdef, height_code, Finset.sup_insert, hvH]
    have hbound : S.sup (fun c => H c + 1) ≤ n + 1 := by
      refine Finset.sup_le ?_
      intro s hs
      obtain ⟨hsne, hsmem⟩ := Finset.mem_erase.mp (hS hs)
      have hle : H s ≤ n := hvle s hsmem
      have hne : H s ≠ n := by
        intro heq
        exact hsne (hvinj s hsmem v hvmem (by rw [heq, hvH]))
      omega
    rw [Nat.max_eq_left hbound]
  refine ⟨hHw, ?_, ?_, ?_⟩
  · intro c hc
    rw [hclos, Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · rw [hHw]
    · exact le_trans (hvle c hc) (Nat.le_succ n)
  · intro c hc c' hc' heq
    rw [hclos, Finset.mem_insert] at hc hc'
    rcases hc with rfl | hc <;> rcases hc' with rfl | hc'
    · rfl
    · have h1 : H c' ≤ n := hvle c' hc'
      omega
    · have h1 : H c ≤ n := hvle c hc
      omega
    · exact hvinj c hc c' hc' heq
  · rw [hclos, Finset.card_insert_of_notMem hwout, hvcard]

/-- Every member of a chain level is a chain top. -/
public theorem isChainTop_of_mem_chainLevel : ∀ (n v : ℕ), v ∈ chainLevel n → IsChainTop n v
  | 0, v, h => by
      rw [chainLevel_zero, Finset.mem_singleton] at h
      subst h
      exact isChainTop_zero
  | n + 1, v, h => by
      rw [chainLevel_succ, Finset.mem_biUnion] at h
      obtain ⟨v₀, hv₀, hstep⟩ := h
      rw [chainStep, Finset.mem_image] at hstep
      obtain ⟨S, hS, hcode⟩ := hstep
      rw [Finset.mem_powerset] at hS
      rw [← hcode]
      exact isChainTop_code_insert (isChainTop_of_mem_chainLevel n v₀ hv₀) hS

/-- **The steps above distinct chain tops are disjoint.**  If the same code arose from `v` and from `v'`, its children
would contain one node of height `n` from each side; heights are injective on a chain top's closure, so `v = v'`. -/
public theorem chainStep_disjoint {n v v' : ℕ} (hv : IsChainTop n v) (hv' : IsChainTop n v')
    (hne : v ≠ v') : Disjoint (chainStep v) (chainStep v') := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [chainStep, Finset.mem_image] at hw hw'
  obtain ⟨S, hS, hwS⟩ := hw
  obtain ⟨S', hS', hwS'⟩ := hw'
  rw [Finset.mem_powerset] at hS hS'
  have hins : insert v S = insert v' S' := code_injective (hwS.trans hwS'.symm)
  have hvH : H v = n := hv.1
  have hv'mem : v' ∈ closure v' := mem_closure_iff.mpr (Subtree.self v')
  have hvmem : v ∈ insert v' S' := by
    rw [← hins]
    exact Finset.mem_insert_self v S
  rcases Finset.mem_insert.mp hvmem with heq | hmem
  · exact hne heq
  · have hmem' : v ∈ closure v' := Finset.erase_subset v' (closure v') (hS' hmem)
    exact hne (hv'.2.2.1 v hmem' v' hv'mem (by rw [hvH, hv'.1]))

/-- **Each step contributes `2^n` new tops**: one for each subset of the `n` optional memberships. -/
public theorem card_chainStep {n v : ℕ} (hv : IsChainTop n v) : (chainStep v).card = 2 ^ n := by
  have hvmem : v ∈ closure v := mem_closure_iff.mpr (Subtree.self v)
  have hinj : Set.InjOn (fun S : Finset ℕ => code (insert v S))
      (((closure v).erase v).powerset : Set (Finset ℕ)) := by
    intro S hS S' hS' heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hS'
    have hins : insert v S = insert v S' := code_injective heq
    have hSne : v ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
    have hS'ne : v ∉ S' := fun h => (Finset.mem_erase.mp (hS' h)).1 rfl
    rw [← Finset.erase_insert hSne, ← Finset.erase_insert hS'ne, hins]
  rw [chainStep, Finset.card_image_of_injOn hinj, Finset.card_powerset,
    Finset.card_erase_of_mem hvmem, hv.2.2.2]
  have hc : n + 1 - 1 = n := by omega
  rw [hc]

/-- **The counting theorem.**  There are exactly `2 ^ n.choose 2` trees whose level profile is one node per level
`0, …, n` — one for each choice of the optional memberships `C(n,2)` in number.  This is the proved form of the
measurement `VON-C-000329` (`F = (1+q)^{C(R,2)}` at `q = 1`) and turns `VON-E-141`'s fibre sizes into arithmetic. -/
public theorem card_chainLevel (n : ℕ) : (chainLevel n).card = 2 ^ n.choose 2 := by
  induction n with
  | zero => rw [chainLevel_zero]; simp
  | succ n ih =>
      have hdisj : (chainLevel n : Set ℕ).PairwiseDisjoint chainStep := by
        intro v hv v' hv' hne
        exact chainStep_disjoint (isChainTop_of_mem_chainLevel n v hv)
          (isChainTop_of_mem_chainLevel n v' hv') hne
      have hconst : ∑ v ∈ chainLevel n, (chainStep v).card = (chainLevel n).card * 2 ^ n :=
        Finset.sum_const_nat (fun v hv => card_chainStep (isChainTop_of_mem_chainLevel n v hv))
      have hch : (n + 1).choose 2 = n.choose 2 + n := by
        rw [show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ' n 1,
          Nat.choose_one_right, Nat.add_comm]
      rw [chainLevel_succ, Finset.card_biUnion hdisj, hconst, ih, hch, ← pow_add]

/-- **A member of a chain level has the chain profile.**  The forward half of "the fibre over a chain profile is
`chainLevel n`": the profile is `1` on the occupied levels and `0` above. -/
public theorem profile_of_mem_chainLevel {n v : ℕ} (hv : v ∈ chainLevel n) (k : ℕ) :
    profile v k = if k ≤ n then 1 else 0 := by
  have hct := isChainTop_of_mem_chainLevel n v hv
  obtain ⟨hvH, hvle, hvinj, _⟩ := hct
  by_cases hk : k ≤ n
  · rw [if_pos hk, profile_eq]
    have hpos : 0 < ((closure v).filter fun c => H c = k).card := by
      rw [Finset.card_pos]
      obtain ⟨c, hsub, hcH⟩ := exists_subtree_height v k (by omega)
      exact ⟨c, by rw [Finset.mem_filter, mem_closure_iff]; exact ⟨hsub, hcH⟩⟩
    have hle1 : ((closure v).filter fun c => H c = k).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact hvinj a ha.1 b hb.1 (by rw [ha.2, hb.2])
    omega
  · rw [if_neg hk, profile_eq]
    have hempty : (closure v).filter (fun c => H c = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc heq
      have h1 : H c ≤ n := hvle c hc
      omega
    rw [hempty]
    rfl

/-!
# The converse: a chain profile is a `chainLevel`

`VON-C-000370` proved `|chainLevel n| = 2 ^ n.choose 2` and the family → fibre direction
(`profile_of_mem_chainLevel`).  `VON-E-201` measured the converse exhaustively on all 65,536 trees of height `≤ 4`.  This
module proves it.

The argument needs no descent: a chain profile makes the height function **injective on the closure**, so "the node at
level `k`" is well defined, and `exists_subtree_height` puts one node of every level `≤ H w` inside the closure of any
node `w`.  Hence for the unique kid `w` of `v` at level `n`, the closure of `w` is exactly the part of the closure of `v`
below level `n`, every kid of `v` lies in it, and `v = code (insert w (kids v \ {w}))` is one step of the recursion.
-/

/-- A code has the *chain profile* at level `n`: exactly one node at each level `0, …, n`, none above. -/
public def IsChainProfile (n v : ℕ) : Prop := ∀ k, profile v k = if k ≤ n then 1 else 0

/-- A level of the profile that counts `1` is a level with exactly one node. -/
public theorem existsUnique_of_profile_eq_one {t k : ℕ} (h : profile t k = 1) :
    ∃ a, a ∈ closure t ∧ H a = k ∧ ∀ b ∈ closure t, H b = k → b = a := by
  rw [profile_eq] at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hamem : a ∈ (closure t).filter (fun c => H c = k) := by
    rw [ha]
    exact Finset.mem_singleton_self a
  obtain ⟨hac, haH⟩ := Finset.mem_filter.mp hamem
  refine ⟨a, hac, haH, ?_⟩
  intro b hbc hbH
  have hbmem : b ∈ (closure t).filter (fun c => H c = k) := Finset.mem_filter.mpr ⟨hbc, hbH⟩
  rw [ha] at hbmem
  exact Finset.mem_singleton.mp hbmem

/-- **Heights are injective on a chain profile.**  Two nodes of the closure at the same level are the same node. -/
public theorem height_inj_of_chainProfile {n v : ℕ} (h : IsChainProfile n v) {c c' : ℕ}
    (hc : c ∈ closure v) (hc' : c' ∈ closure v) (hH : H c = H c') : c = c' := by
  have hcle : H c ≤ n := by
    by_contra hgt
    push_neg at hgt
    have h0 : profile v (H c) = 0 := by rw [h (H c), if_neg (by omega)]
    have hpos : 0 < profile v (H c) := profile_pos_iff.mpr (height_subtree_le (mem_closure_iff.mp hc))
    omega
  have hp : profile v (H c) = 1 := by rw [h (H c), if_pos hcle]
  obtain ⟨a, _, _, hun⟩ := existsUnique_of_profile_eq_one hp
  rw [hun c hc rfl, hun c' hc' hH.symm]

/-- A node of positive height has a child exactly one level down: the height is a supremum over the children. -/
public theorem exists_kid_height {c : ℕ} (h : 0 < H c) : ∃ d ∈ kids c, H d + 1 = H c := by
  have hne : (kids c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [kids_eq_empty_iff] at hempty
    subst hempty
    rw [height_eq_zero_iff.mpr rfl] at h
    exact absurd h (lt_irrefl 0)
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup (kids c) hne (fun d => H d + 1)
  exact ⟨d, hd, by rw [← hsup, sup_kids]⟩

/-- **The converse of `profile_of_mem_chainLevel`**: a chain profile at level `n` *is* a member of `chainLevel n`. -/
public theorem mem_chainLevel_of_chainProfile : ∀ (n v : ℕ), IsChainProfile n v → v ∈ chainLevel n
  | 0, v, h => by
      have hH : H v = 0 := by
        by_contra hne
        have hpos : 0 < H v := Nat.pos_of_ne_zero hne
        have h0 : profile v (H v) = 0 := by rw [h (H v), if_neg (by omega)]
        have hp : 0 < profile v (H v) := profile_pos_iff.mpr le_rfl
        omega
      rw [chainLevel_zero, Finset.mem_singleton, ← height_eq_zero_iff]
      exact hH
  | n + 1, v, h => by
      -- the top sits at level n+1
      have hHv : H v = n + 1 := by
        have hp : 0 < profile v (n + 1) := by
          rw [h (n + 1), if_pos (by omega)]
          exact Nat.one_pos
        have hle : n + 1 ≤ H v := profile_pos_iff.mp hp
        have hle2 : H v ≤ n + 1 := by
          by_contra hgt
          push_neg at hgt
          have h0 : profile v (H v) = 0 := by rw [h (H v), if_neg (by omega)]
          have hp2 : 0 < profile v (H v) := profile_pos_iff.mpr le_rfl
          omega
        omega
      have hclosV : v ∈ closure v := mem_closure_iff.mpr (Subtree.self v)
      -- the unique kid at level n
      obtain ⟨w, hw, hwH⟩ : ∃ w ∈ kids v, H w = n := by
        have hpos : 0 < H v := by omega
        obtain ⟨d, hd, hdH⟩ := exists_kid_height hpos
        exact ⟨d, hd, by omega⟩
      have hwsub : Subtree w v := Subtree.kid hw (Subtree.self w)
      -- the closure of that kid is exactly the closure below level n
      have hclosW : ∀ c, c ∈ closure w ↔ c ∈ closure v ∧ H c ≤ n := by
        intro c
        constructor
        · intro hc
          have hsub : Subtree c w := mem_closure_iff.mp hc
          refine ⟨mem_closure_iff.mpr (subtree_trans hsub hwsub), ?_⟩
          have h1 : H c ≤ H w := height_subtree_le hsub
          omega
        · rintro ⟨hc, hle⟩
          obtain ⟨d, hd, hdH⟩ := exists_subtree_height w (H c) (by rw [hwH]; exact hle)
          have hdcl : d ∈ closure v := mem_closure_iff.mpr (subtree_trans hd hwsub)
          have hdc : d = c := height_inj_of_chainProfile h hdcl hc hdH
          rw [← hdc]
          exact mem_closure_iff.mpr hd
      -- so the kid has the chain profile at level n, and is in the previous level by induction
      have hwprof : IsChainProfile n w := by
        intro k
        by_cases hk : k ≤ n
        · rw [if_pos hk, profile_eq]
          have hfil : (closure w).filter (fun c => H c = k) = (closure v).filter (fun c => H c = k) := by
            ext c
            rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨fun hc => ⟨((hclosW c).mp hc.1).1, hc.2⟩,
              fun hc => ⟨(hclosW c).mpr ⟨hc.1, by omega⟩, hc.2⟩⟩
          rw [hfil, ← profile_eq, h k, if_pos (by omega)]
        · rw [if_neg hk, profile_eq]
          have hempty : (closure w).filter (fun c => H c = k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro c hc hH
            have h1 : H c ≤ n := ((hclosW c).mp hc).2
            omega
          rw [hempty]
          rfl
      -- every kid of v lies in the closure of w, so v is one step above w
      have hkids_sub : kids v ⊆ closure w := by
        intro u hu
        have hucl : u ∈ closure v := kids_subset_closure hclosV hu
        have hule : H u ≤ n := by
          have h2 : H u + 1 ≤ H v := by
            have h3 := Finset.le_sup (s := kids v) (f := fun c => H c + 1) hu
            rw [sup_kids] at h3
            exact h3
          omega
        exact (hclosW u).mpr ⟨hucl, hule⟩
      have hS : kids v \ {w} ⊆ (closure w).erase w := by
        intro s hs
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hs
        exact Finset.mem_erase.mpr ⟨hs.2, hkids_sub hs.1⟩
      have hstep : v ∈ chainStep w := by
        rw [chainStep, Finset.mem_image]
        refine ⟨kids v \ {w}, by rw [Finset.mem_powerset]; exact hS, ?_⟩
        rw [Finset.insert_sdiff_self_of_mem hw, code_kids]
      rw [chainLevel_succ, Finset.mem_biUnion]
      exact ⟨w, mem_chainLevel_of_chainProfile n w hwprof, hstep⟩

/-- **The family is exactly the fibre.**  `chainLevel n` is the set of codes with the chain profile at level `n` — both
directions, so `VON-E-201`'s measured equality is a theorem. -/
public theorem mem_chainLevel_iff_chainProfile {n v : ℕ} :
    v ∈ chainLevel n ↔ IsChainProfile n v :=
  ⟨fun hv k => profile_of_mem_chainLevel hv k, mem_chainLevel_of_chainProfile n v⟩

end Von
