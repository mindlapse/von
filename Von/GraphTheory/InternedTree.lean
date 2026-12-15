module

public import Von.Combinatorics.DoubleCount
public import Von.GraphTheory.LocallyFiniteHeight

set_option autoImplicit false

/-!
# Trees interned as natural numbers

`code s = Σ_{i ∈ s} 2^i` is a bijection between finsets of naturals and naturals, so a hereditarily finite tree is
*represented by a single natural number*: children are bit positions (`kids`), a child's code is strictly smaller than its
parent's (`kid_lt`, because `2^c ≤ t`), and therefore every tree recursion is well founded on `ℕ`'s own order — with no
`PSet`, no quotient and no finiteness predicate.

The layer's main results:

* `code`, `kids`, `kid_lt`, `code_kids`, `kids_code` — the encoding is a bijection at the level of trees;
* `rebuildCode` — inserting `a` as a child of `b` and re-coding the ancestors, a **total** operation;
* `rebuildCode_self`, `rebuildCode_eq_self`, `Subtree` — its behaviour at and away from its target;
* `height_code`, `height_rebuildCode_self`, `height_mono_rebuild`, `height_rebuildCode_le` — height dynamics;
* `depthP`, `height_rebuildCode_eq` — the **exact** rise law: `H (rebuildCode a b t) = max (H a + 1 + depth_b(t)) (H t)`;
* `subtree_le`, `closure`, `exists_subtree_height`, `profile`, `profile_pos_iff`, `sum_profile` — the subtree profile is
  an interval that partitions the tree.
-/

/-!
The interned layer in its purest form: **a code is its tree**.

`code s = Σ_{i ∈ s} 2^i` is a bijection between finsets of naturals and naturals (Mathlib has both inverse laws as
`Finset.toFinset_bitIndices_sum_two_pow` and `Finset.sum_toFinset_bitIndices_two_pow`).  So a hereditarily finite tree can
be *represented by a single natural number*, with children read off by `bitIndices`, and — the point — **a child's code is
strictly smaller than its parent's**, because `2^c ≤ t`.  That gives well-founded recursion on `ℕ`'s own order, with no
`PSet`, no quotient and no finiteness predicate.
-/

namespace Von

/-- The bitset code of a finite set of labels. -/
@[expose] public def code (s : Finset ℕ) : ℕ := s.sum fun i => 2 ^ i

/-- Coding is injective: a natural number determines the set of its bit positions. -/
public theorem code_injective : Function.Injective code := by
  intro s t h
  have h' := congrArg (fun n => n.bitIndices.toFinset) h
  simpa [code, Finset.toFinset_bitIndices_sum_two_pow] using h'

/-- Coding is surjective: every natural number is the code of its own bit positions. -/
public theorem code_surjective : Function.Surjective code := by
  intro n
  exact ⟨n.bitIndices.toFinset, by
    simp [code, Finset.sum_toFinset_bitIndices_two_pow]⟩

/-- The children of a code: its bit positions.

Exposed (`@[expose]`) so that the bridge to the set layer can see that `kids` *is* the bit-position set — in a `module` file a
`public def`'s body is invisible to importers, and `kids_enc` needs exactly that identity. -/
@[expose] public def kids (t : ℕ) : Finset ℕ := t.bitIndices.toFinset

/-- **A child's code is smaller than its parent's.**  This is what replaces both the finiteness predicate and the quotient:
the tree recursion is well founded on `ℕ`'s own order. -/
public theorem kid_lt {c t : ℕ} (h : c ∈ kids t) : c < t := by
  have h1 : c ∈ t.bitIndices := by simpa [kids] using h
  have h2 : 2 ^ c ≤ t := Nat.two_pow_le_of_mem_bitIndices h1
  exact lt_of_lt_of_le Nat.lt_two_pow_self h2

/-- The code of a node is the code of its children's codes — the tree is recoverable from its number. -/
public theorem code_kids (t : ℕ) : code (kids t) = t := by
  simp [code, kids, Finset.sum_toFinset_bitIndices_two_pow]

/-- **The move, on codes.**  Every occurrence of the subterm with code `b` is replaced by the node whose children are `a` plus
the children of `b`; ancestors are rebuilt by coding the image of the rebuilt children.

The recursion is `Nat.strongRecOn` rather than the equation compiler: strong recursion hands the hypothesis `m < t` to the
body directly, so no `decreasing_by` annotation is needed, and `kid_lt` discharges it at the only place it is used. -/
public noncomputable def rebuildCode (a b : ℕ) : ℕ → ℕ := fun t =>
  Nat.strongRecOn t fun t ih =>
    if t = b then code (insert a (kids b))
    else code ((kids t).attach.image fun c => ih c.1 (kid_lt c.2))

/-- On its own target, the move is one insertion of children. -/
public theorem rebuildCode_self (a b : ℕ) : rebuildCode a b b = code (insert a (kids b)) := by
  rw [rebuildCode, Nat.strongRecOn_eq]
  rw [if_pos rfl]

/-- `Subtree b t`: the code `b` occurs in the tree coded by `t`.  Inductive, so its constructors are usable as hypotheses
without unfolding a recursion (`VON-C-000288`'s rule). -/
public inductive Subtree : ℕ → ℕ → Prop
  | self (t : ℕ) : Subtree t t
  | kid {b c t : ℕ} (hc : c ∈ kids t) (h : Subtree b c) : Subtree b t

/-- Occurrence is inherited from a child — the contrapositive is what localises the move. -/
public theorem subtree_kid {b c t : ℕ} (hc : c ∈ kids t) (h : Subtree b c) : Subtree b t :=
  Subtree.kid hc h

/-- **The move is the identity away from its target**, in the code setting: if `b` does not occur in `t`, rebuilding with
target `b` changes nothing. -/
public theorem rebuildCode_eq_self (a b : ℕ) : ∀ t : ℕ, ¬ Subtree b t → rebuildCode a b t = t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
      intro h
      have hne : t ≠ b := fun he => h (he ▸ Subtree.self b)
      have hstep : rebuildCode a b t = code ((kids t).attach.image (fun c => rebuildCode a b c.1)) := by
        rw [rebuildCode, Nat.strongRecOn_eq, if_neg hne]
        rfl
      rw [hstep]
      have himg : (kids t).attach.image (fun c => rebuildCode a b c.1) = kids t := by
        refine Finset.ext fun x => ⟨?_, ?_⟩
        · intro hx
          obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx
          have hnc : ¬ Subtree b c.1 := fun hs => h (subtree_kid c.2 hs)
          rw [← hc, ih c.1 (kid_lt c.2) hnc]
          exact c.2
        · intro hx
          have hnc : ¬ Subtree b x := fun hs => h (subtree_kid hx hs)
          exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, ih x (kid_lt hx) hnc⟩
      rw [himg, code_kids]

/-- **Membership in `kids` is well founded**, because children have smaller codes.  This is the hypothesis of the
library's `Von.locallyFiniteHeight`, so the code layer's height is an *instance* of the general instrument, not a new one. -/
public theorem kids_wf : WellFounded fun c t : ℕ => c ∈ kids t :=
  Subrelation.wf (fun {c t} h => kid_lt h) Nat.lt_wfRel.wf

/-- Instantiation: a code is a leaf exactly when it has no children.  Kept here as evidence of the instantiation, not promoted
(`VON-C-000295`). -/
public theorem codeHeight_eq_zero_iff (t : ℕ) :
    locallyFiniteHeight kids kids_wf t = 0 ↔ kids t = ∅ :=
  locallyFiniteHeight_eq_zero_iff

local notation "H" => (locallyFiniteHeight kids kids_wf)

/-- Decoding a code gives back its children: `kids` is a left inverse of `code`. -/
public theorem kids_code (s : Finset ℕ) : kids (code s) = s :=
  code_injective (by rw [code_kids])

/-- The height of a coded node, in terms of its (bare) child set. -/
public theorem height_code (s : Finset ℕ) : H (code s) = s.sup (fun c => H c + 1) := by
  rw [locallyFiniteHeight_eq, kids_code,
    Finset.sup_attach s (fun c => locallyFiniteHeight kids kids_wf c + 1)]

/-- The bare-supremum form of the recursion equation, which is the form suprema over `insert` compose with. -/
public theorem sup_kids (b : ℕ) : (kids b).sup (fun c => H c + 1) = H b := by
  rw [locallyFiniteHeight_eq,
    Finset.sup_attach (kids b) (fun c => locallyFiniteHeight kids kids_wf c + 1)]

/-- **What the move does to the height at its target**: adding `a` as a child of `b` makes `b`'s height the larger of
`height a + 1` and `height b`. -/
public theorem height_rebuildCode_self (a b : ℕ) : H (rebuildCode a b b) = max (H a + 1) (H b) := by
  rw [rebuildCode_self, height_code, Finset.sup_insert, sup_kids]

/-- **A code bounds all of its descendants**: subtree codes are at most the enclosing code.  This is what makes the
subtree set a subset of an initial segment, hence finite without any finiteness predicate. -/
public theorem subtree_le : ∀ {c t : ℕ}, Subtree c t → c ≤ t := by
  intro c t h
  induction h with
  | self => exact le_rfl
  | kid hc _ ih => exact le_trans ih (le_of_lt (kid_lt hc))

/-- A subtree is no taller than the tree containing it. -/
public theorem height_subtree_le : ∀ {c t : ℕ}, Subtree c t → H c ≤ H t := by
  intro c t h
  induction h with
  | self => exact le_rfl
  | kid hc _ ih => exact le_trans ih (le_of_lt (locallyFiniteHeight_lt hc))

/-- The subtree set of a code, as a `Finset`: the initial segment filtered by the subtree relation.  `subtree_le` is what
makes this the *whole* subtree set rather than a truncation. -/
public noncomputable def closure (t : ℕ) : Finset ℕ := by
  classical exact (Finset.range (t + 1)).filter (fun c => Subtree c t)

public theorem mem_closure_iff {c t : ℕ} : c ∈ closure t ↔ Subtree c t := by
  classical
  simp only [closure, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (subtree_le h), h⟩⟩

/-- **No gaps**: a finite tree occupies every height from `0` up to its own height.  This is the tree-level analogue of the
interval property `VON-P-014` establishes for cross-level pairs, and it is the content a profile theorem needs: the
height-profile is non-zero on `[0, height t]` and zero above it. -/
public theorem exists_subtree_height (t : ℕ) : ∀ h, h ≤ H t → ∃ c, Subtree c t ∧ H c = h := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
      intro h hh
      rcases eq_or_lt_of_le hh with heq | hlt
      · exact ⟨t, Subtree.self t, heq.symm⟩
      · have hpos : 0 < (kids t).sup (fun c => H c + 1) := by
          rw [sup_kids]; omega
        have hne : (kids t).Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          rw [h0] at hpos
          simp at hpos
        have hex : ∃ c ∈ kids t, h ≤ H c := by
          by_contra hcon
          push_neg at hcon
          have hle : (kids t).sup (fun c => H c + 1) ≤ h := by
            rw [Finset.sup_le_iff]
            intro c hc
            have := hcon c hc
            omega
          rw [sup_kids] at hle
          omega
        obtain ⟨c0, hc0, hc0le⟩ := hex
        obtain ⟨d, hdsub, hdeq⟩ := ih c0 (kid_lt hc0) h hc0le
        exact ⟨d, Subtree.kid hc0 hdsub, hdeq⟩

/-- The height profile of a code: how many subtrees sit at each height.

The body is exposed (`@[expose]`) so that `profile_eq` below can be exported: in a `module` file a `public def`'s body is
otherwise invisible even to a proof written beside it (`VON-C-000327`). -/
@[expose] public noncomputable def profile (t : ℕ) (h : ℕ) : ℕ := ((closure t).filter fun c => H c = h).card

/-- **The defining equation of `profile`**, exported because a `public def`'s body is not reducible outside this module
(`VON-C-000327`): every fact about a definition's *value* has to be stated beside it. -/
public theorem profile_eq (t h : ℕ) : profile t h = ((closure t).filter fun c => H c = h).card := rfl

/-- The profile is non-zero exactly on the occupied range `[0, height t]` — `exists_subtree_height` below, `height_subtree_le`
above.  Together the two give that the profile's support is an interval. -/
public theorem profile_pos_iff {t h : ℕ} : 0 < profile t h ↔ h ≤ H t := by
  classical
  constructor
  · intro hp
    change 0 < ((closure t).filter fun c => H c = h).card at hp
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
    rw [Finset.mem_filter] at hc
    rw [← hc.2]
    exact height_subtree_le (mem_closure_iff.mp hc.1)
  · intro hh
    obtain ⟨c, hsub, hc⟩ := exists_subtree_height t h hh
    change 0 < ((closure t).filter fun c => H c = h).card
    rw [Finset.card_pos]
    exact ⟨c, by rw [Finset.mem_filter, mem_closure_iff]; exact ⟨hsub, hc⟩⟩

/-- **The profile partitions the subtree set**: summing the profile over the occupied range recovers the number of subtrees. -/
public theorem sum_profile (t : ℕ) : ∑ h ∈ Finset.range (H t + 1), profile t h = (closure t).card := by
  classical
  refine (Finset.sum_card_fiberwise_eq_card_filter (closure t) (Finset.range (H t + 1)) H).trans ?_
  rw [show (closure t).filter (fun c => H c ∈ Finset.range (H t + 1)) = closure t from
    Finset.filter_true_of_mem fun c hc => by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (height_subtree_le (mem_closure_iff.mp hc))]

/-- Away from its target, the move acts on the children and re-codes: the height is the supremum of the rebuilt children's
heights, raised by one. -/
public theorem height_rebuildCode_of_ne (a b t : ℕ) (hne : t ≠ b) :
    H (rebuildCode a b t) = (kids t).sup (fun c => H (rebuildCode a b c) + 1) := by
  have hun : rebuildCode a b t = code ((kids t).attach.image fun c => rebuildCode a b c.1) := by
    rw [rebuildCode, Nat.strongRecOn_eq, if_neg hne]
    rfl
  rw [hun, height_code, Finset.sup_image]
  show (kids t).attach.sup (fun c => H (rebuildCode a b c.1) + 1)
      = (kids t).sup (fun c => H (rebuildCode a b c) + 1)
  exact Finset.sup_attach (kids t) (fun c => H (rebuildCode a b c) + 1)

/-- **The move never lowers a height.**  Rebuilding inserts `a` into one child set and re-codes the ancestors; since a
supremum is monotone in its index set and every child's height only rises, the root's height can only rise.  This is the
qualitative half of the profile theorem: the top entry of the profile can only move up. -/
public theorem height_mono_rebuild (a b t : ℕ) : H t ≤ H (rebuildCode a b t) := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
      by_cases hne : t = b
      · subst hne
        rw [height_rebuildCode_self]
        omega
      · rw [height_rebuildCode_of_ne (a := a) (b := b) (t := t) hne, ← sup_kids t]
        apply Finset.sup_le
        intro c hc
        have h1 : H c + 1 ≤ H (rebuildCode a b c) + 1 := by
          have := ih c (kid_lt hc); omega
        exact le_trans h1 (Finset.le_sup (f := fun c => H (rebuildCode a b c) + 1) hc)

/-- **WARNING — this is not the occurrence depth.**  `depth b t` puts `0` at every leaf that does not contain `b`, so paths
descending through subtrees that do not contain `b` still accrue depth, and `depth b t` can exceed the length of any path from
`t` to an occurrence of `b` (`VON-C-000303`; 511 disagreements below `t = 200`).  Use `depthP` for the occurrence depth.

The definition is kept because `height_rebuildCode_le` below is a true statement about it, and because the record of why it is the
wrong measure is part of the development, but **no theorem should be stated in terms of it again**. -/
public noncomputable def depth (b : ℕ) : ℕ → ℕ := fun t =>
  Nat.strongRecOn t fun t ih =>
    if t = b then 0 else (kids t).attach.sup fun c => ih c.1 (kid_lt c.2) + 1

public theorem depth_self (b : ℕ) : depth b b = 0 := by
  rw [depth, Nat.strongRecOn_eq, if_pos rfl]

public theorem depth_of_ne {b t : ℕ} (h : t ≠ b) :
    depth b t = (kids t).attach.sup (fun c => depth b c.1 + 1) := by
  rw [depth, Nat.strongRecOn_eq, if_neg h]
  rfl

/-- The depth of a child, raised by one, is at most the depth of the parent. -/
public theorem depth_kid_le {b c t : ℕ} (hc : c ∈ kids t) (hb : t ≠ b) : depth b c + 1 ≤ depth b t := by
  rw [depth_of_ne hb]
  exact Finset.le_sup (f := fun c : {x // x ∈ kids t} => depth b c.1 + 1)
    (Finset.mem_attach _ ⟨c, hc⟩)

/-- **Upper bound on the move's effect on the root's height**, unconditional in whether `b` occurs: the height rises by at
most `H a + 1` plus the greatest depth of an occurrence. -/
public theorem height_rebuildCode_le (a b t : ℕ) :
    H (rebuildCode a b t) ≤ max (H a + 1 + depth b t) (H t) := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
      by_cases hb : t = b
      · subst hb
        rw [height_rebuildCode_self, depth_self]
      · rw [height_rebuildCode_of_ne (a := a) (b := b) (t := t) hb]
        rw [Finset.sup_le_iff]
        intro c hc
        have h1 : H (rebuildCode a b c) ≤ max (H a + 1 + depth b c) (H c) := ih c (kid_lt hc)
        have h2 : depth b c + 1 ≤ depth b t := depth_kid_le hc hb
        have h3 : H c + 1 ≤ H t := by
          rw [show H t = (kids t).sup (fun c => H c + 1) from (sup_kids t).symm]
          exact Finset.le_sup (f := fun c => H c + 1) hc
        rcases le_max_iff.mp h1 with h1a | h1b
        · refine le_trans ?_ (le_max_left _ _)
          calc H (rebuildCode a b c) + 1
              ≤ (H a + 1 + depth b c) + 1 := Nat.add_le_add_right h1a 1
            _ = H a + 1 + (depth b c + 1) := by omega
            _ ≤ H a + 1 + depth b t := Nat.add_le_add_left h2 _
        · refine le_trans ?_ (le_max_right _ _)
          calc H (rebuildCode a b c) + 1 ≤ H c + 1 := Nat.add_le_add_right h1b 1
            _ ≤ H t := h3

/-- **Depth with an absence sentinel.**  `⊥` means "`b` does not occur at or below this node", `0` means "this node is
`b`", and `d + 1` means "`d` is the greatest occurrence depth below".  The distinction between *no path* and *a path of length
zero* is what `depth` lost (`VON-C-000303`), and it is exactly what exactness needs: a leaf that is not `b` has depth `⊥`, and
suprema over empty sets are `⊥`, so absence propagates. -/
public noncomputable def depthB (b : ℕ) : ℕ → WithBot ℕ := fun t =>
  Nat.strongRecOn t fun t ih =>
    if t = b then 0 else (kids t).attach.sup fun c => ih c.1 (kid_lt c.2) + 1

public theorem depthB_self (b : ℕ) : depthB b b = 0 := by
  rw [depthB, Nat.strongRecOn_eq, if_pos rfl]

public theorem depthB_of_ne {b t : ℕ} (h : t ≠ b) :
    depthB b t = (kids t).attach.sup (fun c => depthB b c.1 + 1) := by
  rw [depthB, Nat.strongRecOn_eq, if_neg h]
  rfl

/-- Absence forces `⊥`: the sentinel propagates through the whole subtree. -/
public theorem depthB_eq_bot_of_not_subtree : ∀ (t b : ℕ), ¬ Subtree b t → depthB b t = ⊥ := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
      intro b h
      by_cases htb : t = b
      · exact absurd (htb ▸ Subtree.self b) h
      · rw [depthB_of_ne htb, Finset.sup_eq_bot_iff]
        intro c hc
        have hnc : ¬ Subtree b c.1 := fun hs => h (Subtree.kid c.2 hs)
        rw [ih c.1 (kid_lt c.2) b hnc, WithBot.bot_add]

/-- An occurrence forces a non-`⊥` depth.  Proved by recursion on `t` with `cases` on the occurrence, so that no constructor
variable has to be named — the `@kid` form of `Subtree`'s induction does not expose the hypothesis cleanly. -/
public theorem depthB_bot_imp_not_subtree : ∀ (t b : ℕ), depthB b t = ⊥ → ¬ Subtree b t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
      intro b hbot hsub
      by_cases htb : t = b
      · subst htb
        rw [depthB_self] at hbot
        exact WithBot.coe_ne_bot hbot
      · rw [depthB_of_ne htb] at hbot
        cases hsub with
        | self => exact htb rfl
        | kid hc h' =>
            have hall : ∀ x ∈ (kids t).attach, depthB b x.1 + 1 = ⊥ :=
              (Finset.sup_eq_bot_iff (fun x : {x // x ∈ kids t} => depthB b x.1 + 1) _).mp hbot
            have h1 := hall ⟨_, hc⟩ (Finset.mem_attach _ _)
            rcases (WithBot.add_eq_bot.mp h1) with h1 | h1
            · exact ih _ (kid_lt hc) b h1 h'
            · exact WithBot.coe_ne_bot h1

/-- **The sentinel is exact**: `depthB b t = ⊥` precisely when `b` does not occur in the tree.  This is the lemma `depth` could
not have, and it is what makes the exact rise law statable (`VON-C-000303`). -/
public theorem depthB_eq_bot_iff {b t : ℕ} : depthB b t = ⊥ ↔ ¬ Subtree b t :=
  ⟨fun h hs => depthB_bot_imp_not_subtree t b h hs, depthB_eq_bot_of_not_subtree t b⟩

/-- A child's sentinel depth, raised by one, is at most its parent's. -/
public theorem depthB_kid_le {b c t : ℕ} (hc : c ∈ kids t) (hb : t ≠ b) :
    depthB b c + 1 ≤ depthB b t := by
  rw [depthB_of_ne hb]
  exact Finset.le_sup (f := fun x : {x // x ∈ kids t} => depthB b x.1 + 1)
    (Finset.mem_attach _ ⟨c, hc⟩)

/-- **Attainment**: when the sentinel depth is an actual number, some child realises it — and that child is a genuine
occurrence, because non-containing children contribute `⊥`, which a supremum ignores.  This is the lemma whose absence was
`-000302`'s obstruction, and the sentinel is what makes it true rather than nearly true. -/
public theorem exists_kid_depthB_attained {b t d : ℕ} (hd : depthB b t = some d) (hb : t ≠ b) :
    ∃ c ∈ kids t, depthB b c + 1 = some d := by
  rw [depthB_of_ne hb] at hd
  have hne : (kids t).attach.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hd
    simp at hd
  obtain ⟨x, -, hsup⟩ :=
    Finset.exists_mem_eq_sup (kids t).attach hne (fun x : {x // x ∈ kids t} => depthB b x.1 + 1)
  exact ⟨x.1, x.2, by rw [← hsup]; exact hd⟩

/-- Factoring for the exact law (`VON-C-000304`): the `WithBot` coercions that inline `simpa` could not handle. -/
public theorem depthB_some_add {b c e : ℕ} (h : depthB b c = some e) :
    depthB b c + 1 = some (e + 1) := by
  rw [h]
  rfl

public theorem some_le_some {e d : ℕ} (h : (some e : WithBot ℕ) ≤ some d) : e ≤ d := by
  have h' : (↑e : WithBot ℕ) ≤ ↑d := by simpa using h
  exact WithBot.coe_le_coe.mp h'

public theorem some_eq_zero {d : ℕ} (h : (0 : WithBot ℕ) = some d) : d = 0 := by
  have h' : (0 : ℕ) = d := WithBot.coe_inj.mp (by simpa [WithBot.some_eq_coe] using h)
  exact h'.symm

/-- A non-containing child is untouched by the move, so its height is unchanged. -/
public theorem height_kid_of_bot (a b c : ℕ) (hbot : depthB b c = ⊥) :
    H (rebuildCode a b c) + 1 = H c + 1 := by
  rw [rebuildCode_eq_self a b c (depthB_eq_bot_iff.mp hbot)]

/-- **The pruned child relation**: those children that still contain an occurrence of `b`.  Descending only through these
removes the junk that poisoned `depth` (`VON-C-000303`) and removes the need for a sentinel entirely (`-000305`): a node with
no such child is a leaf of the pruned tree, and a leaf of the pruned tree is exactly where the paths to `b` end. -/
public noncomputable def kidsTo (b t : ℕ) : Finset ℕ := by
  classical exact (kids t).filter (fun c => Subtree b c)

public theorem kidsTo_lt {b c t : ℕ} (h : c ∈ kidsTo b t) : c < t := by
  classical
  exact kid_lt (Finset.mem_filter.mp h).1

public theorem kidsTo_wf (b : ℕ) : WellFounded fun c t : ℕ => c ∈ kidsTo b t :=
  Subrelation.wf (fun {c t} h => kidsTo_lt h) Nat.lt_wfRel.wf

/-- **The depth of `b` in the tree coded by `t`**: the height of `t` in the pruned child relation — that is, the length of the
longest descending path from `t` that ends at an occurrence of `b`.  No case split at `t = b` is needed: the pruned children of
`b` itself are empty, because an occurrence inside a child would force `b ≤ c < b`. -/
public noncomputable def depthP (b t : ℕ) : ℕ := locallyFiniteHeight (kidsTo b) (kidsTo_wf b) t

/-- The recursion equation for the pruned depth. -/
public theorem depthP_eq (b t : ℕ) :
    depthP b t = (kidsTo b t).attach.sup (fun c => depthP b c.1 + 1) := by
  classical
  exact locallyFiniteHeight_eq (kidsTo b) (kidsTo_wf b) t

/-- The pruned children of `b` are empty: an occurrence inside a child of `b` would force `b ≤ c < b`. -/
public theorem kidsTo_self (b : ℕ) : kidsTo b b = ∅ := by
  classical
  by_contra hne
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
  have h1 : c < b := kid_lt hc1
  have h2 : b ≤ c := subtree_le hc2
  omega

/-- The depth of `b` in its own tree is zero. -/
public theorem depthP_self (b : ℕ) : depthP b b = 0 := by
  rw [depthP_eq, kidsTo_self]
  simp

/-- An occurrence below a non-`b` node forces a pruned child. -/
public theorem kidsTo_nonempty {b t : ℕ} (hsub : Subtree b t) (hne : t ≠ b) :
    (kidsTo b t).Nonempty := by
  classical
  cases hsub with
  | self => exact absurd rfl hne
  | kid hc h' => exact ⟨_, Finset.mem_filter.mpr ⟨hc, h'⟩⟩

/-- **The exact rise law.**  If `b` occurs in the tree coded by `t`, the move raises the root's height to exactly
`max (H a + 1 + depth b t) (H t)` — no slack in either direction.  This is `VON-E-120`'s measured identity (42,025/42,025 rows
with exact equality), proved. -/
public theorem height_rebuildCode_eq (a b : ℕ) :
    ∀ t : ℕ, Subtree b t → H (rebuildCode a b t) = max (H a + 1 + depthP b t) (H t) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
      intro hsub
      classical
      by_cases hb : t = b
      · rw [hb, height_rebuildCode_self, depthP_self, Nat.add_zero]
      · rw [height_rebuildCode_of_ne (a := a) (b := b) (t := t) hb, depthP_eq]
        have hkid : ∀ c ∈ kids t, H (rebuildCode a b c) + 1
            ≤ max (H a + 1 + (kidsTo b t).attach.sup (fun c => depthP b c.1 + 1)) (H t) := by
          intro c hc
          have hct : H c + 1 ≤ H t := Nat.succ_le_of_lt (locallyFiniteHeight_lt hc)
          by_cases hsc : Subtree b c
          · rw [ih c (kid_lt hc) hsc, max_add]
            refine max_le ?_ ?_
            · refine le_trans ?_ (le_max_left _ _)
              have hD : depthP b c + 1
                  ≤ (kidsTo b t).attach.sup (fun c => depthP b c.1 + 1) :=
                Finset.le_sup (f := fun c : {x // x ∈ kidsTo b t} => depthP b c.1 + 1)
                  (Finset.mem_attach _ ⟨c, Finset.mem_filter.mpr ⟨hc, hsc⟩⟩)
              omega
            · exact le_trans hct (le_max_right _ _)
          · rw [rebuildCode_eq_self a b c hsc]
            exact le_trans hct (le_max_right _ _)
        refine le_antisymm ?_ ?_
        · rw [Finset.sup_le_iff]
          exact hkid
        · rw [max_le_iff]
          constructor
          · obtain ⟨c0, hc0mem, hc0eq⟩ :=
              Finset.exists_mem_eq_sup (kidsTo b t).attach
                (by obtain ⟨c, hc⟩ := kidsTo_nonempty hsub hb; exact ⟨⟨c, hc⟩, Finset.mem_attach _ _⟩)
                (fun c : {x // x ∈ kidsTo b t} => depthP b c.1 + 1)
            obtain ⟨hc0kids, hc0sub⟩ := Finset.mem_filter.mp c0.2
            refine le_trans ?_ (Finset.le_sup (f := fun c => H (rebuildCode a b c) + 1) hc0kids)
            rw [ih c0.1 (kid_lt hc0kids) hc0sub, max_add]
            refine le_trans ?_ (le_max_left _ _)
            omega
          · rw [← sup_kids t, Finset.sup_le_iff]
            intro c hc
            exact le_trans (Nat.add_le_add_right (height_mono_rebuild a b c) 1)
              (Finset.le_sup (f := fun c => H (rebuildCode a b c) + 1) hc)

/-- **Upper bound in the correct measure**, and now unconditional in whether `b` occurs: with the pruned depth the estimate is
sharp, since it is attained whenever `b` does occur (`height_rebuildCode_eq`). -/
public theorem height_rebuildCode_le_depthP (a b t : ℕ) :
    H (rebuildCode a b t) ≤ max (H a + 1 + depthP b t) (H t) := by
  by_cases hsub : Subtree b t
  · rw [height_rebuildCode_eq a b t hsub]
  · rw [rebuildCode_eq_self a b t hsub]
    exact le_max_right _ _

/-- The other clause of the case analysis: when `b` does not occur, the edit does nothing and the height is untouched.  Together
with `height_rebuildCode_eq` this covers every case, which is why no `if`-valued statement is needed. -/
public theorem height_rebuildCode_eq_of_not_subtree (a b t : ℕ) (h : ¬ Subtree b t) :
    H (rebuildCode a b t) = H t := by
  rw [rebuildCode_eq_self a b t h]

/-- **No gaps along the path to `b`**: every depth between `0` and `depthP b t` is realised by a node reachable from `t`
through the pruned relation.  This is the layer's form of the row-connectivity property measured as `VON-E-089` (14/14): the
depths of an actual path form an interval, so `depthP` is a genuine distance and not merely a supremum.

Proved by the supremal-non-attainment argument rather than by the discrete intermediate value theorem: heights along `kidsTo`
can drop by more than one, so they are not a fine step function (`VON-C-000300`). -/
public theorem exists_reachable_depthP (b : ℕ) :
    ∀ t d, d ≤ depthP b t →
      ∃ x, Relation.ReflTransGen (fun s c => c ∈ kidsTo b s) t x ∧ depthP b x = d := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
      intro d hd
      classical
      rcases eq_or_lt_of_le hd with heq | hlt
      · exact ⟨t, Relation.ReflTransGen.refl, heq.symm⟩
      · have hpos : 0 < depthP b t := lt_of_le_of_lt (Nat.zero_le d) hlt
        have hne : (kidsTo b t).attach.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          rw [depthP_eq, hempty] at hpos
          simp at hpos
        obtain ⟨c0, -, hc0eq⟩ :=
          Finset.exists_mem_eq_sup (kidsTo b t).attach hne
            (fun c : {x // x ∈ kidsTo b t} => depthP b c.1 + 1)
        have hval : depthP b t = depthP b c0.1 + 1 := by
          rw [depthP_eq]; exact hc0eq
        have hdle : d ≤ depthP b c0.1 := by omega
        obtain ⟨x, hx, hxd⟩ := ih c0.1 (kidsTo_lt c0.2) d hdle
        exact ⟨x, Relation.ReflTransGen.head c0.2 hx, hxd⟩

/-- **Attainment** for the pruned depth, in the form the height comparison needs: a positive depth is realised by a pruned child. -/
public theorem exists_kid_depthP_attained {b t : ℕ} (hd : 0 < depthP b t) :
    ∃ c ∈ kidsTo b t, depthP b c + 1 = depthP b t := by
  classical
  have hne : (kidsTo b t).attach.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [depthP_eq, hempty] at hd
    simp at hd
  obtain ⟨c0, -, hc0⟩ :=
    Finset.exists_mem_eq_sup (kidsTo b t).attach hne (fun c : {x // x ∈ kidsTo b t} => depthP b c.1 + 1)
  exact ⟨c0.1, c0.2, by
    show depthP b c0.1 + 1 = depthP b t
    conv_rhs => rw [depthP_eq]
    exact hc0.symm⟩

/-- **Depth is paid for by height**: along a path to an occurrence of `b`, every step lowers the height by at least one, so
`height b` plus the number of steps is at most `height t`.  This is the comparison that makes the rank hypothesis of the toggle
work (`VON-C-000315`). -/
public theorem height_add_depthP_le {b t : ℕ} (hsub : Subtree b t) : H b + depthP b t ≤ H t := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
      classical
      by_cases hb : t = b
      · subst hb
        rw [depthP_self, Nat.add_zero]
      · have hpos : 0 < depthP b t := by
          obtain ⟨c, hc⟩ := kidsTo_nonempty hsub hb
          have : depthP b c + 1 ≤ depthP b t := by
            conv_rhs => rw [depthP_eq]
            exact Finset.le_sup (f := fun x : {x // x ∈ kidsTo b t} => depthP b x.1 + 1)
              (Finset.mem_attach _ ⟨c, hc⟩)
          omega
        obtain ⟨c0, hc0mem, hc0eq⟩ := exists_kid_depthP_attained hpos
        obtain ⟨hc0kid, hc0sub⟩ := Finset.mem_filter.mp hc0mem
        have hrec := ih c0 (kid_lt hc0kid) hc0sub
        have hct : H c0 + 1 ≤ H t := Nat.succ_le_of_lt (locallyFiniteHeight_lt hc0kid)
        omega

/-- **The toggle is rank-preserving when the inserted element has lower rank.**  Under `height a < height b` the exact rise law
collapses to the identity: `height a + 1 ≤ height b` and `height b + depth b t ≤ height t`, so neither term of the maximum exceeds
`height t`.  This is the proved half of `VON-C-000315`'s rank hypothesis. -/
public theorem height_rebuildCode_eq_of_lt {a b t : ℕ} (hlt : H a < H b) (hsub : Subtree b t) :
    H (rebuildCode a b t) = H t := by
  rw [height_rebuildCode_eq a b t hsub]
  refine max_eq_right ?_
  have h1 : H a + 1 + depthP b t ≤ H b + depthP b t := by omega
  have h2 : H b + depthP b t ≤ H t := height_add_depthP_le hsub
  omega

/-- **The edit is the identity when the member is already there**: inserting `a` into `kids b` changes nothing, so every
occurrence of `b` rebuilds to itself and every ancestor is re-coded to itself.  This is the `already_member ⟹ Δc = 0` half of
`VON-E-090`'s measured dichotomy, proved rather than measured. -/
public theorem rebuildCode_eq_self_of_mem {a b t : ℕ} (ha : a ∈ kids b) : rebuildCode a b t = t := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
      by_cases ht : t = b
      · subst ht
        rw [rebuildCode_self, Finset.insert_eq_of_mem ha, code_kids]
      · have hstep : rebuildCode a b t = code ((kids t).attach.image fun c => rebuildCode a b c.1) := by
          rw [rebuildCode, Nat.strongRecOn_eq, if_neg ht]
          rfl
        rw [hstep]
        have himg : ((kids t).attach.image fun c => rebuildCode a b c.1) = kids t := by
          refine Finset.ext fun x => ⟨?_, ?_⟩
          · intro hx
            obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hx
            rw [← hc, ih c.1 (kid_lt c.2)]
            exact c.2
          · intro hx
            exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, ih x (kid_lt hx)⟩
        rw [himg, code_kids]

/-- **The other half of the target dichotomy**: if the member is *not* already present, the edit genuinely changes the code.  With
`rebuildCode_eq_self_of_mem` this makes `a ∈ kids b` exactly the condition under which the move is inert at its target. -/
public theorem rebuildCode_self_ne_of_not_mem {a b : ℕ} (ha : a ∉ kids b) :
    rebuildCode a b b ≠ b := by
  intro h
  rw [rebuildCode_self] at h
  have h2 : insert a (kids b) = kids b := code_injective (by rw [h, code_kids])
  exact ha (h2 ▸ Finset.mem_insert_self a (kids b))

/-- Subtree membership is transitive along the child relation. -/
public theorem subtree_trans {c v t : ℕ} (hcv : Subtree c v) (hvt : Subtree v t) : Subtree c t := by
  induction hvt with
  | self => exact hcv
  | kid hc _ ih => exact Subtree.kid hc ih

/-- A member of a node of the closure is itself in the closure. -/
public theorem kids_subset_closure {v t : ℕ} (hv : v ∈ closure t) : kids v ⊆ closure t := by
  intro c hc
  rw [mem_closure_iff] at hv ⊢
  exact subtree_trans (Subtree.kid hc (Subtree.self c)) hv

/-- **The cross-level invariant is an edge count** (`VON-C-000323`).  With the pair orientation "higher-rank node first", the
incomparable cross-level pairs plus the membership edges account for all lower-rank pairs:

`#{p : H p.2 < H p.1, p.2 ∉ kids p.1} + Σ_v |kids v| = Σ_a #{b : H b < H a}`.

The subtracted-but-restored middle term is the edge count `E = Σ_v |kids v|`, i.e. `ZFSet.edgeCount` in this representation; so on a fixed
level profile, where the right-hand side is constant, the pair count is `K(profile) − E`. -/
public theorem card_crossPairs_add_edges (t : ℕ) :
    (((closure t).product (closure t)).filter
        (fun p => H p.2 < H p.1 ∧ p.2 ∉ kids p.1)).card
      + (closure t).sum (fun v => (kids v).card)
      = (closure t).sum (fun a => ((closure t).filter (fun b => H b < H a)).card) := by
  classical
  set A := closure t with hA
  have hfibE : (∑ a ∈ A, (A.filter (fun b => b ∈ kids a)).card)
      = ((A.product A).filter (fun p => p.2 ∈ kids p.1)).card :=
    Finset.sum_card_filter_eq_card_filter_product (s := A) (r := fun a b => b ∈ kids a)
  have hmem : A.sum (fun v => (kids v).card)
      = ((A.product A).filter (fun p => p.2 ∈ kids p.1)).card := by
    rw [← hfibE]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have hsub : kids v ⊆ A := by rw [hA]; exact kids_subset_closure hv
    have hflt : A.filter (fun b => b ∈ kids v) = kids v := by
      ext b
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hflt]
  have hsub : (A.product A).filter (fun p => H p.2 < H p.1 ∧ p.2 ∈ kids p.1)
      = (A.product A).filter (fun p => p.2 ∈ kids p.1) := by
    refine Finset.filter_congr ?_
    intro p _
    exact ⟨fun h => h.2, fun h => ⟨locallyFiniteHeight_lt h, h⟩⟩
  have hfibH : (∑ a ∈ A, (A.filter (fun b => H b < H a)).card)
      = ((A.product A).filter (fun p => H p.2 < H p.1)).card :=
    Finset.sum_card_filter_eq_card_filter_product (s := A) (r := fun a b => H b < H a)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (A.product A).filter (fun p => H p.2 < H p.1)) (p := fun p => p.2 ∈ kids p.1)
  simp only [Finset.filter_filter] at hsplit
  rw [hsub] at hsplit
  rw [← hfibH] at hsplit
  rw [← hmem] at hsplit
  omega

/-- The empty set is coded by zero.  Exported from this module because `code`'s body is **not** unfoldable outside it: a `public def` in a
module file can be used anywhere but reduced only where it is defined, so every fact about its *value* must be stated here. -/
public theorem code_empty : code ∅ = 0 := by simp [code]

/-- A singleton codes to a power of two: `code {k} = 2 ^ k`. -/
public theorem code_singleton (k : ℕ) : code {k} = 2 ^ k := by simp [code]

/-- The empty tree has no children. -/
public theorem kids_zero : kids 0 = ∅ := by simp [kids]

/-- A tree has no children exactly when it is the empty tree. -/
public theorem kids_eq_empty_iff {t : ℕ} : kids t = ∅ ↔ t = 0 := by
  constructor
  · intro h
    have hc := code_kids t
    rw [h, code_empty] at hc
    exact hc.symm
  · intro h
    subst h
    exact kids_zero

/-- The code height vanishes exactly at the empty tree. -/
public theorem height_eq_zero_iff {t : ℕ} : H t = 0 ↔ t = 0 := by
  rw [locallyFiniteHeight_eq_zero_iff, kids_eq_empty_iff]

/-- Every tree contains the empty tree: descend through children until the rank bottoms out. -/
public theorem subtree_zero (t : ℕ) : Subtree 0 t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t = 0
    · rw [h]; exact Subtree.self 0
    · have hk : kids t ≠ ∅ := fun he => h (kids_eq_empty_iff.mp he)
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hk
      exact Subtree.kid hc (ih c (kid_lt hc))

/-- The number of positive-rank nodes in a closure is one less than its size: exactly one closure node has rank zero. -/
public theorem card_pos_rank (t : ℕ) :
    ((closure t).filter (fun v => H v ≠ 0)).card = (closure t).card - 1 := by
  classical
  have hzero_mem : (0 : ℕ) ∈ closure t := by
    rw [mem_closure_iff]; exact subtree_zero t
  have hfilt : (closure t).filter (fun v => H v ≠ 0) = closure t \ {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hne⟩
      exact ⟨hv, fun h0 => hne (h0 ▸ height_eq_zero_iff.mpr rfl)⟩
    · rintro ⟨hv, hne⟩
      exact ⟨hv, fun hzero => hne (height_eq_zero_iff.mp hzero)⟩
  rw [hfilt, Finset.card_sdiff]
  have hinter : {0} ∩ closure t = ({0} : Finset ℕ) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hzero_mem⟩⟩
  rw [hinter]
  simp

/-- **The closure carries at least `|closure| − 1` membership edges.**  Every node of positive rank has a member, and exactly one node of the
closure has rank zero, so the edge count dominates the number of positive-rank nodes. -/
public theorem edge_ge_card_sub_one (t : ℕ) :
    (closure t).card - 1 ≤ (closure t).sum (fun v => (kids v).card) := by
  classical
  have hcard := card_pos_rank t
  have hle : ((closure t).filter (fun v => H v ≠ 0)).card
      ≤ (closure t).sum (fun v => (kids v).card) := by
    have hstep : ((closure t).filter (fun v => H v ≠ 0)).card
        = (closure t).sum (fun v => if H v ≠ 0 then 1 else 0) := by
      rw [Finset.card_filter]
    rw [hstep]
    refine Finset.sum_le_sum ?_
    intro v _
    by_cases h : H v ≠ 0
    · rw [if_pos h]
      have hne : kids v ≠ ∅ := fun he => h (height_eq_zero_iff.mpr (kids_eq_empty_iff.mp he))
      exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    · rw [if_neg h]; exact Nat.zero_le _
  omega

/-- **A closed-form upper bound on the cross-level pair count.**  The edge count is at least `|closure| − 1`, and the pair count plus the
edge count is fixed by the profile, so

`c ≤ Σ_a #{b : H b < H a} − (|closure t| − 1)`.

Sharp for chains (`VON-C-000326`); strictly slack for every other profile (`VON-C-000325`). -/
public theorem card_crossPairs_le (t : ℕ) :
    (((closure t).product (closure t)).filter
        (fun p => H p.2 < H p.1 ∧ p.2 ∉ kids p.1)).card
      ≤ (closure t).sum (fun a => ((closure t).filter (fun b => H b < H a)).card)
        - ((closure t).card - 1) := by
  have h1 := card_crossPairs_add_edges t
  have h2 := edge_ge_card_sub_one t
  omega

/-- **A sparse tree attains the edge bound.**  If every node of the closure has at most one member, the edge count is exactly
`|closure t| − 1`: each positive-rank node contributes exactly one edge and the empty tree contributes none. -/
public theorem edge_eq_card_sub_one_of_sparse (t : ℕ)
    (hsp : ∀ v ∈ closure t, (kids v).card ≤ 1) :
    (closure t).sum (fun v => (kids v).card) = (closure t).card - 1 := by
  classical
  have hpoint : ∀ v ∈ closure t, (kids v).card ≤ if H v ≠ 0 then 1 else 0 := by
    intro v hv
    by_cases h : H v ≠ 0
    · rw [if_pos h]; exact hsp v hv
    · rw [if_neg h]
      have hv0 : v = 0 := height_eq_zero_iff.mp (not_not.mp h)
      rw [hv0, kids_zero]
      simp
  have hle : (closure t).sum (fun v => (kids v).card)
      ≤ ((closure t).filter (fun v => H v ≠ 0)).card := by
    have hstep : ((closure t).filter (fun v => H v ≠ 0)).card
        = (closure t).sum (fun v => if H v ≠ 0 then 1 else 0) := by
      rw [Finset.card_filter]
    rw [hstep]
    exact Finset.sum_le_sum hpoint
  have hc := card_pos_rank t
  have hge := edge_ge_card_sub_one t
  omega

/-- **Sharpness of the pair bound**: under sparsity the cross-level pair count attains its upper bound. -/
public theorem card_crossPairs_eq_of_sparse (t : ℕ)
    (hsp : ∀ v ∈ closure t, (kids v).card ≤ 1) :
    (((closure t).product (closure t)).filter
        (fun p => H p.2 < H p.1 ∧ p.2 ∉ kids p.1)).card
      = (closure t).sum (fun a => ((closure t).filter (fun b => H b < H a)).card)
        - ((closure t).card - 1) := by
  have h1 := card_crossPairs_add_edges t
  have h2 := edge_eq_card_sub_one_of_sparse t hsp
  omega


/-- **The edge bound is attained exactly by the sparse trees.** -/
public theorem edge_eq_card_sub_one_iff (t : ℕ) :
    (closure t).sum (fun v => (kids v).card) = (closure t).card - 1
      ↔ ∀ v ∈ closure t, (kids v).card ≤ 1 := by
  classical
  constructor
  · intro hE
    by_contra hbad
    push_neg at hbad
    obtain ⟨v₀, hv₀, hv₂⟩ := hbad
    have hpt : ∀ v ∈ closure t,
        (if H v ≠ 0 then (1 : ℕ) else 0) + (if v = v₀ then (1 : ℕ) else 0) ≤ (kids v).card := by
      intro v _
      by_cases hv : v = v₀
      · subst hv
        have hne : kids v ≠ ∅ := by
          intro he
          rw [he] at hv₂
          simp at hv₂
        have h : H v ≠ 0 := fun hz => hne (kids_eq_empty_iff.mpr (height_eq_zero_iff.mp hz))
        rw [if_pos h]
        simp only [eq_self_iff_true, if_true]
        omega
      · rw [if_neg hv]
        by_cases h : H v ≠ 0
        · rw [if_pos h]
          have hne : kids v ≠ ∅ := fun he => h (height_eq_zero_iff.mpr (kids_eq_empty_iff.mp he))
          have hpos : 0 < (kids v).card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          omega
        · rw [if_neg h]
          omega
    have hsum := Finset.sum_le_sum hpt
    have hsplit : (closure t).sum
          (fun v => (if H v ≠ 0 then (1 : ℕ) else 0) + (if v = v₀ then (1 : ℕ) else 0))
        = (closure t).card - 1 + 1 := by
      rw [Finset.sum_add_distrib]
      have h1 : (closure t).sum (fun v => if H v ≠ 0 then (1 : ℕ) else 0)
          = ((closure t).filter (fun v => H v ≠ 0)).card := (Finset.card_filter _ _).symm
      have h2 : (closure t).sum (fun v => if v = v₀ then (1 : ℕ) else 0)
          = ((closure t).filter (fun v => v = v₀)).card := (Finset.card_filter _ _).symm
      have h3 : (closure t).filter (fun v => v = v₀) = {v₀} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hv₀, h⟩⟩
      rw [h1, h2, h3, Finset.card_singleton, card_pos_rank]
    rw [hsplit] at hsum
    omega
  · exact edge_eq_card_sub_one_of_sparse t

/-!
## Realisability: every `0/1` pattern is a membership pattern

`VON-C-000345`.  The `0/1` matrix `[r ∈ c]` on a pair of finite families is the *only* thing a membership matrix records, and the set structure
imposes no restriction on it: any pattern whatsoever is realised by honest tree data.  The proof is a spine plus markers — `sp` supplies
arbitrarily many distinct sets (rows), and each column takes the rows it must contain together with a private marker that makes the columns
distinct and pushes the column's value above its children.
-/

/-- The von Neumann spine `sp 0 = 0`, `sp (n+1) = 2 ^ sp n`.

Exposed (`@[expose]`) so that its two defining equations are usable from other `module` files: a `public def`'s body is
otherwise invisible to importers, which in a `module` file makes `simp [sp]` an error rather than a no-op (`VON-C-000327`). -/
@[expose] public def sp : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ sp n

public theorem sp_lt (n : ℕ) : sp n < sp (n + 1) := by
  simp only [sp]
  exact Nat.lt_two_pow_self

public theorem sp_strictMono : StrictMono sp := strictMono_nat_of_lt_succ sp_lt

public theorem sp_injective : Function.Injective sp := sp_strictMono.injective

/-- **Every `0/1` matrix is a membership matrix.**  For any `k` and any pattern `A` there are `k` distinct row sets and `k` distinct column sets
inside one tree with `f i ∈ kids (g j) ↔ A i j`.  Hence the maximum `|det|` over `k × k` minors of a closure's membership matrix is the classical
maximal determinant of `0/1` matrices of order `k`. -/
public theorem exists_minor_realisation (k : ℕ) (A : Fin k → Fin k → Bool) :
    ∃ (f g : Fin k → ℕ), Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ∈ kids (g j) ↔ A i j = true) := by
  set f : Fin k → ℕ := fun i => sp (i.val + 1) with hf
  set m : Fin k → ℕ := fun j => sp (k + 1 + j.val) with hm
  set g : Fin k → ℕ := fun j => code ((Finset.univ.filter fun i => A i j = true).image f ∪ {m j}) with hg
  have hfinj : Function.Injective f := by
    intro i j h
    have h' : i.val + 1 = j.val + 1 := sp_injective h
    exact Fin.ext (by omega)
  have hminj : Function.Injective m := by
    intro i j h
    have h' : k + 1 + i.val = k + 1 + j.val := sp_injective h
    exact Fin.ext (by omega)
  have key : ∀ j, kids (g j) = (Finset.univ.filter fun i => A i j = true).image f ∪ {m j} := by
    intro j
    rw [hg]
    exact kids_code _
  refine ⟨f, g, hfinj, ?_, ?_⟩
  · intro i j h
    have hk : kids (g i) = kids (g j) := by rw [h]
    have hm_in : m i ∈ kids (g i) := by
      rw [key i]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    rw [hk] at hm_in
    rw [key j] at hm_in
    rcases Finset.mem_union.1 hm_in with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨i', _, hi'⟩
      exfalso
      have hii : sp (i'.val + 1) = sp (k + 1 + i.val) := by simpa [hf, hm] using hi'
      have : i'.val + 1 = k + 1 + i.val := sp_injective hii
      omega
    · simp only [Finset.mem_singleton] at h2
      exact hminj h2
  · intro i j
    rw [key j]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨i', hi', he⟩ | h)
      · obtain rfl : i' = i := hfinj he
        exact hi'
      · exfalso
        have : i.val + 1 = k + 1 + j.val := sp_injective h
        omega
    · intro hA
      exact Or.inl ⟨i, hA, rfl⟩

/-- **A lower bound on representation cost**: `k` distinct nodes inside a closure force the closure to have at least `k` nodes.  So no `k × k`
membership pattern can be realised on fewer than `k` nodes (`VON-C-000347`). -/
public theorem card_le_card_closure {t k : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (h : ∀ i, f i ∈ closure t) : k ≤ (closure t).card := by
  have hsub : (Finset.univ.image f) ⊆ closure t := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
    exact h i
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  calc k = (Finset.univ.image f).card := hcard.symm
    _ ≤ (closure t).card := Finset.card_le_card hsub

/-!
## The cost of the chain rows

`VON-C-000352`: the `k`-chain `sp 0 = 0`, `sp (n+1) = 2 ^ sp n` occupies exactly `k` nodes, because each chain node has exactly one child.
This is the row half of the representation-cost bracket `k ≤ m(A) ≤ 2k + 1`; the lower bound is `card_le_card_closure`.
-/


/-- `2 ^ m` codes the singleton `{m}`. -/
public theorem kids_two_pow (m : ℕ) : kids (2 ^ m) = {m} := by
  have h : 2 ^ m = code {m} := by simp [code]
  rw [h, kids_code]

/-- The only child of `sp (n+1)` is `sp n`. -/
public theorem kids_sp_succ (n : ℕ) : kids (sp (n + 1)) = {sp n} := by
  simp only [sp]
  exact kids_two_pow _

/-- Membership in the closure of the next chain node. -/
public theorem mem_closure_sp_succ {c n : ℕ} : c ∈ closure (sp (n + 1)) ↔ c = sp (n + 1) ∨ c ∈ closure (sp n) := by
  rw [mem_closure_iff, mem_closure_iff]
  constructor
  · intro h
    cases h with
    | self => exact Or.inl rfl
    | kid hc hsub =>
      right
      rw [kids_sp_succ] at hc
      rw [Finset.mem_singleton] at hc
      exact hc ▸ hsub
  · rintro (rfl | h)
    · exact Subtree.self _
    · exact subtree_kid (by rw [kids_sp_succ]; exact Finset.mem_singleton_self _) h

/-- The chain node `sp (n+1)` is not in the closure of `sp n`. -/
public theorem sp_succ_not_mem_closure (n : ℕ) : sp (n + 1) ∉ closure (sp n) := by
  intro h
  have hle : sp (n + 1) ≤ sp n := subtree_le (mem_closure_iff.mp h)
  have := sp_lt n
  omega

/-- **The `k`-chain costs exactly `k` nodes**: `closure (sp n)` has `n + 1` elements. -/
public theorem card_closure_sp (n : ℕ) : (closure (sp n)).card = n + 1 := by
  induction n with
  | zero =>
    have hz : closure (0 : ℕ) = {0} := by
      ext c
      rw [mem_closure_iff, Finset.mem_singleton]
      constructor
      · intro hs
        have := subtree_le hs
        omega
      · intro hc
        rw [hc]
        exact Subtree.self 0
    show (closure (sp 0)).card = 1
    rw [sp, hz, Finset.card_singleton]
  | succ n ih =>
    have hsplit : closure (sp (n + 1)) = insert (sp (n + 1)) (closure (sp n)) := by
      ext c
      rw [mem_closure_sp_succ, Finset.mem_insert]
    rw [hsplit, Finset.card_insert_of_notMem (sp_succ_not_mem_closure n), ih]

/-!
## The cost ceiling

`VON-C-000352`: every `k × k` pattern is realisable inside a closure of at most `2k + 1` nodes — `k` chain rows (`rowsOf`, the `k`-chain of
`sp`), `k` columns (`colsOf`, each coding the rows it must contain), and the root code that contains them.  With `card_le_card_closure`
(floor `k`) this brackets the representation cost of a pattern.
-/


/-- The row family: the `k`-chain. -/
public def rowsOf (k : ℕ) : Fin k → ℕ := fun i => sp i.val

/-- The column family: each column codes the set of rows it must contain. -/
public def colsOf (k : ℕ) (A : Fin k → Fin k → Bool) : Fin k → ℕ :=
  fun j => code ((Finset.univ.filter fun i => A i j = true).image (rowsOf k))

/-- The nodes used: the rows and the columns. -/
public def nodeSet (k : ℕ) (A : Fin k → Fin k → Bool) : Finset ℕ :=
  Finset.univ.image (rowsOf k) ∪ Finset.univ.image (colsOf k A)

public theorem rowsOf_injective (k : ℕ) : Function.Injective (rowsOf k) := by
  intro i j h
  exact Fin.ext (sp_injective h)

public theorem kids_colsOf (k : ℕ) (A : Fin k → Fin k → Bool) (j : Fin k) :
    kids (colsOf k A j) = (Finset.univ.filter fun i => A i j = true).image (rowsOf k) :=
  kids_code _

/-- A chain row's children are rows (its predecessor, or nothing at the bottom). -/
public theorem kids_rowsOf_subset (k : ℕ) (i : Fin k) :
    kids (rowsOf k i) ⊆ Finset.univ.image (rowsOf k) := by
  intro c hc
  rw [Finset.mem_image]
  obtain ⟨iv, hiv⟩ := i
  cases iv with
  | zero =>
    have h0 : rowsOf k ⟨0, hiv⟩ = 0 := rfl
    rw [h0, kids_zero] at hc
    simp at hc
  | succ iv' =>
    have hsp : rowsOf k ⟨iv' + 1, hiv⟩ = sp (iv' + 1) := rfl
    rw [hsp, kids_sp_succ, Finset.mem_singleton] at hc
    exact ⟨⟨iv', by omega⟩, Finset.mem_univ _, by rw [hc]; rfl⟩

/-- Every node's children are nodes. -/
public theorem kids_nodeSet_subset (k : ℕ) (A : Fin k → Fin k → Bool) {x : ℕ} (hx : x ∈ nodeSet k A) :
    kids x ⊆ nodeSet k A := by
  intro c hc
  refine Finset.mem_union_left _ ?_
  rcases Finset.mem_union.1 (show x ∈ Finset.univ.image (rowsOf k) ∪ Finset.univ.image (colsOf k A) from hx) with hin | hin
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hin
    exact kids_rowsOf_subset k i hc
  · obtain ⟨j, -, hji⟩ := Finset.mem_image.1 hin
    rw [← hji] at hc
    obtain ⟨i, -, hci⟩ := Finset.mem_image.1 (kids_colsOf k A j ▸ hc)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hci⟩

/-- If everything in `S` has its children in `S`, then `t ∈ S` puts the whole `t`-subtree inside `S`. -/
public theorem subtree_mem_of_closed {S : Finset ℕ} (hS : ∀ x ∈ S, kids x ⊆ S) :
    ∀ {c t : ℕ}, Subtree c t → t ∈ S → c ∈ S := by
  intro c t h
  induction h with
  | self => intro ht; exact ht
  | kid hc _ ih => intro ht; exact ih (hS _ ht hc)

/-- **Every `k × k` pattern is realised inside a closure of at most `2k + 1` nodes.** -/
public theorem exists_minor_realisation_cost (k : ℕ) (A : Fin k → Fin k → Bool) :
    ∃ (t : ℕ) (f g : Fin k → ℕ), Function.Injective f ∧
      (∀ i j, f i ∈ kids (g j) ↔ A i j = true) ∧ (closure t).card ≤ 2 * k + 1 := by
  classical
  have hfinj : Function.Injective (rowsOf k) := rowsOf_injective k
  refine ⟨code (nodeSet k A), rowsOf k, colsOf k A, hfinj, ?_, ?_⟩
  · intro i j
    rw [kids_colsOf]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', hi', he⟩
      have hii : i' = i := hfinj he
      rw [hii] at hi'
      exact hi'
    · intro h
      exact ⟨i, h, rfl⟩
  · have hclosed : ∀ x ∈ insert (code (nodeSet k A)) (nodeSet k A),
        kids x ⊆ insert (code (nodeSet k A)) (nodeSet k A) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [kids_code]
        exact Finset.subset_insert _ _
      · exact fun c hc => Finset.mem_insert_of_mem (kids_nodeSet_subset k A hx hc)
    have hcard : (nodeSet k A).card ≤ 2 * k := by
      have h1 : (Finset.univ.image (rowsOf k)).card = k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have h2 : (Finset.univ.image (colsOf k A)).card ≤ k := by
        calc (Finset.univ.image (colsOf k A)).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by rw [Finset.card_univ, Fintype.card_fin]
      calc (nodeSet k A).card
          ≤ (Finset.univ.image (rowsOf k)).card + (Finset.univ.image (colsOf k A)).card :=
            Finset.card_union_le _ _
        _ ≤ k + k := by omega
        _ = 2 * k := by ring
    have hsub : closure (code (nodeSet k A)) ⊆ insert (code (nodeSet k A)) (nodeSet k A) := by
      intro c hc
      exact subtree_mem_of_closed hclosed (mem_closure_iff.mp hc) (Finset.mem_insert_self _ _)
    calc (closure (code (nodeSet k A))).card ≤ (insert (code (nodeSet k A)) (nodeSet k A)).card :=
          Finset.card_le_card hsub
      _ ≤ (nodeSet k A).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 * k + 1 := by omega

/-- **`k` distinct rows in a `k`-node closure fill it.**  A realisation on the minimum number of nodes has no spare room: the closure is exactly the
range of the row family.  This is the crux of `VON-C-000354` — it forces every column to *be* a row, and then `kid_lt` gives a strict ranking along
every nonzero entry, so the pattern is strictly triangular and hence singular. -/
public theorem closure_eq_range_of_card {t k : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (hmem : ∀ i, f i ∈ closure t) (hcard : (closure t).card = k) :
    closure t = Finset.univ.image f := by
  have hsub : Finset.univ.image f ⊆ closure t := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
    exact hmem i
  have himg : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [himg, hcard])).symm

/-- On a minimal realisation every column is one of the rows. -/
public theorem exists_row_of_card {t k : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (hmem : ∀ i, f i ∈ closure t) (hcard : (closure t).card = k) {x : ℕ} (hx : x ∈ closure t) :
    ∃ i, f i = x := by
  rw [closure_eq_range_of_card f hinj hmem hcard] at hx
  rcases Finset.mem_image.1 hx with ⟨i, -, hi⟩
  exact ⟨i, hi⟩

end Von
