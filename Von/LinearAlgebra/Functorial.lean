module

public import Mathlib.Tactic
public import Von.LinearAlgebra.MembershipMatrix

set_option autoImplicit false

/-!
# Functoriality of the membership invariants

`VON-C-000063` related the membership matrices of two sets through a rooted isomorphism of their closures;
this module composes that with the invariant computations of `VON-C-000061` to show the invariants are carried by
the map rather than merely coinciding:

* `Von.card_tc_eq_of_iso` — isomorphic closures have the same width (`Fintype.card_congr`);
* `Von.charpoly_eq_of_iso` — and the same characteristic polynomial (`Matrix.charpoly_reindex`), which is
  `X ^ width` by `VON-C-000061`.

`VON-E-017` shows the hypothesis is strong: over all 65 536 sets below rank 5 the canonical membership graph
determines the set, so isomorphic graphs force equal sets (Mostowski).  The invariants therefore transfer, but the
*arrow* is nearly an identity — recorded in `VON-C-000065`, and the reason the interesting morphisms are weaker
than isomorphisms.
-/

open ZFSet Classical
universe u

namespace Von

/-- **Width is functorial**: isomorphic transitive closures have equal cardinality. -/
public theorem card_tc_eq_of_iso {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y)
    (e : tcVerts x hx ≃ tcVerts y hy) :
    Fintype.card (tcVerts x hx) = Fintype.card (tcVerts y hy) :=
  Fintype.card_congr e

/-- **The characteristic polynomial is functorial**: isomorphic membership graphs have equal `charpoly`, hence
equal width by `charpoly = X ^ width`. -/
public theorem charpoly_eq_of_iso {x y : ZFSet.{u}} (hx : ZFSet.HF x) (hy : ZFSet.HF y)
    (K : Type u) [Field K] (e : tcVerts x hx ≃ tcVerts y hy)
    (he : ∀ u v : tcVerts x hx, tcGraph x hx u v ↔ tcGraph y hy (e u) (e v)) :
    Matrix.charpoly (memMatrixTC y hy K) = Matrix.charpoly (memMatrixTC x hx K) := by
  rw [memMatrixTC_reindex hx hy K e he, Matrix.charpoly_reindex]

end Von
