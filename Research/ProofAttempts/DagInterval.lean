import Von

/-!
The interned-DAG layer on `ReflTransGen` (VON-C-000294's redesign), and the point of the redesign: a unit-step height
function on a child relation is an instance of the discrete intermediate value theorem already in the library.

This composes two strands of the same stretch: `Von.exists_reflTransGen_eq_of_le_le` was proved for abstract walks
before the DAG layer existed; the layer's correct formulation is a walk predicate, so the theorem applies verbatim.
-/

namespace Von

/-- A children map on labels; a label IS a value (interned representative), which is what `PSet`/`ZFSet` could not both be. -/
def Dag := ℕ → Finset ℕ

/-- The child relation of a DAG. -/
def Dag.step (d : Dag) : ℕ → ℕ → Prop := fun a b => b ∈ d a

/-- Everything reachable from a root, as a walk predicate — the form in which closure is a one-line induction. -/
def Dag.Reach (d : Dag) (r x : ℕ) : Prop := Relation.ReflTransGen (d.step) r x

theorem Dag.reach_refl (d : Dag) (r : ℕ) : d.Reach r r := Relation.ReflTransGen.refl

theorem Dag.reach_step {d : Dag} {a b x : ℕ} (hab : b ∈ d a) (hbx : d.Reach b x) : d.Reach a x :=
  Relation.ReflTransGen.head hab hbx

/-- **Heights along a unit-step DAG form an interval.**  If `h` moves by at most one along child edges, then every value
between the height of a root and the height of anything reachable from it is attained somewhere reachable. -/
public theorem dag_height_attained (d : Dag) (h : ℕ → ℕ)
    (hstep : ∀ a b, b ∈ d a → h a ≤ h b + 1 ∧ h b ≤ h a + 1)
    {r x n : ℕ} (hx : d.Reach r x) (h1 : h r ≤ n) (h2 : n ≤ h x) :
    ∃ y, d.Reach r y ∧ h y = n :=
  exists_reflTransGen_eq_of_le_le d.step h hstep hx h1 h2

/-- And in the union form: the reachable heights are order-convex. -/
public theorem dag_heights_ordConnected (d : Dag) (h : ℕ → ℕ)
    (hstep : ∀ a b, b ∈ d a → h a ≤ h b + 1 ∧ h b ≤ h a + 1) (r : ℕ) :
    Set.OrdConnected (h '' {x : ℕ | d.Reach r x}) :=
  ordConnected_image_reflTransGen d.step h hstep r

end Von
