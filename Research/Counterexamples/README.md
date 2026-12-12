# Counterexamples

Counterexamples to conjectures and to the obvious weakenings of proved theorems. Each record names
the statement it refutes, the smallest instance found, and how the instance was checked (a Lean
term, or an exhaustive search with its bound).

Recorded so far (informal, pending formalization):

* **Extensionality is necessary for injectivity of the collapse.** On `{r, a, b}` with
  `a → r`, `b → r`, both `a` and `b` collapse to `∅`. Task: formalize as
  `¬ Extensional E` for that graph together with the failure of injectivity.
* **Irreflexivity alone does not give nilpotency.** The three-cycle has adjacency matrix `A` with
  `A ^ 3 = 1`.  *Formalized:* `Von.Counterexamples.cyc_irrefl`, `cyc_not_isTrans`,
  `cyc_pow_three_ne_zero` in `Research/Counterexamples/Examples.lean`.
* **Transitivity alone does not give nilpotency.** `r = ⊤` on a two-element type is transitive and
  `A ^ 2 ≠ 0`.  *Formalized:* `Von.Counterexamples.top2_isTrans`, `top2_not_irrefl`,
  `top2_pow_two_ne_zero` in the same file.
* **`MemChain x 0 ↔ 0 < rank x` is false** at `x = ∅`; the correct statement is `≤`.
* **The membership graph is not a strict order.** Membership is irreflexive and acyclic, but not
  transitive: `∅ ∈ {∅}` and `{∅} ∈ {{∅}}`, while `∅ ∉ {{∅}}`. This matters because a nilpotency
  theorem stated only for strict orders cannot be applied to the membership graph; the correct
  hypothesis is well-foundedness (acyclicity), which `Von.memGraph_wf` supplies. Discovered while
  writing the task for `VON-C-000005`, and the description was corrected rather than worked
  from.
* **`V_ω`-style transitivity does not transfer to individual sets.** A hereditarily finite set `x`
  has a transitive *witness* `V`, but `x` itself is not transitive in general, so results that hold
  "inside `V`" must be stated about `V`, not about `x`.