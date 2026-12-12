# VON-R-007 — propagating the chain characterization

**Iteration 40. Deliverables: `Von.ssubset_iff_lt_of_chain`, and the answer propagated through `VON-P-002` and
three register entries.**

## The sharpened statement

The characterization answered last iteration was

    numeric order reflects inclusion  ⟺  the family is a `⊆`-chain.

That is a statement about the *weak* order.  The strict form is stronger and is what "order embedding" means:

    Von.ssubset_iff_lt_of_chain :  on a chain,  Dec m ⊂ Dec n  ↔  m < n

so on any `⊆`-chain the Ackermann code is an **order embedding** `(F, ⊂) ↪ (ℕ, <)`, not merely an
order-preserving map that happens to reflect `⊆`.  This is the form in which the chain result should be quoted.

## A mechanization trap worth naming

`⊂` on `Set` is `⊆ ∧ ¬ ⊇`, **not** `⊆ ∧ ≠`.  I wrote the `→` direction assuming the second, so
`hsub.2 rfl : False` was rejected — the component is `¬ (Dec n ⊆ Dec m)`, and the contradiction comes from
`subset_refl` after rewriting, not from `rfl`.  For a `Finset`/`Set` the two readings coincide on decidable
types, which is exactly why the mistake is easy: the *reason* the second component is what it is (a proper
subset is one that is not a superset) is definitional for `Set` but not for arbitrary relations.

## Propagation

* `VON-P-002` — a new §4.1 gives the general characterization with its two-line proof, states that the ordinal
  hypothesis was "sufficient and far from necessary", and the abstract now says the numeric order is meaningful
  on chains and nowhere wider.  §9 item 2 is corrected in place.
* `VON-C-000019` — amendment: an instance of the general result, not the boundary.  The theorem stands.
* `VON-C-000020` — amendment: a single set is always a chain, so its content is about the quantification over
  `T`, not about reflection.  The theorem stands; the interpretation changes.
* Appendix table updated; the gate's citation check confirms every new citation is audited.

The amendments are left visible rather than rewritten, per the register's discipline: three records that were
*correct as mathematics* needed their *role* corrected, and that is worth more to a reader than three clean
records with no history.

## Where this leaves the register

Zero open conjectures.  Three open tasks, all bounded mechanical follow-ups.  That is the state §7 describes as
"a signal that research planning is required", and the next iteration should be a frontier-discovery one — the
candidates are in `VON-I-002` (order theory), and the chain result suggests a concrete one: what do the
`⊆`-chains *look like* inside a level `V_r`?  Length, maximal elements, and whether the code order on a maximal
chain has a closed form.
