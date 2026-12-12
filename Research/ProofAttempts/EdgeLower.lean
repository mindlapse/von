/- **Promoted** to `Von/GraphTheory/InternedTree.lean` (`Von.edge_ge_card_sub_one` and, with the bound, `Von.card_crossPairs_le`).
See `VON-C-000327`.  It could not be proved from outside the module at first: `code` and `kids` are `public def`s whose bodies are not exposed
across the module boundary, so the value lemmas had to be added to `InternedTree.lean` itself. -/
