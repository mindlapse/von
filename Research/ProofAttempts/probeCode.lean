/- Probe: confirmed that `code ∅ = 0` and `kids 0 = ∅` are NOT provable by `rfl` or `simp [code]` outside `InternedTree.lean` — a `public
def` in a module file hides its body.  Resolved by exporting `Von.code_empty`, `Von.kids_zero` from the defining module (`VON-C-000327`). -/
