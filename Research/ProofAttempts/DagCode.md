# DagCode — promoted

The interned tree layer that lived in `Research/ProofAttempts/DagCode.lean` is now the **public module**
`Von/GraphTheory/InternedTree.lean` (30 audited declarations, zero `sorry`).

Why it was promoted: it is general-purpose mathematics with no exploratory residue — an encoding (`code`/`kids`), a total
operation (`rebuildCode`), a height theory, an exact law (`height_rebuildCode_eq`) and a profile theorem. Nothing in it is a
claim about a measured population, so it belongs in the library rather than the workspace.

The `.lean` file here was removed so that the same declarations do not exist twice. The record of *how* it was built — the
four failed definitions, the `WithBot` detour, and the `-000306` resolution — is in the conjecture register
(`VON-C-000296` … `-000306`), which is where the process knowledge belongs.
