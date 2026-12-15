# Instruments

Every script in `Scripts/` answers one question, and this file is the place to look before writing another one. It exists because in one
stretch the same theorem was re-derived from scratch and a duplicate of `statement-duplicates.py` was written — twice the same failure, both
times because the existing instrument was not findable. **Before adding a script, read this list.**

| instrument | the question it answers | run by the gate? |
|---|---|---|
| `Scripts/gate.py` | do all the checks hold? | it *is* the gate |
| `Scripts/AxiomAudit.lean` | does every cited declaration depend only on `propext`, `Classical.choice`, `Quot.sound`? | yes |
| `Scripts/gate-selftest.py` | can the gate's own checks fail? Pins the *parsing* of the paper-citation check (`cited_names`, `audited_names`, `citation_gap`) at module level, with one assertion per defect it would catch — including the `Von\.(\w+)` truncation that made that check vacuous for namespaced declarations until `VON-C-000424`. Runs in milliseconds, no Lean, no build. | **yes**, first |
| `Scripts/attempt-manifest.py` | **What in `Research/ProofAttempts/` is safe to delete?** Reports, per file, its declaration names and whether each is already in the declaration index: fully promoted (deletable), unpromoted (needs a decision), or comment-only evidence. Deletes nothing — "stale" and "unpromoted" look identical from outside and deleting on that guess destroys the only copy of an unfinished proof. Writes a sibling `.json`. | **yes** |
| `Scripts/TheoremIndex.py` | where is a declaration, and what exactly does it state (multi-line safe)? `find`/`dupes`/`build` | yes (build + exact-duplicate check) |
| `Scripts/statement-duplicates.py` | are two declarations duplicates — exactly, or *near*-duplicates by token similarity? | yes (`0` exact groups and `0 strong` required) |
| `Scripts/gate-vacuity-audit.py` | **does each gate check still fail on a defect of the kind it exists to catch?** Three consecutive iterations found checks that were green and wrong — `-000521` (a false description no check saw), `-000522` (the axiom audit reporting "clean for 1243" while 45 theorems went unaudited), `-000523` (`expose-audit` reporting zero findings through a live `@[expose]` need). The pattern is not badly written checks: **a green check is evidence about the state it was run on, and nothing tested whether a check could still fail.** This applies a minimal defect to each cheap check — a `sorry`, a research import, a reverted `autoImplicit`, a nonexistent citation, an openness claim about a proved declaration, a dangling `§F`, an undocumented script, a deleted audit line, a duplicated statement — runs that check alone, and records whether it failed.**9 of 9 catch their own defect.** The first run scored 7/9, and both misses were defects in the *mutations*, not the checks: a differently-bound theorem is not a duplicate statement, and one anchor named a declaration the paper never cites. That is the useful outcome — it distinguishes "the check is vacuous" from "the mutation was not a defect", which a prose answer to §F301's question could not. Restoration is verified by SHA-256, and `Documentation/theorem-index.tsv` is snapshotted because `check_theorem_index` rewrites it. **Not a gate check**: it mutates the working tree, and a gate that can corrupt the tree on interruption is worse than one that cannot. Run it deliberately. `--only NAME` audits one check. | **no** |
| `Scripts/statement-audit.py` | **does a record's prose assert more than the statement of the declaration it names actually delivers?** `VON-C-000521` retracted a sentence that had spread into three records, five frontier sections and a paper: `ladder_peak_at_top_all` proves `0 < peakStep w n`, a statement about consecutive rungs *of a prefix*, and every prose mention read it as "the peak is at the top of the share". The theorem was true and the sentence was false, and no other instrument sees the class — `open-claims-audit.py` looks for openness words, `theorem-index` for existence, the axiom audit for dependencies, none of them compares a sentence to a statement. Three rules, all heuristic: a positional name (`*_peak_*`, `*_top_*`, `*_max*`) whose conclusion compares no two indices (**high precision — one finding in 168 name-in-sentence occurrences, and it is the `-000521` defect**); biconditional wording against a statement with no `↔`; universal wording against a statement with no `∀`. The last two were FAILs until they produced four false positives on real prose, at which point they were **demoted rather than the prose edited** — a check that pressures prose into unnatural shapes to pass is worse than none. Findings gate by **ratchet, not threshold**: `--record-baseline` stores the counts and a later run fails only if they rise, and `--rebuild` refreshes statements without touching the baseline. Also fixed a defect in its own first version: attributing a whole record's prose to every name in it, and auditing `def`s as if they were propositions, produced 1085 findings from 584 declarations. Statements come from one `#check` sweep cached against the theorem index's hash. `--self-test` exercises all three rules on five known cases. | **yes** |
| `Scripts/open-claims-audit.py` | does prose call something open that the library already proves, or cite a name that does not resolve? | yes |
| `Scripts/claim-coverage-audit.py` | **the dual of the above, and it exists because that one had three escapes in a single direction.** `open-claims-audit.py` resolves *declarations* named in prose; `RESEARCH_FRONTIER.md`'s toolset tables describe lemmas by their **formula** (`Σ_a mShape(λ∖a) i b = (n−i−b)·mShape λ i b`, not `mShape_sum_erase`), so a row saying "general open" has nothing to resolve against and passes silently. Three drifts resulted: `VON-C-000596` (a record called `esymmSub_fourth_eq` open after it was proved), `-000618` (the §F352 table said four lemmas need `m_μ` after `mShape` landed), `-000633` (**the same table said lemma 2 "proved at `i=0`" and lemma 3 "open" when both were proved in general *and over a ring*, and lemma 5 "needs its own definition" when it is expressible**). Enforces one narrow invariant: an openness claim in the frontier must name a `VON-C` record, so one step refutes or confirms it. It deliberately does **not** judge whether the claim is true — a check guessing at formula-to-record correspondence would be noisier than the defect. **Negative-controlled against the three historical rows**: all three are flagged, the two corrected rows pass. Scoped to the frontier only: papers legitimately pose open questions with no record, and §15's citation obligations are already covered above. Bare `needs` is excluded from the openness vocabulary — it is used for hypotheses far more often, and including it flooded the first draft. | **yes** |
| `Scripts/expose-audit.py` | **is a `public def` unfolded from a module other than the one defining it, without `@[expose]`?** In the `module` system such a body is opaque elsewhere, so `unfold`/`rw [f]`/`simp [f]`/`decide` work where `f` is defined and fail everywhere else — with errors that surface far from the cause. Five builds were lost to this (`VON-C-000485`, `-000496`, `-000499`), every one of them while proving in an attempt file, so attempt files are scanned as users. Uses in `Von/` are findings; uses in `Research/ProofAttempts/` are informational, because the attempt archive is not built. Deliberately does **not** flag a name used as a *term* inside a bracket (`rw [lemma (s := closure t)]`) — the first version did, and a noisy instrument is worse than none. **Its blind spot was proved real** in `VON-C-000501`: a `public def`'s own `rfl`-stated equation lemmas failed *in the defining file*, so `@[expose]` is required for any `public def` that an `rfl` lemma mentions, and that is invisible to a text scan. `--self-test` builds a temporary tree with one true positive and two negatives, so a clean repository is evidence rather than an untested zero. | **yes** |
| `Scripts/experiments-audit.py` | does an experiment script run, deterministically, and emit valid, reproducible JSON? (checks stdout **and** the artefact: bytes identical across two runs, and no serialised object such as a function repr with a memory address) (`Research/Experiments/manual/` is outside the glob and never audited) | **yes, in bounded batches**: only scripts whose source hash is uncached, `--max 2` per gate run, cache in `Documentation/experiments-audit-cache.json`, and it prints how many remain |
| `Scripts/build-website.py` | is the explainer site (`Website/`) up to date, link-clean, and does every `Von.<name>` it cites exist in the declaration index? `--check` verifies without writing | yes |
| `Scripts/census.py` | **how large is the output, in units formatting cannot inflate?** Three numbers: Lean lines of code (blank *and* comment-only lines excluded), proved declarations (`theorem`/`lemma`, with `def`-class declarations reported separately so data is never counted as proof), and papers (`Papers/VON-P-*.md`, cross-checked against the rows of `Papers/Index.md`). Lean block comments **nest** and the doc-comment forms share their delimiters, so it walks each file as a character state machine tracking comment depth and string literals — a line-oriented `grep -v '^\s*--'` undercounts and a non-nesting strip leaves comment counted as code. The theorem count is **reconciled against `Documentation/theorem-index.tsv`** rather than asserted: the index excludes `private`, so the excess is reported as the private count instead of a number nobody can check. `--self-test` pins the stripper on nine cases (nested comment, `--` inside a string, `theorem` named inside a comment, indented attributed declaration); `--all` widens to `Research/` and `Scripts/`, `--by-file` gives the largest files. | no — on demand |

## Which instrument answers which question

- **"Does this theorem already exist?"** → `TheoremIndex.py find NAME`, then `statement-duplicates.py` if the name is unknown. Never a bare `grep`:
  a signature may span lines, and a content-plus-keyword filter can discard both halves of one (`RankTower.card_le_tower_of_rank_le` was lost that way).
- **"Is this claim stale?"** → `open-claims-audit.py`.
- **"Is this proof's axiom base clean?"** → `AxiomAudit.lean` (and the gate's axiom check).
- **"Can this experiment be reproduced?"** → `experiments-audit.py` (the gate drains the backlog 2 scripts per run; `--full` audits everything, `--only NAME` one script). **Convention it enforces: every experiment writes a sibling `.json` artefact** — three of mine did not and were caught by it. Since `VON-C-000372` it also fails an artefact whose bytes change between two runs or which embeds a serialised object (a `<function … at 0x…>` repr stands in for data and is different every run — that is how `von-e-197`'s artefact was found to carry no data at all).

## Validation rule

## The instruments check, and its control

`check_instruments_documented` fails when a file in `Scripts/` is absent from this list. Tested by planting `Scripts/_probe_tool.py` and
confirming the gate printed `FAIL Scripts/ files not described in ...` while every other check stayed green; removing it restored the pass.

## Validation rule

An instrument must be shown to *fire* before its silence is believed. `check_theorem_index` was tested with a planted duplicate
(`Von/_GateProbe.lean`) that made the gate fail on cue; `TheoremIndex find` is validated against `card_le_tower_of_rank_le`, a theorem known to
exist. A search that has never returned a match, or a check that has never failed, proves nothing.

`statement-duplicates.py` reports **two** kinds of defect, and they fail differently. `WARN`/`FAIL` compare token sets
(Jaccard); `EXACT` compares signatures — the statement with its own name erased, single-letter binders alpha-renamed by
first occurrence, cut at a bracket-depth-0 terminator — over `theorem`/`lemma` only. The `EXACT` check exists because
the similarity check provably could not see exact duplicates: a declaration's own name appears in its own statement, so
two identical statements with different names score about `0.71`, below `WARN`. Found six real duplicate groups behind a
"0 strong" report (`VON-C-000480`). For a `def` the type is not the statement, so `EXACT` ignores them: seven different
`def f (x : ℤ) : ℕ` are not duplicates. Statements longer than 200 lines are excluded as incomplete rather than
truncated — truncation is what made three different nilpotency theorems compare equal. Known gaps: `where`-terminated
statements, `section` bodies and `instance` definitions are not indexed.

## Two Lean rules this repository has paid for

Both are cheap to state and expensive to rediscover. They live here because `AGENTS.md` is write-protected.

**`@[expose]` on any `public def` that a later proof unfolds.** In the `module` system a `public def` body is opaque
outside its defining module, so `unfold f`, `rw [f]`, `simp [f]` and `decide`/`rfl` on `f` work where `f` is defined and
fail everywhere else — with errors that surface far from the cause. **Seven occurrences** so far: `LevelFamily.chainCount`
and `levelLadder` (`VON-C-000485`), `refW`/`refW14` (`-000496`), `topMargin`/`peakStep` (`-000499`), `esymmComp2`
(`-000501`, where even the def's own `rfl`-stated equation lemmas failed **in the defining file**) and `recipPair`
(`-000502`). `Scripts/expose-audit.py` checks the cross-module syntactic case; the `rfl` case is invisible to a text scan,
so the rule is: if any lemma states `f … = … := rfl`, then `f` needs `@[expose]`.

**An index that must reduce keeps its numeral in the second argument.** `Nat.add` recurses on its *second* argument, so
`k + 2` reduces and `2 + k` does not, and **they are not definitionally equal** — verified directly:

    example (k : Nat) : k + 1 + 1 = k + 2 := by rfl    -- succeeds
    example (k : Nat) : 2 + k = k + 1 + 1 := by rfl    -- fails
    example (k : Nat) : k + 2 = 2 + k := by rfl        -- fails

`ring` and `ring_nf` treat the two forms as distinct atoms and `rw` cannot fire on either, so a goal containing both is
unprovable by algebra. This cost ten attempts in `VON-C-000501` before being diagnosed in `-000502`. Two consequences:
restrict unfolding with `conv_rhs => rw [...]` rather than a bare `rw`, since a bare `rw` also rewrites the term the
induction hypothesis just produced; and state a final nonzero fact in the index form the goal actually carries
(`(w (2 + k) : ℚ) ≠ 0`, not `w (k + 2)`).
