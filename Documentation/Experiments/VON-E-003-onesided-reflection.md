# VON-E-003 — one-sided reflection: which `S` satisfy `S ⊆ T ↔ A S ≤ A T` for *every* `T`?

**Question** (`VON-C-000020`): `VON-C-000019` proves the reflection for *pairs* of ordinals — a symmetric
hypothesis.  Which sets pass the test against every `T`, with no hypothesis on `T`?
**Runner:** `lake exe von-enumerate` (section VON-E-003).  Deterministic, exhaustive.

## Part 1 — the bounded enumeration, and why its answer is a trap

Over all codes `< 256`, `∀ T, (S ⊆ T ↔ A S ≤ A T)` appeared to hold for **9** codes:

```
0, 128, 192, 224, 240, 248, 252, 254, 255
```

Only `0 = ∅` is genuine.  The other eight are artifacts of the bound: their counterexample is
`T = {S}`, whose code is `2 ^ (A S) ≥ 2 ^ 128`, which lies **outside** the enumerated range.  A bounded
search cannot refute a universal statement when the witness it would need is outside the bound, so the
implication is vacuously satisfied inside it.  Note the shape of the artifact: every spurious entry is
near the top of the range, which is the tell.

Disagreement counts for small `n`, which are informative rather than vacuous:

```
  0       0      (the only reflective code)
  1     127
  2     126
  3     189
  7     217
 11     213
 23     217
```

## Part 2 — the theorem's own witness, tested directly

Part 1 is not evidence about the mathematics; it is evidence about the bound.  The theorem
(`Von.reflects_iff_eq_empty`) says the answer is exactly `{∅}`, with witness `T = {S}`.  Testing that
witness directly is decisive:

```
     n   A({S}) = 2^n   inclusion?   numeric?   disagree?
     0              1         true       true       false
     1              2        false       true        true
     2              4        false       true        true
     3              8        false       true        true
    ...                                                                  
    15          32768        false       true        true
```

Inclusion fails, the numeric comparison holds, for every nonempty `S` — as the proof says, since
`S ⊆ {S}` would force `S ∈ S`.

## Conclusion

`S` reflects the code order against every `T` **iff** `S = ∅` (`Von.reflects_iff_eq_empty`).  So the
reflection is a property of a *subfamily*, not of an individual set: the symmetric ordinal hypothesis of
`VON-C-000019` is not a convenience but is doing the work.

## Methodological finding, worth more than the counts

A bounded enumeration makes universal statements *vacuously true* when the required witnesses lie above
the bound.  When a search reports that only extremal elements satisfy a property, check whether the
property's natural witness is out of range before theorizing about the extremal elements.  This is the
second experiment in the project where the interesting output was a limitation of the experiment rather
than a fact about the objects (`VON-E-002` found its boundary by refutation; this one found a false
positive).

## Reproduction

    lake build VonResearch
    lake exe von-enumerate      # section VON-E-003
