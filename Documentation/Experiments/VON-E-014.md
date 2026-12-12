# VON-E-014 — the rank profile does not characterise transitivity

**Script:** `Research/Experiments/von-e-014.py` (deterministic, exhaustive over rank < 5)
**Output:** `Research/Experiments/von-e-014.json`
**Refutes:** `VON-C-000058`

## Question

Transitive ⇒ member-ranks form an initial segment (proved, `Von.exists_mem_rank_eq_of_transitive`). Is the converse
true?

## Answer

No — 8 160 counterexamples among 65 536 sets of rank below 5 (12%). Smallest: code `27` = `{∅, {∅}, {∅,{∅}}, {{{∅}}}}`, rank 4, member-ranks `{0, 1, 2, 3}`, non-transitive — the
member `{{{∅}}}` contains `{{∅}}`, which is not in the set.

## Why

Rank measures height. Transitivity constrains shape (`x ⊆ P x`). A set can achieve any height using elements that
are not remotely subsets of it. The two conditions are about different things, and the initial-segment property is
merely *implied* by transitivity.

## The useful contrast

`|tc x| = |x| + 1` **is** equivalent to transitivity (`VON-C-000051`) — exact, no counterexamples in the same
population. So the closure detects transitivity and the rank profile does not. Which invariant you carry determines
which structural facts are visible; this is the programme's cleanest single illustration of that claim.

## Method note

One script, no Lean, one iteration. "Is this necessary condition also sufficient?" is answerable by counting for the
price of a script, and the count either kills the conjecture or measures how much proof work remains.