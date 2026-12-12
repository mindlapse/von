# VON-R-008 — the order theory paper (`VON-P-006`)

**Iteration 43. Deliverable: `Papers/VON-P-006-order-theory.md`.**

## What was consolidated

Five results that existed only as library modules and register entries: the closure-operator laws for `tc`
(`VON-C-000045`), the chain characterization (`VON-C-000046`), the level height bound (`VON-C-000047`), the
subset/bitwise order facts from `VON-P-002` §4, and the demotions of `VON-C-000019`/`000016`/`000018` from
characterizations to instances.

## Why a new paper rather than extending an old one

`VON-P-002` is about arithmetic, `VON-P-005` about the canonical graph's width.  The order-theoretic content is
neither: it is about the *poset* the sets form, and about which of its properties the code preserves.  §15 of the
mission allows a paper when the mathematics warrants it; five results and two corrections of earlier records
warrant it.

## The two corrections the paper records prominently

1. **The ordinal hypothesis is not the characterization.** `VON-C-000019` claimed reflection on "ordinals and
   nothing wider"; chains of non-ordinals reflect too.  The paper states the general iff and lists the older
   results as instances.
2. **`tc` monotonicity is false as usually stated.**  `x ⊆ y → tc x ⊆ tc y` fails, and the failing point is the
   same root exception that the unit laws and the width bound turn on.

## The two methodological rules extracted

* **Before proposing candidate characterizations, ask what the existing structure already forces.**
  `VON-C-000046` was registered OPEN with three candidate dividing lines; none was needed, because "injective
  and monotone into a total order" has a one-line answer.
* **Before reaching for `Classical.choice`, look for the subtype that already carries its proof.**
  `VON-C-000047`'s recorded obstruction was wrong; `Finset.attach` dissolves it.

Both are cases where the *recorded* difficulty was not the real difficulty, which is why the paper keeps them
rather than presenting a clean narrative.

## Gate observation

The paper cites 20+ declarations; the citation check passed first time, which is the first iteration where that
has happened — the habit of auditing declarations as they land has caught up with the writing.

**One limitation found by hand, not by the gate:** §7 referred to "the bijection `ackermannViaDec`", a name that
does not exist (it is `Von.ackermannEquiv`).  The gate's regex only matches names carrying the `Von.` prefix, so
a bare misspelling in prose slips through.  Recorded as a known gap in the check rather than silently fixed: the
citation check is a spell-checker for declarations, not for prose.
