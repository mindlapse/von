/-
Copyright (c) 2026 Von contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: neumann
-/
import Research.Experiments.Ackermann

/-!
# Executable experiment runner

Prints the tables recorded in `Documentation/Experiments/VON-E-001-ackermann.md`.  Run with

    lake exe von-enumerate

The output is deterministic; the tables quoted in the research notes are transcribed from it.
-/

namespace Von.Experiment

/-- Render the decoding of `n` as a set of natural numbers.  `Nat.bitIndices` is sorted, so the
display is canonical. -/
def renderCode (n : ℕ) : String :=
  "{" ++ String.intercalate ", " (n.bitIndices.map toString) ++ "}"

/-! ## VON-E-002 — does the code order reflect inclusion on transitive sets?

Faithful to the *recursive* decoding, because `dec` is injective: for codes `j`, `n`,

* `dec j ∈ dec n  ↔  n.testBit j`,
* `dec n ⊆ dec m  ↔  n &&& m = n`,
* `dec n` is transitive  ↔  `∀ i, n.testBit i → ∀ j, i.testBit j → n.testBit j`.

So the whole question is decidable bit arithmetic, and the enumeration below is exhaustive over codes
`< 2 ^ 8 = 256`. -/

/-- `dec j ∈ dec n`, computed on codes. -/
def memCode (j n : ℕ) : Bool := n.testBit j

/-- `dec n` as a set is transitive: elements of elements are elements. -/
def transitiveCode (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun i => !(n.testBit i) || (List.range (i + 1)).all fun j => !(i.testBit j) || n.testBit j

/-- `dec n ⊆ dec m` as bitwise containment. -/
def subsetCode (n m : ℕ) : Bool := (n &&& m) == n

def vonE002 (N : ℕ) : IO Unit := do
  let ts := (List.range N).filter transitiveCode
  let pairs := ts.product ts
  let agreeNumerics := pairs.filter fun (n, m) => (n ≤ m) == subsetCode n m
  let badNumeric := pairs.filter fun (n, m) => (n ≤ m) != subsetCode n m
  IO.println s!"VON-E-002  code order vs inclusion, exhaustive over codes < {N}"
  IO.println s!"  transitive codes found            {ts.length}"
  IO.println s!"  ordered pairs of transitive codes {pairs.length}"
  IO.println s!"  pairs where (n <= m) == subset    {agreeNumerics.length}"
  IO.println s!"  disagreements                     {badNumeric.length}"
  IO.println s!"  first disagreements (n, m)        {badNumeric.take 5}"
  IO.println ""
  IO.println "  transitive codes < 64, with codes:"
  for n in ts.filter (· < 64) do
    IO.println s!"    {toString n |>.leftpad 4}   {renderCode n}"


/-! ## VON-E-003 — which sets have `A S ≤ A T ↔ S ⊆ T` against *every* `T`?

`VON-C-000019` proves the reflection when *both* arguments are ordinals.  That is a symmetric hypothesis
on the pair.  This experiment asks the sharper, one-sided question: for which `S` does

    ∀ T,  (S ⊆ T  ↔  A S ≤ A T)

hold?  Equivalently, for which codes `n` is `n &&& m == n` equivalent to `n ≤ m` for every `m`.  If the
answer is a family larger than the ordinals, it yields a structural characterization; if it is much
smaller, it shows the symmetric hypothesis of `VON-C-000019` is doing real work. -/

/-- Number of `m < N` on which the numeric comparison disagrees with inclusion, for this `n`. -/
def disagreements (n N : ℕ) : ℕ :=
  ((List.range N).filter fun m => (n &&& m == n) != (n ≤ m)).length

def vonE003 (N : ℕ) : IO Unit := do
  let reflective := (List.range N).filter fun n => disagreements n N == 0
  IO.println s!"VON-E-003  sets whose code order agrees with inclusion against every T  (N = {N})"
  IO.println s!"  codes with zero disagreements      {reflective.length}"
  IO.println s!"  they are                           {reflective}"
  IO.println ""
  IO.println "  disagreement counts for small n (n, #m disagreeing):"
  for n in [0, 1, 2, 3, 5, 7, 11, 15, 23] do
    IO.println s!"    {toString n |>.leftpad 3}   {toString (disagreements n N) |>.leftpad 5}"
  IO.println ""
  IO.println "  the theorem's own witness T = {S}, i.e. m = 2^n, tested directly:"
  IO.println "     n   A({S}) = 2^n   inclusion?   numeric?   disagree?"
  for n in List.range 16 do
    let m := 2 ^ n
    let incl := subsetCode n m
    let num := decide (n ≤ m)
    IO.println s!"  {toString n |>.leftpad 4}   {toString m |>.leftpad 12}   {toString incl |>.leftpad 10}   {toString num |>.leftpad 8}   {toString (incl != num) |>.leftpad 9}"

def main : IO Unit := do
  IO.println "VON-E-001  Ackermann decoding of natural numbers"
  IO.println "    n   dec n                     |dec n|   re-encoded"
  for n in List.range 24 do
    let d := dec n
    IO.println s!"  {toString n |>.leftpad 3}   {renderCode n |>.leftpad 22}  {toString d.card |>.leftpad 6}   {toString (enc n.bitIndices) |>.leftpad 10}"
  IO.println ""
  IO.println "VON-E-002  Ackermann codes of von Neumann numerals"
  IO.println "    n   vn n     |dec (vn n)|   dec (vn n)"
  for n in [0, 1, 2, 3, 4] do
    let v := vn n
    IO.println s!"  {toString n |>.leftpad 3}   {toString v |>.leftpad 6}   {toString (dec v).card |>.leftpad 10}    {renderCode v}"
  IO.println ""
  IO.println "VON-E-003  Distinct decodings of n < 2^8 (expected 256 = 2^8)"
  IO.println s!"  {(Finset.range 256).image dec |>.card}"
  IO.println ""
  vonE002 256
  IO.println ""
  vonE003 256


end Von.Experiment

def main : IO Unit := Von.Experiment.main