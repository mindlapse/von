import Von
#check @Von.locallyFiniteHeight
#check @Von.locallyFiniteHeight_eq_zero_iff
#check @Von.kids
#check @Von.kids_wf
open Von in #check fun (t : ℕ) => locallyFiniteHeight kids (kids_wf : WellFounded fun c t : ℕ => c ∈ kids t) t
