import Mathlib
#check @WithBot.some
#check @WithBot.coe
#check (show (some (3:Nat) : WithBot Nat) = ((3:Nat) : WithBot Nat) from rfl)