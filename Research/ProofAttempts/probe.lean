import Von.LinearAlgebra.MatrixEdgeCount
open Von
#check @Von.tcVerts
#check @Von.memMatrixTC_apply
#check @ZFSet.rank_lt_of_mem
example {x : ZFSet} (h : ZFSet.HF x) : Nonempty (tcVerts x h) := ⟨⟨x, by sorry⟩⟩
