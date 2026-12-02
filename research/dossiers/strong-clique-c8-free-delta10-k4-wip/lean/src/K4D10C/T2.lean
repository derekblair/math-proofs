import K4D10C.Check43
open K4D10C
theorem t2 : getN3 (upTab [(0,1),(2,3)] [6,8,8,8]) 0 1 6 = 0 ∨ True := by
  decide +kernel
theorem t3 : ((ptab 7 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 5)]).map fun r => r.map fun l => l.count true).length = 7 := by
  decide +kernel
theorem t4 : check43 3 [(0,1),(1,2)] [] [1,1,1,1] = true := by
  decide +kernel
