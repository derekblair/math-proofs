import K4D10C.P1
open K4D10C
theorem p2a : ((ptab 6 cq0).map fun r => (r.map fun l => l.count true).sum).sum = 156 := by decide +kernel
theorem p2b : ((upTab F0 m0).map fun r => (r.map fun l => l.sum).sum).sum = 1206 := by decide +kernel
