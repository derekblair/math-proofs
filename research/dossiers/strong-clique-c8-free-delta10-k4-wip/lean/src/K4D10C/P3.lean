import K4D10C.P1
open K4D10C
theorem p3 : (let c := mkCtx 6 cq0 F0 m0; ((c.r1forb.map List.sum).sum, ((c.r2bad.map fun r => (r.map List.sum).sum).sum), c.h7.sum, (c.conf.map fun r => (r.map List.sum).sum).sum)) = (952968, 5796, 0, 5418) := by decide +kernel
