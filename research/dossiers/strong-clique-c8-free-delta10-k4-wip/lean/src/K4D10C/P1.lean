import K4D10C.Check43b
open K4D10C
def cq0 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
def F0 : List (Nat × Nat) := [(0, 3), (1, 2), (1, 3), (2, 3)]
def m0 : List Nat := [5, 9, 9, 10]
#eval ((ptab 6 cq0).map fun r => (r.map fun l => l.count true).sum).sum
#eval ((upTab F0 m0).map fun r => (r.map fun l => l.sum).sum).sum
#eval let c := mkCtx 6 cq0 F0 m0; ((c.r1forb.map List.sum).sum, ((c.r2bad.map fun r => (r.map List.sum).sum).sum), c.h7.sum, (c.conf.map fun r => (r.map List.sum).sum).sum)
#eval (orderQ (mkCtx 6 cq0 F0 m0))
