import K4D10C.Check43b
open K4D10C
-- C7_15_305, F = [[0, 3], [1, 3], [2, 3]], m = [7, 7, 8, 10]; 792 gen43 nodes (native, Neon review pending)
theorem dec : check43 7 [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] [(0, 3), (1, 3), (2, 3)] [7, 7, 8, 10] = false := by
  decide +kernel
