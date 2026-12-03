import K4D10C.Check43b
open K4D10C
-- C6_13_5, F = [[1, 2], [1, 3], [2, 3]], m = [7, 9, 9, 9]; 718 gen43 nodes (native, Neon review pending)
theorem dec : check43 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)] [(1, 2), (1, 3), (2, 3)] [7, 9, 9, 9] = false := by
  decide +kernel
