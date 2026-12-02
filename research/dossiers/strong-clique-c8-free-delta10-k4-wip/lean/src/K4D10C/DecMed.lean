import K4D10C.Check43
open K4D10C
-- median gen43 vector: C7_16_334, F = [[0, 1], [2, 3]], m = [6, 8, 8, 8]; 1070 search nodes in gen43.py (native, Neon review pending)
theorem decMedian : check43 7 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 5)] [(0, 1), (2, 3)] [6, 8, 8, 8] = false := by
  decide +kernel
