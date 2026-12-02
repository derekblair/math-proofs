import K4D10C.Check43
open K4D10C
-- max gen43 vector: K5+K3, F = [[1, 2], [1, 3], [2, 3]], m = [7, 9, 9, 9]; 20739 search nodes in gen43.py (native, Neon review pending)
theorem decMax : check43 8 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] [(1, 2), (1, 3), (2, 3)] [7, 9, 9, 9] = false := by
  decide +kernel
