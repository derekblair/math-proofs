import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 11 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 11. -/
def silentConfig11 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig11_nz : NeZero silentConfig11.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig11_unknowns : silentConfig11.unknownList =
    [((0 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (13 : Fin silentConfig11.n)), ((0 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (13 : Fin silentConfig11.n)), ((1 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (13 : Fin silentConfig11.n)), ((2 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((3 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((4 : Fin silentConfig11.n), (13 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((5 : Fin silentConfig11.n), (13 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((6 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((7 : Fin silentConfig11.n), (13 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((8 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((9 : Fin silentConfig11.n), (13 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (11 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (12 : Fin silentConfig11.n)), ((10 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((11 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((12 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (4 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (5 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (7 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (9 : Fin silentConfig11.n)), ((13 : Fin silentConfig11.n), (14 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (0 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (1 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (2 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (3 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (6 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (8 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (10 : Fin silentConfig11.n)), ((14 : Fin silentConfig11.n), (13 : Fin silentConfig11.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 11. -/
def silentTree11_leaf0 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 11), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 4),
    (.pos (.cap 5), 4), (.pos (.cap 6), 4), (.pos (.cap 14), 2),
    (.pos (.paircap 7 9), 2), (.pos (.paircap 7 10), 2), (.pos (.paircap 7 11), 2),
    (.pos (.paircap 7 13), 2), (.pos (.paircap 8 9), 2), (.pos (.paircap 8 11), 2),
    (.pos (.paircap 8 12), 2), (.pos (.paircap 9 12), 2), (.pos (.paircap 9 13), 2),
    (.pos (.paircap 10 11), 2), (.pos (.paircap 10 12), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3]), 2),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 14]), 2), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 2), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12, 14]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3), (.pos (.contact 0 3), 3),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.contact 0 6), 1),
    (.pos (.hit 0 7), 5), (.pos (.hit 0 8), 5), (.pos (.hit 0 9), 5),
    (.pos (.hit 0 10), 5), (.pos (.hit 0 14), 5), (.pos (.hit 0 11), 5),
    (.pos (.hit 0 13), 5), (.pos (.hit 0 12), 5)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 11. -/
def silentTree11_leaf1 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 3), (.pos (.cap 0), 21), (.pos (.cap 1), 3),
    (.pos (.cap 2), 4), (.pos (.cap 3), 7), (.pos (.cap 4), 5),
    (.pos (.cap 5), 8), (.pos (.cap 6), 5), (.pos (.cap 7), 1),
    (.pos (.cap 10), 1), (.pos (.cap 11), 2), (.pos (.cap 13), 2),
    (.pos (.cap 14), 3), (.pos (.paircap 7 9), 2), (.pos (.paircap 7 10), 1),
    (.pos (.paircap 8 9), 3), (.pos (.paircap 8 11), 1), (.pos (.paircap 8 12), 3),
    (.pos (.paircap 9 12), 4), (.pos (.paircap 9 13), 1), (.pos (.paircap 10 12), 2),
    (.pos (.paircap 10 14), 1), (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {3, 4} [0, 4, 5, 14]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 2), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 13]), 2), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 14]), 3),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 13]), 3),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 3), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 14]), 1),
    (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 11, 12, 14]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 14]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 7), (.pos (.contact 0 2), 9), (.pos (.contact 0 4), 6),
    (.pos (.contact 0 6), 8), (.pos (.pair 2 5 (none : Option (Fin 15))), 2), (.pos (.sees 0 4 [5, 7, 12, 14]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1),
    (.pos (.sees 5 5 [6, 8, 10, 13]), 3), (.pos (.sees 6 4 [5, 7, 12, 14]), 1), (.pos (.sees 14 2 [3, 11, 12, 13]), 1),
    (.pos (.hit 0 7), 10), (.pos (.hit 0 8), 13), (.pos (.hit 0 9), 12),
    (.pos (.hit 0 10), 13), (.pos (.hit 0 14), 10), (.pos (.hit 0 11), 11),
    (.pos (.hit 0 13), 11), (.pos (.silent 0 12 [0, 3, 5, 12]), 10)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 11. -/
def silentTree11_leaf2 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 6), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 3), (.pos (.cap 8), 1),
    (.pos (.cap 10), 1), (.pos (.paircap 7 9), 1), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 7 13), 1), (.pos (.paircap 9 12), 1), (.pos (.paircap 9 13), 1),
    (.pos (.paircap 13 14), 1), (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {2, 4} [0, 3, 5, 12]), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 14]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3), (.pos (.contact 0 4), 2),
    (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1),
    (.pos (.sees 0 4 [5, 7, 12, 14]), 2), (.pos (.sees 6 3 [4, 9, 11, 14]), 1), (.pos (.sees 6 4 [5, 7, 12, 14]), 1),
    (.pos (.hit 0 7), 2), (.pos (.hit 0 8), 3), (.pos (.hit 0 9), 4),
    (.pos (.hit 0 10), 3), (.pos (.hit 0 14), 2), (.pos (.hit 0 11), 3),
    (.pos (.silent 0 13 [0, 3, 6, 13]), 3)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 11. -/
def silentTree11_leaf3 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 3), (.pos (.cap 0), 21), (.pos (.cap 1), 4),
    (.pos (.cap 2), 3), (.pos (.cap 3), 7), (.pos (.cap 4), 8),
    (.pos (.cap 5), 5), (.pos (.cap 6), 5), (.pos (.cap 8), 1),
    (.pos (.cap 9), 1), (.pos (.cap 12), 2), (.pos (.cap 13), 2),
    (.pos (.cap 14), 3), (.pos (.paircap 7 9), 2), (.pos (.paircap 7 10), 3),
    (.pos (.paircap 7 11), 4), (.pos (.paircap 7 13), 1), (.pos (.paircap 8 9), 1),
    (.pos (.paircap 8 11), 2), (.pos (.paircap 8 14), 1), (.pos (.paircap 10 11), 3),
    (.pos (.paircap 10 12), 1), (.pos (.floor {1, 3} [0, 2, 4, 9]), 1), (.pos (.floor {3, 4} [0, 4, 5, 14]), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 12]), 2), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 13]), 3), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 14]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 12]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 13]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14]), 3),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 3), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 14]), 1),
    (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 7, 11, 12, 14]), 1), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 8, 14]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 9), (.pos (.contact 0 2), 7), (.pos (.contact 0 5), 6),
    (.pos (.contact 0 6), 8), (.pos (.pair 1 4 (none : Option (Fin 15))), 2), (.pos (.sees 0 3 [4, 9, 11, 14]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 9, 10]), 2), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 4 5 [6, 8, 10, 13]), 3), (.pos (.sees 6 3 [4, 9, 11, 14]), 1), (.pos (.sees 14 2 [3, 11, 12, 13]), 1),
    (.pos (.hit 0 7), 12), (.pos (.hit 0 8), 13), (.pos (.hit 0 9), 10),
    (.pos (.hit 0 10), 13), (.pos (.hit 0 14), 10), (.pos (.silent 0 11 [0, 3, 4, 11]), 10),
    (.pos (.hit 0 12), 11), (.pos (.hit 0 13), 11)
  ]

/-- The rows and integer multipliers of leaf 4 of configuration 11. -/
def silentTree11_leaf4 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1),
    (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.sees 3 4 [5, 7, 12, 14]), 1), (.pos (.hit 0 7), 1),
    (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 1), (.pos (.hit 0 10), 1),
    (.pos (.hit 0 14), 1), (.pos (.silent 0 11 [0, 3, 4, 11]), 1), (.pos (.hit 0 12), 1),
    (.pos (.silent 0 13 [0, 3, 6, 13]), 1)
  ]

/-- The rows and integer multipliers of leaf 5 of configuration 11. -/
def silentTree11_leaf5 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.pair 3 6 (some 13 : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.hit 0 7), 1),
    (.pos (.hit 0 9), 1), (.pos (.hit 0 14), 1), (.pos (.silent 0 11 [0, 3, 4, 11]), 1),
    (.pos (.silent 0 12 [0, 3, 5, 12]), 1)
  ]

/-- The rows and integer multipliers of leaf 6 of configuration 11. -/
def silentTree11_leaf6 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12, 14]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.sees 0 2 [3, 11, 12, 13]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 9, 10]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1), (.pos (.hit 0 7), 2),
    (.pos (.hit 0 8), 2), (.pos (.hit 0 9), 2), (.pos (.hit 0 10), 2),
    (.pos (.silent 0 14 [0, 4, 5, 14]), 1)
  ]

/-- The rows and integer multipliers of leaf 7 of configuration 11. -/
def silentTree11_leaf7 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 14]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1),
    (.pos (.sees 0 3 [4, 9, 11, 14]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1), (.pos (.sees 6 3 [4, 9, 11, 14]), 1),
    (.pos (.hit 0 7), 1), (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 1),
    (.pos (.silent 0 10 [0, 2, 6, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 8 of configuration 11. -/
def silentTree11_leaf8 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 13), (.pos (.cap 0), 66), (.pos (.cap 1), 13),
    (.pos (.cap 2), 20), (.pos (.cap 3), 12), (.pos (.cap 4), 28),
    (.pos (.cap 5), 19), (.pos (.cap 6), 23), (.pos (.cap 7), 2),
    (.pos (.cap 8), 4), (.pos (.cap 9), 1), (.pos (.cap 10), 11),
    (.pos (.cap 11), 9), (.pos (.cap 13), 2), (.pos (.cap 14), 16),
    (.pos (.paircap 7 9), 10), (.pos (.paircap 7 11), 2), (.pos (.paircap 7 13), 9),
    (.pos (.paircap 8 9), 8), (.pos (.paircap 8 12), 9), (.pos (.paircap 8 14), 2),
    (.pos (.paircap 9 12), 12), (.pos (.paircap 9 13), 10), (.pos (.paircap 10 12), 2),
    (.pos (.floor {3, 4} [0, 4, 5, 14]), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 11),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 9), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 13]), 2), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 14]), 7),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 13]), 9), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 10),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12, 14]), 10), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 3), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 3),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 14]), 1), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 8, 14]), 9), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 5),
    (.pos (.contact 0 1), 25), (.pos (.contact 0 2), 6), (.pos (.contact 0 3), 11),
    (.pos (.contact 0 6), 2), (.pos (.pair 1 2 (none : Option (Fin 15))), 7), (.pos (.pair 1 4 (none : Option (Fin 15))), 2),
    (.pos (.pair 2 3 (none : Option (Fin 15))), 10), (.pos (.sees 0 2 [3, 11, 12, 13]), 13), (.pos (.sees 0 4 [5, 7, 12, 14]), 22),
    (.pos (.sees 0 5 [6, 8, 10, 13]), 20), (.pos (.sees 2 4 [5, 7, 12, 14]), 7), (.pos (.sees 3 0 [1, 7, 8]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 5 [6, 8, 10, 13]), 9), (.pos (.sees 5 1 [2, 9, 10]), 7),
    (.pos (.sees 6 3 [4, 9, 11, 14]), 11), (.pos (.sees 11 1 [2, 9, 10]), 7), (.pos (.sees 14 1 [2, 9, 10]), 14),
    (.pos (.hit 0 7), 14), (.pos (.hit 0 8), 14), (.pos (.silent 0 9 [0, 2, 4, 9]), 35),
    (.pos (.hit 0 10), 14), (.pos (.hit 0 11), 22)
  ]

/-- The rows and integer multipliers of leaf 9 of configuration 11. -/
def silentTree11_leaf9 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.contact 0 1), 1),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 4 [5, 7, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 1),
    (.pos (.sees 4 4 [5, 7, 12, 14]), 1), (.pos (.sees 4 5 [6, 8, 10, 13]), 1), (.pos (.silent 0 9 [0, 2, 4, 9]), 1),
    (.pos (.silent 0 11 [0, 3, 4, 11]), 1)
  ]

/-- The rows and integer multipliers of leaf 10 of configuration 11. -/
def silentTree11_leaf10 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 2), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 5), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1),
    (.pos (.sees 2 0 [1, 7, 8]), 1), (.pos (.sees 2 2 [3, 11, 12, 13]), 1), (.pos (.hit 0 7), 1),
    (.pos (.hit 0 8), 1), (.pos (.silent 0 9 [0, 2, 4, 9]), 1), (.pos (.silent 0 10 [0, 2, 6, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 11 of configuration 11. -/
def silentTree11_leaf11 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 14]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1),
    (.pos (.sees 0 4 [5, 7, 12, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 6 4 [5, 7, 12, 14]), 1),
    (.pos (.hit 0 7), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1), (.pos (.hit 0 9), 1),
    (.pos (.hit 0 10), 1)
  ]

/-- The rows and integer multipliers of leaf 12 of configuration 11. -/
def silentTree11_leaf12 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 6), 2), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1), (.pos (.pair 3 6 (some 13 : Option (Fin 15))), 1),
    (.pos (.pair 4 6 (none : Option (Fin 15))), 1), (.pos (.pair 5 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1),
    (.pos (.sees 0 3 [4, 9, 11, 14]), 1), (.pos (.sees 0 4 [5, 7, 12, 14]), 1), (.pos (.sees 6 2 [3, 11, 12, 13]), 1),
    (.pos (.sees 6 3 [4, 9, 11, 14]), 1), (.pos (.sees 6 4 [5, 7, 12, 14]), 1), (.pos (.hit 0 7), 1),
    (.pos (.silent 0 8 [0, 1, 6, 8]), 2), (.pos (.hit 0 9), 1), (.pos (.silent 0 10 [0, 2, 6, 10]), 2)
  ]

/-- The rows and integer multipliers of leaf 13 of configuration 11. -/
def silentTree11_leaf13 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 5), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 1), (.pos (.cap 4), 2),
    (.pos (.cap 5), 1), (.pos (.cap 6), 2), (.pos (.cap 10), 1),
    (.pos (.cap 11), 1), (.pos (.cap 13), 1), (.pos (.cap 14), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 8 9), 1), (.pos (.paircap 8 12), 1),
    (.pos (.paircap 9 12), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 14]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 13]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1),
    (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 2), (.pos (.sees 0 3 [4, 9, 11, 14]), 1),
    (.pos (.sees 0 4 [5, 7, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 1), (.pos (.sees 4 5 [6, 8, 10, 13]), 1),
    (.pos (.sees 6 3 [4, 9, 11, 14]), 1), (.pos (.sees 11 1 [2, 9, 10]), 1), (.pos (.sees 14 1 [2, 9, 10]), 1),
    (.pos (.hit 0 7), 2), (.pos (.silent 0 8 [0, 1, 6, 8]), 2), (.pos (.silent 0 9 [0, 2, 4, 9]), 2)
  ]

/-- The rows and integer multipliers of leaf 14 of configuration 11. -/
def silentTree11_leaf14 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 13), (.pos (.cap 0), 66), (.pos (.cap 1), 20),
    (.pos (.cap 2), 13), (.pos (.cap 3), 12), (.pos (.cap 4), 19),
    (.pos (.cap 5), 28), (.pos (.cap 6), 23), (.pos (.cap 7), 1),
    (.pos (.cap 8), 11), (.pos (.cap 9), 2), (.pos (.cap 10), 4),
    (.pos (.cap 12), 9), (.pos (.cap 13), 2), (.pos (.cap 14), 16),
    (.pos (.paircap 7 9), 10), (.pos (.paircap 7 10), 8), (.pos (.paircap 7 11), 12),
    (.pos (.paircap 7 13), 10), (.pos (.paircap 8 11), 2), (.pos (.paircap 9 12), 2),
    (.pos (.paircap 9 13), 9), (.pos (.paircap 10 11), 9), (.pos (.paircap 10 14), 2),
    (.pos (.floor {3, 4} [0, 4, 5, 14]), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 11),
    (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 13]), 9), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 10), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 12]), 9),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 13]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14]), 7), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12, 14]), 10), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 3), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 3),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 14]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 14]), 9), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 5),
    (.pos (.contact 0 1), 6), (.pos (.contact 0 2), 25), (.pos (.contact 0 3), 11),
    (.pos (.contact 0 6), 2), (.pos (.pair 1 2 (none : Option (Fin 15))), 7), (.pos (.pair 1 3 (none : Option (Fin 15))), 10),
    (.pos (.pair 2 5 (none : Option (Fin 15))), 2), (.pos (.sees 0 2 [3, 11, 12, 13]), 13), (.pos (.sees 0 3 [4, 9, 11, 14]), 22),
    (.pos (.sees 0 5 [6, 8, 10, 13]), 20), (.pos (.sees 1 3 [4, 9, 11, 14]), 7), (.pos (.sees 3 1 [2, 9, 10]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 7), (.pos (.sees 5 1 [2, 9, 10]), 1), (.pos (.sees 5 5 [6, 8, 10, 13]), 9),
    (.pos (.sees 6 4 [5, 7, 12, 14]), 11), (.pos (.sees 12 0 [1, 7, 8]), 7), (.pos (.sees 14 0 [1, 7, 8]), 14),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 35), (.pos (.hit 0 12), 22), (.pos (.hit 0 8), 14),
    (.pos (.hit 0 9), 14), (.pos (.hit 0 10), 14)
  ]

/-- The rows and integer multipliers of leaf 15 of configuration 11. -/
def silentTree11_leaf15 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 5), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 1), (.pos (.cap 4), 1),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 8), 1),
    (.pos (.cap 12), 1), (.pos (.cap 13), 1), (.pos (.cap 14), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 7 10), 1), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 10 11), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14]), 1), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1), (.pos (.sees 0 3 [4, 9, 11, 14]), 2),
    (.pos (.sees 0 4 [5, 7, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 1), (.pos (.sees 5 5 [6, 8, 10, 13]), 1),
    (.pos (.sees 6 4 [5, 7, 12, 14]), 1), (.pos (.sees 12 0 [1, 7, 8]), 1), (.pos (.sees 14 0 [1, 7, 8]), 1),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 2), (.pos (.hit 0 12), 1), (.pos (.hit 0 8), 2),
    (.pos (.hit 0 9), 1), (.pos (.silent 0 10 [0, 2, 6, 10]), 2)
  ]

/-- The rows and integer multipliers of leaf 16 of configuration 11. -/
def silentTree11_leaf16 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 6), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 1), (.pos (.cap 4), 3),
    (.pos (.cap 5), 3), (.pos (.cap 6), 2), (.pos (.cap 8), 1),
    (.pos (.cap 10), 1), (.pos (.cap 14), 1), (.pos (.paircap 3 14), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 7 11), 1), (.pos (.paircap 7 13), 1),
    (.pos (.paircap 9 12), 1), (.pos (.paircap 9 13), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12, 14]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 13]), 1),
    (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 8, 14]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 14]), 1), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1),
    (.pos (.pair 4 5 (some 14 : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 11, 12, 13]), 1), (.pos (.sees 0 3 [4, 9, 11, 14]), 1),
    (.pos (.sees 0 4 [5, 7, 12, 14]), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 2), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 4 5 [6, 8, 10, 13]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1), (.pos (.sees 5 5 [6, 8, 10, 13]), 1),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 2), (.pos (.hit 0 8), 2), (.pos (.silent 0 9 [0, 2, 4, 9]), 2)
  ]

/-- The rows and integer multipliers of leaf 17 of configuration 11. -/
def silentTree11_leaf17 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 9, 11, 14]), 1),
    (.pos (.sees 1 1 [2, 9, 10]), 1), (.pos (.sees 1 2 [3, 11, 12, 13]), 1), (.pos (.silent 0 7 [0, 1, 5, 7]), 1),
    (.pos (.hit 0 12), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1)
  ]

/-- The rows and integer multipliers of leaf 18 of configuration 11. -/
def silentTree11_leaf18 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.contact 0 2), 1),
    (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 3 [4, 9, 11, 14]), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 1),
    (.pos (.sees 5 3 [4, 9, 11, 14]), 1), (.pos (.sees 5 5 [6, 8, 10, 13]), 1), (.pos (.silent 0 7 [0, 1, 5, 7]), 1),
    (.pos (.silent 0 12 [0, 3, 5, 12]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig11_plain : silentConfig11.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig11_inj : Function.Injective silentConfig11.lab := by
  decide +kernel

end Erdos151
