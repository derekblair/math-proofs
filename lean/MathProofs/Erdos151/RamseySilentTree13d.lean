import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 13 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 13. -/
def silentConfig13 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {2, 3}, {2, 5}, {3, 4}, {4, 5}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig13_nz : NeZero silentConfig13.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig13_unknowns : silentConfig13.unknownList =
    [((0 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (11 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((0 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (11 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((1 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (11 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((2 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((3 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((4 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (11 : Fin silentConfig13.n)), ((5 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (11 : Fin silentConfig13.n)), ((6 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (11 : Fin silentConfig13.n)), ((7 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (11 : Fin silentConfig13.n)), ((8 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((9 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((10 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((11 : Fin silentConfig13.n), (14 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (5 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (7 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((12 : Fin silentConfig13.n), (13 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (6 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (8 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((13 : Fin silentConfig13.n), (12 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (0 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (1 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (2 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (3 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (4 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (9 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (10 : Fin silentConfig13.n)), ((14 : Fin silentConfig13.n), (11 : Fin silentConfig13.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 13. -/
def silentTree13_leaf0 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 11), (.pos (.cap 1), 3),
    (.pos (.cap 2), 3), (.pos (.cap 3), 3), (.pos (.cap 4), 3),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.paircap 7 9), 2),
    (.pos (.paircap 7 10), 2), (.pos (.paircap 7 11), 2), (.pos (.paircap 7 12), 2),
    (.pos (.paircap 8 9), 2), (.pos (.paircap 8 10), 2), (.pos (.paircap 8 11), 2),
    (.pos (.paircap 8 13), 2), (.pos (.paircap 9 13), 2), (.pos (.paircap 9 14), 2),
    (.pos (.paircap 10 12), 2), (.pos (.paircap 10 14), 2), (.pos (.paircap 11 14), 2),
    (.pos (.paircap 12 13), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 10]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8, 14]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 14]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 2),
    (.pos (.contact 0 4), 2), (.pos (.contact 0 5), 2), (.pos (.contact 0 6), 2),
    (.pos (.hit 0 7), 5), (.pos (.hit 0 8), 5), (.pos (.hit 0 9), 5),
    (.pos (.hit 0 10), 5), (.pos (.hit 0 11), 5), (.pos (.hit 0 12), 5),
    (.pos (.hit 0 13), 5), (.pos (.hit 0 14), 5)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 13. -/
def silentTree13_leaf1 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.cap 7), 1),
    (.pos (.cap 8), 1), (.pos (.cap 12), 1), (.pos (.cap 13), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 7 10), 1), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 8 9), 1), (.pos (.paircap 8 10), 1), (.pos (.paircap 8 11), 1),
    (.pos (.paircap 9 13), 1), (.pos (.paircap 9 14), 2), (.pos (.paircap 10 12), 1),
    (.pos (.paircap 10 14), 2), (.pos (.paircap 11 14), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 3), 3), (.pos (.contact 0 4), 3),
    (.pos (.hit 0 7), 5), (.pos (.hit 0 8), 5), (.pos (.hit 0 9), 5),
    (.pos (.hit 0 10), 5), (.pos (.hit 0 11), 5), (.pos (.hit 0 12), 5),
    (.pos (.hit 0 13), 5), (.pos (.silent 0 14 [0, 5, 6, 14]), 4)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 13. -/
def silentTree13_leaf2 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 3),
    (.pos (.cap 5), 3), (.pos (.cap 6), 2), (.pos (.cap 7), 1),
    (.pos (.cap 10), 1), (.pos (.cap 11), 1), (.pos (.cap 14), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 7 12), 1), (.pos (.paircap 8 9), 2),
    (.pos (.paircap 8 10), 1), (.pos (.paircap 8 11), 1), (.pos (.paircap 8 13), 2),
    (.pos (.paircap 9 13), 2), (.pos (.paircap 9 14), 1), (.pos (.paircap 10 12), 1),
    (.pos (.paircap 12 13), 2), (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 10]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8, 14]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 14]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 3), 3), (.pos (.sees 0 5 [6, 8, 12, 14]), 3), (.pos (.hit 0 7), 5),
    (.pos (.hit 0 8), 2), (.pos (.hit 0 9), 5), (.pos (.hit 0 10), 5),
    (.pos (.hit 0 11), 5), (.pos (.hit 0 12), 2), (.pos (.silent 0 13 [0, 4, 5, 13]), 4)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 13. -/
def silentTree13_leaf3 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 3), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.cap 6), 3), (.pos (.cap 8), 1),
    (.pos (.cap 9), 1), (.pos (.cap 11), 1), (.pos (.cap 14), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 7 10), 2), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 7 12), 2), (.pos (.paircap 8 10), 1), (.pos (.paircap 8 13), 1),
    (.pos (.paircap 9 13), 1), (.pos (.paircap 10 12), 2), (.pos (.paircap 10 14), 1),
    (.pos (.paircap 12 13), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8]), 1),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8, 14]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 14]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3),
    (.pos (.contact 0 4), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 2), (.pos (.sees 0 4 [5, 7, 13, 14]), 3),
    (.pos (.hit 0 7), 2), (.pos (.hit 0 8), 5), (.pos (.hit 0 9), 5),
    (.pos (.hit 0 10), 3), (.pos (.hit 0 11), 3), (.pos (.silent 0 12 [0, 3, 6, 12]), 4)
  ]

/-- The rows and integer multipliers of leaf 4 of configuration 13. -/
def silentTree13_leaf4 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 3), (.pos (.cap 4), 3),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 9), 1),
    (.pos (.cap 10), 1), (.pos (.cap 12), 1), (.pos (.cap 13), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 7 10), 1), (.pos (.paircap 7 11), 2),
    (.pos (.paircap 7 12), 1), (.pos (.paircap 8 9), 1), (.pos (.paircap 8 10), 1),
    (.pos (.paircap 8 11), 2), (.pos (.paircap 8 13), 1), (.pos (.paircap 9 14), 1),
    (.pos (.paircap 10 14), 1), (.pos (.paircap 11 14), 2), (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1),
    (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 10]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 5), 3), (.pos (.contact 0 6), 3),
    (.pos (.hit 0 7), 5), (.pos (.hit 0 8), 5), (.pos (.hit 0 9), 5),
    (.pos (.hit 0 10), 5), (.pos (.silent 0 11 [0, 3, 4, 11]), 4), (.pos (.hit 0 12), 5),
    (.pos (.hit 0 13), 5), (.pos (.hit 0 14), 5)
  ]

/-- The rows and integer multipliers of leaf 5 of configuration 13. -/
def silentTree13_leaf5 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 12), 1),
    (.pos (.cap 13), 1), (.pos (.paircap 7 9), 1), (.pos (.paircap 7 10), 1),
    (.pos (.paircap 7 11), 1), (.pos (.paircap 8 9), 1), (.pos (.paircap 8 10), 1),
    (.pos (.paircap 8 11), 1), (.pos (.paircap 9 14), 1), (.pos (.paircap 10 14), 1),
    (.pos (.paircap 11 14), 2), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 3),
    (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 7, 13, 14]), 1), (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.hit 0 7), 3),
    (.pos (.hit 0 8), 3), (.pos (.hit 0 9), 3), (.pos (.hit 0 10), 3),
    (.pos (.silent 0 11 [0, 3, 4, 11]), 2), (.pos (.hit 0 12), 2), (.pos (.hit 0 13), 2),
    (.pos (.silent 0 14 [0, 5, 6, 14]), 2)
  ]

/-- The rows and integer multipliers of leaf 6 of configuration 13. -/
def silentTree13_leaf6 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.pair 2 4 (some 10 : Option (Fin 15))), 1),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.sees 4 5 [6, 8, 12, 14]), 1), (.pos (.hit 0 7), 1),
    (.pos (.hit 0 9), 1), (.pos (.hit 0 10), 1), (.pos (.silent 0 11 [0, 3, 4, 11]), 1),
    (.pos (.silent 0 13 [0, 4, 5, 13]), 1)
  ]

/-- The rows and integer multipliers of leaf 7 of configuration 13. -/
def silentTree13_leaf7 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (some 9 : Option (Fin 15))), 1),
    (.pos (.sees 0 4 [5, 7, 13, 14]), 1), (.pos (.sees 3 4 [5, 7, 13, 14]), 1), (.pos (.hit 0 8), 1),
    (.pos (.hit 0 9), 1), (.pos (.hit 0 10), 1), (.pos (.silent 0 11 [0, 3, 4, 11]), 1),
    (.pos (.silent 0 12 [0, 3, 6, 12]), 1)
  ]

/-- The rows and integer multipliers of leaf 8 of configuration 13. -/
def silentTree13_leaf8 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.floor {0, 5} [0, 1, 6, 8]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1),
    (.pos (.sees 0 4 [5, 7, 13, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1),
    (.pos (.hit 0 7), 1), (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 1),
    (.pos (.silent 0 10 [0, 2, 4, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 9 of configuration 13. -/
def silentTree13_leaf9 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1),
    (.pos (.hit 0 7), 1), (.pos (.hit 0 8), 1), (.pos (.silent 0 9 [0, 2, 3, 9]), 1),
    (.pos (.hit 0 10), 1)
  ]

/-- The rows and integer multipliers of leaf 10 of configuration 13. -/
def silentTree13_leaf10 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 2), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 5), 2), (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.pair 2 5 (none : Option (Fin 15))), 1),
    (.pos (.pair 2 6 (none : Option (Fin 15))), 1), (.pos (.sees 0 5 [6, 8, 12, 14]), 2), (.pos (.sees 2 0 [1, 7, 8]), 1),
    (.pos (.sees 2 4 [5, 7, 13, 14]), 1), (.pos (.sees 2 5 [6, 8, 12, 14]), 1), (.pos (.sees 11 1 [2, 9, 10]), 2),
    (.pos (.hit 0 7), 2), (.pos (.silent 0 9 [0, 2, 3, 9]), 2), (.pos (.silent 0 10 [0, 2, 4, 10]), 2)
  ]

/-- The rows and integer multipliers of leaf 11 of configuration 13. -/
def silentTree13_leaf11 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.floor {1, 3} [0, 2, 4, 10]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1),
    (.pos (.sees 0 4 [5, 7, 13, 14]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1),
    (.pos (.hit 0 7), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1), (.pos (.hit 0 9), 1),
    (.pos (.hit 0 10), 1)
  ]

/-- The rows and integer multipliers of leaf 12 of configuration 13. -/
def silentTree13_leaf12 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1), (.pos (.sees 0 4 [5, 7, 13, 14]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1), (.pos (.hit 0 7), 1),
    (.pos (.silent 0 8 [0, 1, 6, 8]), 1), (.pos (.hit 0 9), 1), (.pos (.silent 0 10 [0, 2, 4, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 13 of configuration 13. -/
def silentTree13_leaf13 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 9), (.pos (.cap 0), 45), (.pos (.cap 1), 10),
    (.pos (.cap 2), 11), (.pos (.cap 3), 14), (.pos (.cap 4), 13),
    (.pos (.cap 5), 12), (.pos (.cap 6), 18), (.pos (.cap 7), 4),
    (.pos (.cap 8), 3), (.pos (.cap 11), 2), (.pos (.cap 12), 7),
    (.pos (.cap 14), 5), (.pos (.paircap 7 9), 5), (.pos (.paircap 7 10), 6),
    (.pos (.paircap 7 11), 3), (.pos (.paircap 7 12), 4), (.pos (.paircap 8 9), 6),
    (.pos (.paircap 8 10), 6), (.pos (.paircap 8 11), 4), (.pos (.paircap 8 13), 6),
    (.pos (.paircap 9 13), 9), (.pos (.paircap 9 14), 4), (.pos (.paircap 10 12), 6),
    (.pos (.paircap 10 14), 4), (.pos (.paircap 11 14), 2), (.pos (.paircap 12 13), 2),
    (.pos (.floor {1, 3} [0, 2, 4, 10]), 9), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 5), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 2),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 13]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 14]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 5), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 7), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 4),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 9), (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 10, 13]), 1), (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 7, 8, 12, 14]), 6),
    (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 10, 11, 12]), 4), (.pos (.contact 0 1), 18), (.pos (.contact 0 2), 13),
    (.pos (.contact 0 5), 5), (.pos (.pair 1 2 (none : Option (Fin 15))), 6), (.pos (.pair 1 3 (none : Option (Fin 15))), 3),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 4), (.pos (.pair 2 5 (none : Option (Fin 15))), 4), (.pos (.pair 2 6 (none : Option (Fin 15))), 4),
    (.pos (.pair 3 5 (none : Option (Fin 15))), 1), (.pos (.pair 3 6 (some 12 : Option (Fin 15))), 2), (.pos (.pair 4 6 (none : Option (Fin 15))), 2),
    (.pos (.sees 0 2 [3, 9, 11, 12]), 9), (.pos (.sees 0 3 [4, 10, 11, 13]), 11), (.pos (.sees 0 4 [5, 7, 13, 14]), 9),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 9), (.pos (.sees 1 2 [3, 9, 11, 12]), 1), (.pos (.sees 2 5 [6, 8, 12, 14]), 5),
    (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 4 0 [1, 7, 8]), 7), (.pos (.sees 5 1 [2, 9, 10]), 1),
    (.pos (.sees 6 1 [2, 9, 10]), 5), (.pos (.hit 0 7), 18), (.pos (.silent 0 8 [0, 1, 6, 8]), 13),
    (.pos (.silent 0 9 [0, 2, 3, 9]), 12)
  ]

/-- The rows and integer multipliers of leaf 14 of configuration 13. -/
def silentTree13_leaf14 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.floor {1, 2} [0, 2, 3, 9]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 1), (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 1),
    (.pos (.hit 0 10), 1)
  ]

/-- The rows and integer multipliers of leaf 15 of configuration 13. -/
def silentTree13_leaf15 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 2),
    (.pos (.cap 2), 1), (.pos (.cap 3), 2), (.pos (.cap 4), 3),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 8), 1),
    (.pos (.cap 11), 1), (.pos (.cap 13), 1), (.pos (.paircap 7 9), 1),
    (.pos (.paircap 7 10), 1), (.pos (.paircap 7 12), 1), (.pos (.paircap 9 13), 1),
    (.pos (.paircap 9 14), 1), (.pos (.paircap 10 12), 1), (.pos (.paircap 10 14), 1),
    (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1),
    (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 11, 12]), 1), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 8, 13, 14]), 1), (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 11, 13]), 1),
    (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2), (.pos (.contact 0 3), 1),
    (.pos (.pair 2 5 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 0 4 [5, 7, 13, 14]), 1), (.pos (.sees 0 5 [6, 8, 12, 14]), 2), (.pos (.sees 1 3 [4, 10, 11, 13]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 2), (.pos (.hit 0 8), 2), (.pos (.hit 0 9), 3),
    (.pos (.silent 0 10 [0, 2, 4, 10]), 2)
  ]

/-- The rows and integer multipliers of leaf 16 of configuration 13. -/
def silentTree13_leaf16 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.sees 0 3 [4, 10, 11, 13]), 1), (.pos (.sees 0 5 [6, 8, 12, 14]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1), (.pos (.silent 0 7 [0, 1, 5, 7]), 1),
    (.pos (.hit 0 8), 1), (.pos (.silent 0 9 [0, 2, 3, 9]), 1)
  ]

/-- The rows and integer multipliers of leaf 17 of configuration 13. -/
def silentTree13_leaf17 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 4), 2), (.pos (.pair 1 2 (none : Option (Fin 15))), 1), (.pos (.pair 1 3 (none : Option (Fin 15))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 9, 11, 12]), 2), (.pos (.sees 1 1 [2, 9, 10]), 1),
    (.pos (.sees 1 2 [3, 9, 11, 12]), 1), (.pos (.sees 1 3 [4, 10, 11, 13]), 1), (.pos (.sees 14 0 [1, 7, 8]), 2),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 2), (.pos (.silent 0 8 [0, 1, 6, 8]), 2)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig13_plain : silentConfig13.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig13_inj : Function.Injective silentConfig13.lab := by
  decide +kernel

end Erdos151
