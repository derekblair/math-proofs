import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 3 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 3. -/
def silentConfig03 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig03_nz : NeZero silentConfig03.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig03_unknowns : silentConfig03.unknownList =
    [((0 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (11 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((0 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (11 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((1 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (11 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((2 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((3 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (11 : Fin silentConfig03.n)), ((4 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((5 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (11 : Fin silentConfig03.n)), ((6 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (11 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((7 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (11 : Fin silentConfig03.n)), ((8 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (10 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((9 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((10 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((11 : Fin silentConfig03.n), (14 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (4 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((12 : Fin silentConfig03.n), (13 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (6 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (8 : Fin silentConfig03.n)), ((13 : Fin silentConfig03.n), (12 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (0 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (1 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (2 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (3 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (5 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (7 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (9 : Fin silentConfig03.n)), ((14 : Fin silentConfig03.n), (11 : Fin silentConfig03.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 3. -/
def silentTree03_leaf0 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 13), (.pos (.cap 1), 3),
    (.pos (.cap 2), 3), (.pos (.cap 3), 4), (.pos (.cap 4), 4),
    (.pos (.cap 5), 4), (.pos (.cap 6), 4), (.pos (.cap 7), 2),
    (.pos (.cap 8), 1), (.pos (.cap 9), 1), (.pos (.paircap 8 10), 1),
    (.pos (.paircap 8 11), 1), (.pos (.paircap 8 13), 1), (.pos (.paircap 9 10), 1),
    (.pos (.paircap 9 12), 1), (.pos (.paircap 9 14), 1), (.pos (.paircap 11 14), 2),
    (.pos (.paircap 12 13), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 2),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 11]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 14]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8]), 1),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 12]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 14]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 13]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12, 14]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 2),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 2), (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 4),
    (.pos (.contact 0 3), 3), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 9),
    (.pos (.sees 0 3 [4, 10, 13, 14]), 3), (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.sees 3 0 [1, 7, 8]), 2),
    (.pos (.sees 3 1 [2, 7, 9]), 2), (.pos (.sees 4 0 [1, 7, 8]), 2), (.pos (.sees 4 1 [2, 7, 9]), 2),
    (.pos (.hit 0 8), 6), (.pos (.hit 0 9), 7), (.pos (.hit 0 10), 2),
    (.pos (.hit 0 11), 5), (.pos (.hit 0 13), 2), (.pos (.hit 0 12), 4)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 3. -/
def silentTree03_leaf1 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 5), (.pos (.cap 0), 39), (.pos (.cap 1), 7),
    (.pos (.cap 2), 8), (.pos (.cap 3), 11), (.pos (.cap 4), 9),
    (.pos (.cap 5), 9), (.pos (.cap 6), 15), (.pos (.cap 7), 1),
    (.pos (.cap 8), 4), (.pos (.cap 9), 1), (.pos (.cap 10), 2),
    (.pos (.cap 11), 2), (.pos (.cap 14), 3), (.pos (.paircap 7 10), 2),
    (.pos (.paircap 7 11), 2), (.pos (.paircap 7 12), 4), (.pos (.paircap 7 13), 4),
    (.pos (.paircap 7 14), 1), (.pos (.paircap 8 13), 1), (.pos (.paircap 9 10), 2),
    (.pos (.paircap 9 12), 4), (.pos (.paircap 9 14), 1), (.pos (.paircap 12 13), 5),
    (.pos (.floor {3, 5} [0, 4, 6, 14]), 4), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 3), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 7),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 3), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 11]), 3), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 14]), 4),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8]), 4), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 5),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 3), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 14]), 3), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 13]), 6), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 4), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 10, 12, 14]), 1),
    (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 12]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 10, 12, 14]), 3), (.pos (.contact 0 1), 15),
    (.pos (.contact 0 2), 15), (.pos (.contact 0 5), 13), (.pos (.nosilent 0 7 1 2), 25),
    (.pos (.pair 2 3 (none : Option (Fin 15))), 2), (.pos (.sees 0 2 [3, 10, 11, 12]), 5), (.pos (.sees 0 3 [4, 10, 13, 14]), 10),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.sees 3 0 [1, 7, 8]), 5), (.pos (.sees 3 1 [2, 7, 9]), 2),
    (.pos (.sees 4 0 [1, 7, 8]), 3), (.pos (.sees 4 1 [2, 7, 9]), 1), (.pos (.sees 5 5 [6, 8, 12, 14]), 3),
    (.pos (.sees 6 1 [2, 7, 9]), 4), (.pos (.sees 6 4 [5, 9, 11, 13]), 6), (.pos (.hit 0 8), 20),
    (.pos (.hit 0 9), 23), (.pos (.hit 0 10), 6), (.pos (.hit 0 11), 16),
    (.pos (.hit 0 13), 11), (.pos (.silent 0 12 [0, 3, 6, 12]), 16)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 3. -/
def silentTree03_leaf2 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 3),
    (.pos (.cap 5), 3), (.pos (.cap 6), 2), (.pos (.cap 9), 1),
    (.pos (.cap 10), 1), (.pos (.cap 11), 1), (.pos (.cap 14), 1),
    (.pos (.paircap 7 10), 1), (.pos (.paircap 7 11), 1), (.pos (.paircap 7 12), 2),
    (.pos (.paircap 7 13), 2), (.pos (.paircap 7 14), 1), (.pos (.paircap 8 9), 1),
    (.pos (.paircap 8 10), 1), (.pos (.paircap 8 11), 1), (.pos (.paircap 8 13), 2),
    (.pos (.paircap 9 12), 1), (.pos (.paircap 12 13), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 11]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 14]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 14]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12, 14]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 5),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 10, 11, 12]), 2), (.pos (.sees 0 3 [4, 10, 13, 14]), 1),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 3), (.pos (.sees 4 1 [2, 7, 9]), 1), (.pos (.hit 0 8), 2),
    (.pos (.hit 0 9), 5), (.pos (.hit 0 10), 2), (.pos (.hit 0 11), 3),
    (.pos (.silent 0 13 [0, 4, 5, 13]), 4)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 3. -/
def silentTree03_leaf3 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 3), (.pos (.cap 4), 2),
    (.pos (.cap 5), 3), (.pos (.cap 6), 2), (.pos (.cap 9), 1),
    (.pos (.cap 10), 1), (.pos (.cap 12), 1), (.pos (.cap 13), 1),
    (.pos (.paircap 7 10), 1), (.pos (.paircap 7 11), 2), (.pos (.paircap 7 12), 1),
    (.pos (.paircap 7 13), 1), (.pos (.paircap 7 14), 2), (.pos (.paircap 8 9), 1),
    (.pos (.paircap 8 10), 1), (.pos (.paircap 8 11), 2), (.pos (.paircap 8 13), 1),
    (.pos (.paircap 9 14), 1), (.pos (.paircap 11 14), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 13]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12, 14]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.contact 0 1), 3),
    (.pos (.contact 0 2), 3), (.pos (.contact 0 4), 1), (.pos (.nosilent 0 7 1 2), 5),
    (.pos (.pair 1 3 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 10, 11, 12]), 1), (.pos (.sees 0 3 [4, 10, 13, 14]), 2),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 3), (.pos (.sees 3 1 [2, 7, 9]), 1), (.pos (.hit 0 8), 2),
    (.pos (.hit 0 9), 5), (.pos (.hit 0 10), 2), (.pos (.silent 0 11 [0, 3, 5, 11]), 4),
    (.pos (.hit 0 13), 3)
  ]

/-- The rows and integer multipliers of leaf 4 of configuration 3. -/
def silentTree03_leaf4 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 6), (.pos (.cap 0), 38), (.pos (.cap 1), 11),
    (.pos (.cap 2), 6), (.pos (.cap 3), 8), (.pos (.cap 4), 8),
    (.pos (.cap 5), 15), (.pos (.cap 6), 8), (.pos (.cap 7), 5),
    (.pos (.cap 8), 5), (.pos (.cap 9), 5), (.pos (.cap 10), 1),
    (.pos (.cap 12), 1), (.pos (.cap 14), 1), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 7 13), 1), (.pos (.paircap 8 11), 1), (.pos (.paircap 8 13), 1),
    (.pos (.paircap 11 14), 5), (.pos (.paircap 12 13), 5), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 10),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 4), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 6),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 14]), 6), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 12]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 14]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 5), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12, 14]), 3),
    (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 10, 11, 13]), 2), (.pos (.contact 0 1), 14), (.pos (.contact 0 2), 19),
    (.pos (.contact 0 6), 2), (.pos (.nosilent 0 7 1 2), 26), (.pos (.pair 1 5 (none : Option (Fin 15))), 4),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 8), (.pos (.sees 0 3 [4, 10, 13, 14]), 8), (.pos (.sees 0 5 [6, 8, 12, 14]), 15),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 7, 9]), 6), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 4 1 [2, 7, 9]), 6), (.pos (.sees 5 0 [1, 7, 8]), 4), (.pos (.sees 5 5 [6, 8, 12, 14]), 10),
    (.pos (.sees 6 4 [5, 9, 11, 13]), 2), (.pos (.sees 8 1 [2, 7, 9]), 4), (.pos (.hit 0 8), 9),
    (.pos (.hit 0 9), 22), (.pos (.hit 0 10), 7), (.pos (.silent 0 11 [0, 3, 5, 11]), 15),
    (.pos (.silent 0 13 [0, 4, 5, 13]), 15)
  ]

/-- The rows and integer multipliers of leaf 5 of configuration 3. -/
def silentTree03_leaf5 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 3), (.pos (.cap 4), 3),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.cap 7), 1),
    (.pos (.cap 9), 1), (.pos (.paircap 8 10), 1), (.pos (.paircap 8 11), 1),
    (.pos (.paircap 8 13), 1), (.pos (.paircap 11 14), 1), (.pos (.paircap 12 13), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 14]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12, 14]), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 2), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 10, 11, 13]), 1),
    (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 10, 12, 14]), 1), (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 4),
    (.pos (.contact 0 3), 1), (.pos (.nosilent 0 7 1 2), 6), (.pos (.pair 1 3 (none : Option (Fin 15))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.sees 0 2 [3, 10, 11, 12]), 1), (.pos (.sees 0 3 [4, 10, 13, 14]), 2),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 7, 9]), 2),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 1 [2, 7, 9]), 2), (.pos (.sees 6 1 [2, 7, 9]), 2),
    (.pos (.hit 0 8), 3), (.pos (.hit 0 9), 5), (.pos (.silent 0 10 [0, 3, 4, 10]), 1),
    (.pos (.hit 0 11), 2), (.pos (.hit 0 12), 1)
  ]

/-- The rows and integer multipliers of leaf 6 of configuration 3. -/
def silentTree03_leaf6 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 11), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 3), (.pos (.cap 4), 2),
    (.pos (.cap 5), 3), (.pos (.cap 6), 4), (.pos (.cap 7), 1),
    (.pos (.cap 8), 1), (.pos (.cap 11), 1), (.pos (.cap 14), 1),
    (.pos (.paircap 7 10), 1), (.pos (.paircap 7 12), 1), (.pos (.paircap 7 13), 1),
    (.pos (.paircap 8 9), 1), (.pos (.paircap 8 10), 1), (.pos (.paircap 8 13), 1),
    (.pos (.paircap 9 10), 2), (.pos (.paircap 9 12), 2), (.pos (.paircap 9 14), 1),
    (.pos (.paircap 12 13), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 2),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 11]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 14]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8]), 2), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 14]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 13]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 2),
    (.pos (.contact 0 1), 5), (.pos (.contact 0 2), 5), (.pos (.nosilent 0 7 1 2), 8),
    (.pos (.pair 1 4 (none : Option (Fin 15))), 1), (.pos (.pair 2 3 (none : Option (Fin 15))), 2), (.pos (.pair 2 4 (none : Option (Fin 15))), 1),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 2), (.pos (.sees 0 3 [4, 10, 13, 14]), 4), (.pos (.sees 0 4 [5, 9, 11, 13]), 2),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 1), (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 6 1 [2, 7, 9]), 2),
    (.pos (.hit 0 8), 5), (.pos (.hit 0 9), 4), (.pos (.silent 0 10 [0, 3, 4, 10]), 2),
    (.pos (.hit 0 11), 2), (.pos (.silent 0 12 [0, 3, 6, 12]), 4)
  ]

/-- The rows and integer multipliers of leaf 7 of configuration 3. -/
def silentTree03_leaf7 : List (Row 15 × ℤ) :=
  [
    (.pos (.total), 6), (.pos (.cap 0), 18), (.pos (.cap 1), 6),
    (.pos (.cap 2), 6), (.pos (.cap 3), 4), (.pos (.cap 4), 6),
    (.pos (.cap 5), 6), (.pos (.cap 6), 6), (.pos (.cap 7), 4),
    (.pos (.cap 8), 3), (.pos (.cap 9), 3), (.pos (.cap 13), 2),
    (.pos (.cap 14), 2), (.pos (.paircap 7 10), 2), (.pos (.paircap 7 11), 2),
    (.pos (.paircap 7 12), 2), (.pos (.paircap 8 10), 3), (.pos (.paircap 8 11), 3),
    (.pos (.paircap 8 13), 1), (.pos (.paircap 9 10), 3), (.pos (.paircap 9 12), 3),
    (.pos (.paircap 9 14), 1), (.pos (.paircap 11 14), 4), (.pos (.paircap 12 13), 4),
    (.pos (.floor {2, 5} [0, 3, 6, 12]), 4), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 3), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 3),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 13]), 2), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 14]), 2), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 14]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 2), (.pos (.contact 0 1), 7), (.pos (.contact 0 2), 7),
    (.pos (.nosilent 0 7 1 2), 10), (.pos (.pair 1 3 (none : Option (Fin 15))), 3), (.pos (.pair 1 4 (none : Option (Fin 15))), 1),
    (.pos (.pair 2 3 (none : Option (Fin 15))), 3), (.pos (.pair 2 4 (none : Option (Fin 15))), 1), (.pos (.pair 5 6 (none : Option (Fin 15))), 2),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 4), (.pos (.sees 0 3 [4, 10, 13, 14]), 4), (.pos (.sees 0 4 [5, 9, 11, 13]), 3),
    (.pos (.sees 0 5 [6, 8, 12, 14]), 3), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 7, 9]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 1 [2, 7, 9]), 1), (.pos (.hit 0 8), 6),
    (.pos (.hit 0 9), 6), (.pos (.silent 0 10 [0, 3, 4, 10]), 4), (.pos (.silent 0 11 [0, 3, 5, 11]), 4)
  ]

/-- The rows and integer multipliers of leaf 8 of configuration 3. -/
def silentTree03_leaf8 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {0, 5} [0, 1, 6, 8]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 1), (.pos (.sees 0 3 [4, 10, 13, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 6 1 [2, 7, 9]), 1), (.pos (.hit 0 8), 1), (.pos (.silent 0 9 [0, 2, 5, 9]), 1)
  ]

/-- The rows and integer multipliers of leaf 9 of configuration 3. -/
def silentTree03_leaf9 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {1, 4} [0, 2, 5, 9]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 1), (.pos (.sees 0 3 [4, 10, 13, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 6 1 [2, 7, 9]), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1), (.pos (.hit 0 9), 1)
  ]

/-- The rows and integer multipliers of leaf 10 of configuration 3. -/
def silentTree03_leaf10 : List (Row 15 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 1), (.pos (.cap 6), 1),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13, 14]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 2), (.pos (.sees 0 2 [3, 10, 11, 12]), 1),
    (.pos (.sees 0 3 [4, 10, 13, 14]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1),
    (.pos (.silent 0 8 [0, 1, 6, 8]), 1), (.pos (.silent 0 9 [0, 2, 5, 9]), 1)
  ]

/-- The rows and integer multipliers of leaf 11 of configuration 3. -/
def silentTree03_leaf11 : List (Row 15 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 2, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig03_plain : silentConfig03.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig03_inj : Function.Injective silentConfig03.lab := by
  decide +kernel

end Erdos151
