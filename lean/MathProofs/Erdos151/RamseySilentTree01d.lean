import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 1 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 1. -/
def silentConfig01 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 3}, {2, 5}, {3, 4}, {4, 5}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 2, 1, 1, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig01_nz : NeZero silentConfig01.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig01_unknowns : silentConfig01.unknownList =
    [((0 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((0 : Fin silentConfig01.n), (13 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((1 : Fin silentConfig01.n), (13 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((2 : Fin silentConfig01.n), (13 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((3 : Fin silentConfig01.n), (13 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((4 : Fin silentConfig01.n), (13 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((5 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((6 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((7 : Fin silentConfig01.n), (13 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((8 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (10 : Fin silentConfig01.n)), ((9 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((10 : Fin silentConfig01.n), (13 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (5 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (9 : Fin silentConfig01.n)), ((11 : Fin silentConfig01.n), (12 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (6 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (8 : Fin silentConfig01.n)), ((12 : Fin silentConfig01.n), (11 : Fin silentConfig01.n)), ((13 : Fin silentConfig01.n), (0 : Fin silentConfig01.n)), ((13 : Fin silentConfig01.n), (1 : Fin silentConfig01.n)), ((13 : Fin silentConfig01.n), (2 : Fin silentConfig01.n)), ((13 : Fin silentConfig01.n), (3 : Fin silentConfig01.n)), ((13 : Fin silentConfig01.n), (4 : Fin silentConfig01.n)), ((13 : Fin silentConfig01.n), (7 : Fin silentConfig01.n)), ((13 : Fin silentConfig01.n), (10 : Fin silentConfig01.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 1. -/
def silentTree01_leaf0 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 12), (.pos (.cap 0), 56), (.pos (.cap 1), 15),
    (.pos (.cap 2), 15), (.pos (.cap 3), 22), (.pos (.cap 4), 22),
    (.pos (.cap 5), 19), (.pos (.cap 6), 19), (.pos (.cap 7), 6),
    (.pos (.cap 8), 4), (.pos (.cap 9), 4), (.pos (.cap 10), 6),
    (.pos (.cap 11), 3), (.pos (.cap 12), 3), (.pos (.paircap 7 11), 3),
    (.pos (.paircap 7 12), 3), (.pos (.paircap 7 13), 6), (.pos (.paircap 8 9), 4),
    (.pos (.paircap 8 10), 2), (.pos (.paircap 8 12), 5), (.pos (.paircap 9 10), 2),
    (.pos (.paircap 9 11), 5), (.pos (.paircap 10 13), 6), (.pos (.paircap 11 12), 6),
    (.pos (.floor {0, 1} [0, 1, 2, 7]), 4), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 7), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 7),
    (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 3), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 11]), 6), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 6),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 13]), 3), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 3), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 6),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 12]), 6), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 13]), 3), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 12]), 7),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 7), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 13]), 10), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 10),
    (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 10, 12]), 6), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 10, 11]), 6), (.pos (.contact 0 1), 17),
    (.pos (.contact 0 2), 17), (.pos (.contact 0 3), 12), (.pos (.contact 0 4), 12),
    (.pos (.nosilent 0 7 1 2), 32), (.pos (.pair 1 3 (none : Option (Fin 14))), 2), (.pos (.pair 1 4 (none : Option (Fin 14))), 2),
    (.pos (.pair 2 3 (none : Option (Fin 14))), 2), (.pos (.pair 2 4 (none : Option (Fin 14))), 2), (.pos (.sees 0 4 [5, 9, 12, 13]), 5),
    (.pos (.sees 0 5 [6, 8, 11, 13]), 5), (.pos (.sees 3 0 [1, 7, 8]), 8), (.pos (.sees 3 1 [2, 7, 9]), 8),
    (.pos (.sees 4 0 [1, 7, 8]), 8), (.pos (.sees 4 1 [2, 7, 9]), 8), (.pos (.sees 5 0 [1, 7, 8]), 6),
    (.pos (.sees 6 1 [2, 7, 9]), 6), (.pos (.hit 0 10), 18), (.pos (.hit 0 8), 21),
    (.pos (.hit 0 9), 21), (.pos (.hit 0 11), 13), (.pos (.hit 0 12), 13)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 1. -/
def silentTree01_leaf1 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 4), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 5 [6, 8, 11, 13]), 1), (.pos (.sees 4 1 [2, 7, 9]), 1),
    (.pos (.sees 4 5 [6, 8, 11, 13]), 1), (.pos (.hit 0 9), 1), (.pos (.silent 0 12 [0, 4, 5, 12]), 1)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 1. -/
def silentTree01_leaf2 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.floor {2, 3} [0, 3, 4, 10]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 9, 12, 13]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1),
    (.pos (.sees 3 4 [5, 9, 12, 13]), 1), (.pos (.hit 0 8), 1), (.pos (.silent 0 11 [0, 3, 6, 11]), 1)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 1. -/
def silentTree01_leaf3 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 3), 1), (.pos (.cap 5), 1),
    (.pos (.floor {0, 2} [0, 1, 3]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 13]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.sees 0 3 [4, 10, 12]), 1), (.pos (.sees 0 5 [6, 8, 11, 13]), 1), (.pos (.sees 3 1 [2, 7, 9]), 1),
    (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.hit 0 8), 1), (.pos (.silent 0 9 [0, 2, 5, 9]), 1)
  ]

/-- The rows and integer multipliers of leaf 4 of configuration 1. -/
def silentTree01_leaf4 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.floor {0, 3} [0, 1, 4]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 1),
    (.pos (.contact 0 2), 2), (.pos (.nosilent 0 7 1 2), 2), (.pos (.sees 0 2 [3, 10, 11]), 1),
    (.pos (.sees 0 4 [5, 9, 12, 13]), 1), (.pos (.sees 4 1 [2, 7, 9]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1),
    (.pos (.silent 0 8 [0, 1, 6, 8]), 1), (.pos (.hit 0 9), 1)
  ]

/-- The rows and integer multipliers of leaf 5 of configuration 1. -/
def silentTree01_leaf5 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 11), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 4), (.pos (.cap 4), 4),
    (.pos (.cap 5), 4), (.pos (.cap 6), 4), (.pos (.cap 7), 1),
    (.pos (.cap 10), 1), (.pos (.cap 11), 1), (.pos (.cap 12), 1),
    (.pos (.cap 13), 1), (.pos (.paircap 8 9), 2), (.pos (.paircap 8 10), 1),
    (.pos (.paircap 8 12), 1), (.pos (.paircap 9 10), 1), (.pos (.paircap 9 11), 1),
    (.pos (.floor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 12]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 2),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 13]), 2), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 13]), 2), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 10, 12]), 1),
    (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 13]), 1), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 10, 11]), 1), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 12, 13]), 1),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 4), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 3), (.pos (.nosilent 0 7 1 2), 8), (.pos (.pair 1 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.pair 1 5 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.pair 2 4 (none : Option (Fin 14))), 1), (.pos (.pair 2 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 10, 11]), 3),
    (.pos (.sees 0 3 [4, 10, 12]), 1), (.pos (.sees 0 4 [5, 9, 12, 13]), 1), (.pos (.sees 0 5 [6, 8, 11, 13]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 1 [2, 7, 9]), 2), (.pos (.sees 4 0 [1, 7, 8]), 2),
    (.pos (.sees 4 1 [2, 7, 9]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1),
    (.pos (.silent 0 8 [0, 1, 6, 8]), 3), (.pos (.silent 0 9 [0, 2, 5, 9]), 3)
  ]

/-- The rows and integer multipliers of leaf 6 of configuration 1. -/
def silentTree01_leaf6 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 3), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.sees 0 4 [5, 9, 12, 13]), 1), (.pos (.sees 3 0 [1, 7, 8]), 1),
    (.pos (.sees 3 4 [5, 9, 12, 13]), 1), (.pos (.silent 0 10 [0, 3, 4, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 7 of configuration 1. -/
def silentTree01_leaf7 : List (Row 14 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 2, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig01_plain : silentConfig01.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig01_inj : Function.Injective silentConfig01.lab := by
  decide +kernel

end Erdos151
