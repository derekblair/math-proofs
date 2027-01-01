import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 9 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 9. -/
def silentConfig09 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 4}, {1, 5}, {2, 3}, {2, 5}, {3, 4}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig09_nz : NeZero silentConfig09.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig09_unknowns : silentConfig09.unknownList =
    [((0 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (12 : Fin silentConfig09.n)), ((0 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (12 : Fin silentConfig09.n)), ((1 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (12 : Fin silentConfig09.n)), ((2 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((3 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((4 : Fin silentConfig09.n), (12 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((5 : Fin silentConfig09.n), (12 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((6 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((7 : Fin silentConfig09.n), (12 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((8 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((9 : Fin silentConfig09.n), (12 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (11 : Fin silentConfig09.n)), ((10 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((11 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (4 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (5 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (7 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (9 : Fin silentConfig09.n)), ((12 : Fin silentConfig09.n), (13 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (0 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (1 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (2 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (3 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (6 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (8 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (10 : Fin silentConfig09.n)), ((13 : Fin silentConfig09.n), (12 : Fin silentConfig09.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 9. -/
def silentTree09_leaf0 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 7), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.cap 7), 1),
    (.pos (.cap 8), 1), (.pos (.cap 9), 1), (.pos (.cap 10), 1),
    (.pos (.cap 12), 1), (.pos (.cap 13), 1), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 8 11), 1), (.pos (.paircap 9 11), 1), (.pos (.paircap 10 11), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1),
    (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1),
    (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 2), (.pos (.contact 0 6), 2),
    (.pos (.sees 5 5 [6, 8, 10, 12]), 2), (.pos (.sees 6 4 [5, 7, 9, 13]), 2), (.pos (.hit 0 11), 3),
    (.pos (.hit 0 7), 3), (.pos (.hit 0 8), 3), (.pos (.hit 0 9), 3),
    (.pos (.hit 0 10), 3), (.pos (.hit 0 12), 3), (.pos (.hit 0 13), 3)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 9. -/
def silentTree09_leaf1 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 4), 3), (.pos (.cap 5), 2),
    (.pos (.cap 6), 3), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 2),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 3),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 4), (.pos (.contact 0 3), 4),
    (.pos (.contact 0 6), 1), (.pos (.pair 4 6 (none : Option (Fin 14))), 1), (.pos (.sees 4 0 [1, 7, 8]), 2),
    (.pos (.sees 4 1 [2, 9, 10]), 2), (.pos (.sees 5 2 [3, 11, 12]), 2), (.pos (.sees 6 4 [5, 7, 9, 13]), 1),
    (.pos (.hit 0 11), 4), (.pos (.hit 0 7), 5), (.pos (.hit 0 8), 4),
    (.pos (.hit 0 9), 5), (.pos (.hit 0 10), 4), (.pos (.hit 0 12), 4),
    (.pos (.silent 0 13 [0, 4, 5, 13]), 5)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 9. -/
def silentTree09_leaf2 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 7), (.pos (.cap 3), 3), (.pos (.cap 5), 3),
    (.pos (.cap 6), 2), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 2),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10]), 2), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 3),
    (.pos (.contact 0 1), 4), (.pos (.contact 0 2), 4), (.pos (.contact 0 4), 1),
    (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 11, 13]), 3), (.pos (.sees 0 4 [5, 7, 9, 13]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 2), (.pos (.sees 3 1 [2, 9, 10]), 2), (.pos (.sees 5 5 [6, 8, 10, 12]), 1),
    (.pos (.sees 6 3 [4, 11, 13]), 2), (.pos (.hit 0 11), 1), (.pos (.hit 0 7), 3),
    (.pos (.hit 0 8), 5), (.pos (.hit 0 9), 3), (.pos (.hit 0 10), 5),
    (.pos (.silent 0 12 [0, 3, 6, 12]), 5)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 9. -/
def silentTree09_leaf3 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 13]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.sees 0 2 [3, 11, 12]), 1),
    (.pos (.sees 0 4 [5, 7, 9, 13]), 1), (.pos (.sees 4 1 [2, 9, 10]), 1), (.pos (.sees 6 4 [5, 7, 9, 13]), 1),
    (.pos (.hit 0 7), 1), (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 1),
    (.pos (.silent 0 10 [0, 2, 6, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 4 of configuration 9. -/
def silentTree09_leaf4 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 30000), (.pos (.cap 0), 410001), (.pos (.cap 1), 30000),
    (.pos (.cap 2), 120000), (.pos (.cap 3), 150000), (.pos (.cap 4), 40000),
    (.pos (.cap 5), 160000), (.pos (.cap 6), 70000), (.pos (.cap 8), 20000),
    (.pos (.cap 10), 20000), (.pos (.cap 12), 30000), (.pos (.cap 13), 10000),
    (.pos (.paircap 7 10), 10000), (.pos (.paircap 7 11), 30000), (.pos (.paircap 8 9), 10000),
    (.pos (.paircap 8 11), 10000), (.pos (.paircap 9 11), 30000), (.pos (.paircap 10 11), 10000),
    (.pos (.floor {3, 4} [0, 4, 5, 13]), 30000), (.pos (.floor {0, 1, 3} [0, 1, 2, 4]), 10000), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 20000),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 120000), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 30000), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 10000),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 20000), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 120000), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 20000),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 120000), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 30000), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13]), 10000),
    (.pos (.contact 0 1), 200000), (.pos (.contact 0 2), 80000), (.pos (.contact 0 3), 80000),
    (.pos (.pair 1 5 (some 7 : Option (Fin 14))), 30000), (.pos (.pair 2 3 (none : Option (Fin 14))), 100000), (.pos (.pair 3 5 (none : Option (Fin 14))), 30000),
    (.pos (.sees 0 2 [3, 11, 12]), 20000), (.pos (.sees 0 3 [4, 11, 13]), 170000), (.pos (.sees 0 5 [6, 8, 10, 12]), 200000),
    (.pos (.sees 2 0 [1, 7, 8]), 90000), (.pos (.sees 2 3 [4, 11, 13]), 90000), (.pos (.sees 3 1 [2, 9, 10]), 20000),
    (.pos (.sees 4 1 [2, 9, 10]), 10000), (.pos (.sees 5 5 [6, 8, 10, 12]), 150000), (.pos (.sees 6 4 [5, 7, 9, 13]), 40000),
    (.pos (.hit 0 11), 30000), (.pos (.hit 0 7), 250000), (.pos (.hit 0 8), 130000),
    (.pos (.silent 0 9 [0, 2, 5, 9]), 250000)
  ]

/-- The rows and integer multipliers of leaf 5 of configuration 9. -/
def silentTree09_leaf5 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 5), (.pos (.cap 0), 41), (.pos (.cap 1), 8),
    (.pos (.cap 2), 5), (.pos (.cap 3), 8), (.pos (.cap 4), 15),
    (.pos (.cap 5), 11), (.pos (.cap 6), 18), (.pos (.cap 7), 3),
    (.pos (.cap 10), 2), (.pos (.cap 11), 2), (.pos (.cap 12), 5),
    (.pos (.cap 13), 5), (.pos (.paircap 8 9), 5), (.pos (.paircap 8 11), 3),
    (.pos (.paircap 9 11), 3), (.pos (.paircap 10 11), 1), (.pos (.floor {2, 5} [0, 3, 6, 12]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 3), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7]), 3), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 8),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 3), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 5), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 3),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 10), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 3), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 10),
    (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 13]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13]), 5), (.pos (.contact 0 1), 9),
    (.pos (.contact 0 2), 15), (.pos (.contact 0 4), 7), (.pos (.pair 1 2 (none : Option (Fin 14))), 5),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 5), (.pos (.pair 2 6 (some 10 : Option (Fin 14))), 1), (.pos (.pair 4 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 2 [3, 11, 12]), 14), (.pos (.sees 0 3 [4, 11, 13]), 3), (.pos (.sees 0 4 [5, 7, 9, 13]), 17),
    (.pos (.sees 1 2 [3, 11, 12]), 5), (.pos (.sees 3 0 [1, 7, 8]), 3), (.pos (.sees 4 0 [1, 7, 8]), 5),
    (.pos (.sees 5 5 [6, 8, 10, 12]), 6), (.pos (.sees 6 4 [5, 7, 9, 13]), 11), (.pos (.sees 12 0 [1, 7, 8]), 3),
    (.pos (.hit 0 11), 3), (.pos (.hit 0 7), 8), (.pos (.silent 0 8 [0, 1, 6, 8]), 21),
    (.pos (.hit 0 10), 21)
  ]

/-- The rows and integer multipliers of leaf 6 of configuration 9. -/
def silentTree09_leaf6 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.contact 0 4), 1),
    (.pos (.pair 4 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 2 [3, 11, 12]), 1), (.pos (.sees 0 4 [5, 7, 9, 13]), 1),
    (.pos (.sees 6 2 [3, 11, 12]), 1), (.pos (.sees 6 4 [5, 7, 9, 13]), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1),
    (.pos (.silent 0 10 [0, 2, 6, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 7 of configuration 9. -/
def silentTree09_leaf7 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 5), (.pos (.cap 0), 41), (.pos (.cap 1), 8),
    (.pos (.cap 2), 5), (.pos (.cap 3), 15), (.pos (.cap 4), 8),
    (.pos (.cap 5), 18), (.pos (.cap 6), 11), (.pos (.cap 8), 3),
    (.pos (.cap 9), 2), (.pos (.cap 11), 2), (.pos (.cap 12), 5),
    (.pos (.cap 13), 5), (.pos (.paircap 7 10), 5), (.pos (.paircap 7 11), 3),
    (.pos (.paircap 9 11), 1), (.pos (.paircap 10 11), 3), (.pos (.floor {3, 4} [0, 4, 5, 13]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 3), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 8), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 3),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 10), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 3), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 5),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 3), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 13]), 10), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 12]), 3),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 10, 12]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13]), 5), (.pos (.contact 0 1), 9),
    (.pos (.contact 0 2), 15), (.pos (.contact 0 3), 7), (.pos (.pair 1 2 (none : Option (Fin 14))), 5),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 5), (.pos (.pair 2 5 (some 9 : Option (Fin 14))), 1), (.pos (.pair 3 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 2 [3, 11, 12]), 3), (.pos (.sees 0 3 [4, 11, 13]), 14), (.pos (.sees 0 5 [6, 8, 10, 12]), 17),
    (.pos (.sees 1 3 [4, 11, 13]), 5), (.pos (.sees 3 0 [1, 7, 8]), 5), (.pos (.sees 4 0 [1, 7, 8]), 3),
    (.pos (.sees 5 5 [6, 8, 10, 12]), 11), (.pos (.sees 6 4 [5, 7, 9, 13]), 6), (.pos (.sees 13 0 [1, 7, 8]), 3),
    (.pos (.hit 0 11), 3), (.pos (.silent 0 7 [0, 1, 5, 7]), 21), (.pos (.hit 0 9), 21),
    (.pos (.hit 0 8), 8)
  ]

/-- The rows and integer multipliers of leaf 8 of configuration 9. -/
def silentTree09_leaf8 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 11, 13]), 1),
    (.pos (.sees 1 1 [2, 9, 10]), 1), (.pos (.sees 1 2 [3, 11, 12]), 1), (.pos (.silent 0 7 [0, 1, 5, 7]), 1),
    (.pos (.hit 0 9), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1)
  ]

/-- The rows and integer multipliers of leaf 9 of configuration 9. -/
def silentTree09_leaf9 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.contact 0 3), 1),
    (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 11, 13]), 1), (.pos (.sees 0 5 [6, 8, 10, 12]), 1),
    (.pos (.sees 5 3 [4, 11, 13]), 1), (.pos (.sees 5 5 [6, 8, 10, 12]), 1), (.pos (.silent 0 7 [0, 1, 5, 7]), 1),
    (.pos (.silent 0 9 [0, 2, 5, 9]), 1)
  ]

/-- The rows and integer multipliers of leaf 10 of configuration 9. -/
def silentTree09_leaf10 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 13), (.pos (.cap 1), 3),
    (.pos (.cap 2), 3), (.pos (.cap 3), 4), (.pos (.cap 4), 4),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 12), 1),
    (.pos (.cap 13), 1), (.pos (.paircap 3 4), 5), (.pos (.paircap 7 10), 1),
    (.pos (.paircap 7 11), 1), (.pos (.paircap 8 9), 1), (.pos (.paircap 8 11), 1),
    (.pos (.paircap 9 11), 1), (.pos (.paircap 10 11), 1), (.pos (.floor {0, 1} [0, 1, 2]), 1),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 2), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 2),
    (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7, 13]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10, 12]), 2), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13]), 2),
    (.pos (.contact 0 1), 6), (.pos (.contact 0 2), 6), (.pos (.pair 1 3 (none : Option (Fin 14))), 3),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 3), (.pos (.pair 2 3 (none : Option (Fin 14))), 3), (.pos (.pair 2 4 (none : Option (Fin 14))), 3),
    (.pos (.pair 3 5 (none : Option (Fin 14))), 1), (.pos (.pair 4 6 (none : Option (Fin 14))), 1), (.pos (.pair 5 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 4 [5, 7, 9, 13]), 8), (.pos (.sees 0 5 [6, 8, 10, 12]), 8), (.pos (.sees 1 2 [3, 11, 12]), 1),
    (.pos (.sees 1 3 [4, 11, 13]), 1), (.pos (.sees 2 2 [3, 11, 12]), 1), (.pos (.sees 2 3 [4, 11, 13]), 1),
    (.pos (.sees 3 4 [5, 7, 9, 13]), 3), (.pos (.sees 3 5 [6, 8, 10, 12]), 1), (.pos (.sees 4 4 [5, 7, 9, 13]), 1),
    (.pos (.sees 4 5 [6, 8, 10, 12]), 3), (.pos (.sees 5 2 [3, 11, 12]), 1), (.pos (.sees 5 5 [6, 8, 10, 12]), 1),
    (.pos (.sees 6 3 [4, 11, 13]), 1), (.pos (.sees 6 4 [5, 7, 9, 13]), 1), (.pos (.sees 12 3 [4, 11, 13]), 1),
    (.pos (.silent 0 11 [0, 3, 4, 11]), 12)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig09_plain : silentConfig09.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig09_inj : Function.Injective silentConfig09.lab := by
  decide +kernel

end Erdos151
