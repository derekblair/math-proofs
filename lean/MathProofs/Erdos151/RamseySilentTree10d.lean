import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 10 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 10. -/
def silentConfig10 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {3, 5}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 2, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig10_nz : NeZero silentConfig10.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig10_unknowns : silentConfig10.unknownList =
    [((0 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((0 : Fin silentConfig10.n), (13 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((1 : Fin silentConfig10.n), (13 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((2 : Fin silentConfig10.n), (13 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((3 : Fin silentConfig10.n), (13 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((4 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((5 : Fin silentConfig10.n), (13 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((6 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((7 : Fin silentConfig10.n), (13 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((8 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((9 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (11 : Fin silentConfig10.n)), ((10 : Fin silentConfig10.n), (12 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((11 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (4 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (6 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (8 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (9 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (10 : Fin silentConfig10.n)), ((12 : Fin silentConfig10.n), (13 : Fin silentConfig10.n)), ((13 : Fin silentConfig10.n), (0 : Fin silentConfig10.n)), ((13 : Fin silentConfig10.n), (1 : Fin silentConfig10.n)), ((13 : Fin silentConfig10.n), (2 : Fin silentConfig10.n)), ((13 : Fin silentConfig10.n), (3 : Fin silentConfig10.n)), ((13 : Fin silentConfig10.n), (5 : Fin silentConfig10.n)), ((13 : Fin silentConfig10.n), (7 : Fin silentConfig10.n)), ((13 : Fin silentConfig10.n), (12 : Fin silentConfig10.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 10. -/
def silentTree10_leaf0 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 7), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.cap 7), 1),
    (.pos (.cap 8), 1), (.pos (.cap 10), 1), (.pos (.cap 12), 1),
    (.pos (.cap 13), 1), (.pos (.paircap 7 9), 1), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 8 9), 1), (.pos (.paircap 8 11), 1), (.pos (.paircap 9 12), 1),
    (.pos (.paircap 10 11), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 12]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 13]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 12]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 13]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 2), (.pos (.sees 0 3 [4, 9, 11, 13]), 1),
    (.pos (.sees 0 5 [6, 8, 10, 13]), 2), (.pos (.sees 5 5 [6, 8, 10, 13]), 2), (.pos (.sees 6 4 [5, 7, 12]), 2),
    (.pos (.hit 0 12), 3), (.pos (.hit 0 7), 3), (.pos (.hit 0 8), 1),
    (.pos (.hit 0 9), 2), (.pos (.hit 0 11), 2)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 10. -/
def silentTree10_leaf1 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 6), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 2), (.pos (.cap 4), 2),
    (.pos (.cap 5), 2), (.pos (.cap 6), 2), (.pos (.cap 12), 1),
    (.pos (.cap 13), 1), (.pos (.paircap 7 9), 1), (.pos (.paircap 7 10), 1),
    (.pos (.paircap 7 11), 1), (.pos (.paircap 8 9), 1), (.pos (.paircap 8 11), 1),
    (.pos (.paircap 10 11), 1), (.pos (.floor {0, 4} [0, 1, 5, 7]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 12]), 1),
    (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 13]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 12]), 1),
    (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 13]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 5), 2), (.pos (.pair 1 2 (none : Option (Fin 14))), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 3 [4, 9, 11, 13]), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 2), (.pos (.sees 4 4 [5, 7, 12]), 1),
    (.pos (.sees 5 5 [6, 8, 10, 13]), 1), (.pos (.sees 6 4 [5, 7, 12]), 1), (.pos (.hit 0 12), 3),
    (.pos (.hit 0 7), 3), (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 2),
    (.pos (.silent 0 11 [0, 3, 4, 11]), 2)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 10. -/
def silentTree10_leaf2 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 8), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 4),
    (.pos (.cap 5), 3), (.pos (.cap 6), 3), (.pos (.cap 7), 1),
    (.pos (.cap 8), 1), (.pos (.cap 10), 1), (.pos (.cap 11), 1),
    (.pos (.cap 12), 1), (.pos (.cap 13), 2), (.pos (.paircap 7 9), 1),
    (.pos (.paircap 8 9), 1), (.pos (.paircap 9 12), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 12]), 1),
    (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8, 13]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 13]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11, 12]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 8, 13]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 5), 4), (.pos (.pair 2 5 (none : Option (Fin 14))), 1), (.pos (.pair 4 5 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 2 [3, 11, 12]), 2), (.pos (.sees 0 5 [6, 8, 10, 13]), 2), (.pos (.sees 2 2 [3, 11, 12]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 4 [5, 7, 12]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1),
    (.pos (.sees 5 5 [6, 8, 10, 13]), 1), (.pos (.sees 6 4 [5, 7, 12]), 1), (.pos (.sees 13 1 [2, 9, 10]), 1),
    (.pos (.hit 0 12), 2), (.pos (.hit 0 7), 4), (.pos (.hit 0 8), 2),
    (.pos (.silent 0 9 [0, 2, 4, 9]), 3)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 10. -/
def silentTree10_leaf3 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 3), (.pos (.cap 3), 4), (.pos (.cap 4), 3),
    (.pos (.cap 5), 2), (.pos (.cap 6), 5), (.pos (.cap 7), 1),
    (.pos (.cap 10), 1), (.pos (.cap 11), 1), (.pos (.cap 12), 2),
    (.pos (.cap 13), 1), (.pos (.paircap 7 9), 1), (.pos (.paircap 8 9), 2),
    (.pos (.paircap 8 11), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1), (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 7, 12]), 2),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 10]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 13]), 2),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 11, 13]), 1), (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12]), 1),
    (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13]), 1), (.pos (.contact 0 1), 2), (.pos (.contact 0 2), 2),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 5), 5), (.pos (.pair 1 2 (none : Option (Fin 14))), 2),
    (.pos (.pair 1 4 (none : Option (Fin 14))), 2), (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 9, 11, 13]), 3),
    (.pos (.sees 2 4 [5, 7, 12]), 2), (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 4 4 [5, 7, 12]), 2),
    (.pos (.sees 6 3 [4, 9, 11, 13]), 1), (.pos (.sees 6 4 [5, 7, 12]), 3), (.pos (.hit 0 12), 5),
    (.pos (.hit 0 7), 6), (.pos (.silent 0 8 [0, 1, 6, 8]), 3)
  ]

/-- The rows and integer multipliers of leaf 4 of configuration 10. -/
def silentTree10_leaf4 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 5), 2), (.pos (.floor {2, 4} [0, 3, 5, 12]), 2),
    (.pos (.contact 0 2), 2), (.pos (.contact 0 6), 2), (.pos (.pair 2 5 (none : Option (Fin 14))), 1),
    (.pos (.pair 4 5 (none : Option (Fin 14))), 1), (.pos (.pair 5 6 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 9, 11, 13]), 2),
    (.pos (.sees 5 1 [2, 9, 10]), 1), (.pos (.sees 5 3 [4, 9, 11, 13]), 1), (.pos (.sees 5 5 [6, 8, 10, 13]), 1),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 2), (.pos (.hit 0 8), 2)
  ]

/-- The rows and integer multipliers of leaf 5 of configuration 10. -/
def silentTree10_leaf5 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 3), 1), (.pos (.pair 1 4 (none : Option (Fin 14))), 1), (.pos (.sees 0 3 [4, 9, 11, 13]), 1),
    (.pos (.sees 1 1 [2, 9, 10]), 1), (.pos (.sees 1 2 [3, 11, 12]), 1), (.pos (.hit 0 12), 1),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1)
  ]

/-- The rows and integer multipliers of leaf 6 of configuration 10. -/
def silentTree10_leaf6 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 1), (.pos (.cap 0), 7), (.pos (.cap 1), 1),
    (.pos (.cap 2), 1), (.pos (.cap 3), 2), (.pos (.cap 4), 1),
    (.pos (.cap 5), 4), (.pos (.cap 6), 2), (.pos (.cap 7), 1),
    (.pos (.cap 8), 1), (.pos (.cap 10), 1), (.pos (.cap 13), 1),
    (.pos (.paircap 3 5), 1), (.pos (.paircap 9 12), 1), (.pos (.floor {0, 4} [0, 1, 5, 7]), 1),
    (.pos (.floor {2, 3} [0, 3, 4, 11]), 1), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 7]), 1), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 1),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 10, 13]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13]), 1), (.pos (.floor {0, 1, 4, 5} [0, 1, 2, 5, 6, 7, 8, 10]), 1),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 5), (.pos (.contact 0 4), 2),
    (.pos (.pair 1 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1), (.pos (.pair 2 5 (none : Option (Fin 14))), 2),
    (.pos (.pair 3 6 (none : Option (Fin 14))), 1), (.pos (.pair 4 5 (none : Option (Fin 14))), 1), (.pos (.pair 5 6 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 3 [4, 9, 11, 13]), 1), (.pos (.sees 0 5 [6, 8, 10, 13]), 4), (.pos (.sees 3 0 [1, 7, 8]), 1),
    (.pos (.sees 3 1 [2, 9, 10]), 1), (.pos (.sees 3 5 [6, 8, 10, 13]), 1), (.pos (.sees 5 1 [2, 9, 10]), 1),
    (.pos (.sees 5 3 [4, 9, 11, 13]), 2), (.pos (.sees 5 5 [6, 8, 10, 13]), 2), (.pos (.sees 13 0 [1, 7, 8]), 1),
    (.pos (.silent 0 12 [0, 3, 5, 12]), 6)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig10_plain : silentConfig10.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig10_inj : Function.Injective silentConfig10.lab := by
  decide +kernel

end Erdos151
