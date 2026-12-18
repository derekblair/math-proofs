import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 20 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels and double labels of configuration 20. -/
def silentConfig20 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 4}, {2, 3}, {2, 5}, {3, 4}],
   [{0, 5}, {0, 5}, {1, 4}, {1, 4}, {2, 3}, {2, 3}, {2, 5}, {3, 4}]⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig20_nz : NeZero silentConfig20.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig20_unknowns : silentConfig20.unknownList =
    [((0 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (9 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (10 : Fin silentConfig20.n)), ((0 : Fin silentConfig20.n), (11 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (9 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (10 : Fin silentConfig20.n)), ((1 : Fin silentConfig20.n), (11 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (9 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (10 : Fin silentConfig20.n)), ((2 : Fin silentConfig20.n), (11 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((3 : Fin silentConfig20.n), (11 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((4 : Fin silentConfig20.n), (10 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (9 : Fin silentConfig20.n)), ((5 : Fin silentConfig20.n), (10 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (9 : Fin silentConfig20.n)), ((6 : Fin silentConfig20.n), (11 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (9 : Fin silentConfig20.n)), ((7 : Fin silentConfig20.n), (11 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (9 : Fin silentConfig20.n)), ((8 : Fin silentConfig20.n), (10 : Fin silentConfig20.n)), ((9 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((9 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((9 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((9 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((9 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((9 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((9 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((10 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((10 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((10 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((10 : Fin silentConfig20.n), (4 : Fin silentConfig20.n)), ((10 : Fin silentConfig20.n), (5 : Fin silentConfig20.n)), ((10 : Fin silentConfig20.n), (8 : Fin silentConfig20.n)), ((10 : Fin silentConfig20.n), (11 : Fin silentConfig20.n)), ((11 : Fin silentConfig20.n), (0 : Fin silentConfig20.n)), ((11 : Fin silentConfig20.n), (1 : Fin silentConfig20.n)), ((11 : Fin silentConfig20.n), (2 : Fin silentConfig20.n)), ((11 : Fin silentConfig20.n), (3 : Fin silentConfig20.n)), ((11 : Fin silentConfig20.n), (6 : Fin silentConfig20.n)), ((11 : Fin silentConfig20.n), (7 : Fin silentConfig20.n)), ((11 : Fin silentConfig20.n), (10 : Fin silentConfig20.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 20. -/
def silentTree20_leaf0 : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 3), 1),
    (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5]), 1), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 8]), 1),
    (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 10]), 1), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 9, 11]), 1), (.pos (.contact 0 2), 1),
    (.pos (.contact 0 6), 1), (.pos (.sees 0 3 [4, 9, 11]), 1), (.pos (.sees 3 1 [2, 8]), 1),
    (.pos (.sees 5 5 [6, 7, 10]), 1), (.pos (.hit 0 7), 1), (.pos (.hit 0 8), 1),
    (.pos (.hit 0 10), 1)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 20. -/
def silentTree20_leaf1 : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {0, 5} [0, 1, 6, 7]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.pair 5 6 (none : Option (Fin 12))), 1),
    (.pos (.sees 0 3 [4, 9, 11]), 1), (.pos (.sees 6 1 [2, 8]), 1), (.pos (.sees 6 3 [4, 9, 11]), 1),
    (.pos (.hit 0 8), 1), (.pos (.silent 0 10 [0, 3, 6, 10]), 1)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 20. -/
def silentTree20_leaf2 : List (Row 12 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 8 [0, 2, 5, 8]), 1)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 20. -/
def silentTree20_leaf3 : List (Row 12 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 6, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only pairs of marks as double labels, and lists each of them
among its labels. -/
theorem silentConfig20_plain : silentConfig20.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig20_inj : Function.Injective silentConfig20.lab := by
  decide +kernel

end Erdos151
