import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 4 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 4. -/
def silentConfig04 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 3}, {2, 5}, {3, 4}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig04_nz : NeZero silentConfig04.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig04_unknowns : silentConfig04.unknownList =
    [((0 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (11 : Fin silentConfig04.n)), ((0 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (11 : Fin silentConfig04.n)), ((1 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (11 : Fin silentConfig04.n)), ((2 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((3 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((4 : Fin silentConfig04.n), (11 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((5 : Fin silentConfig04.n), (11 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((6 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (11 : Fin silentConfig04.n)), ((7 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((8 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (10 : Fin silentConfig04.n)), ((9 : Fin silentConfig04.n), (11 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((10 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (4 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (5 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (9 : Fin silentConfig04.n)), ((11 : Fin silentConfig04.n), (12 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (0 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (1 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (2 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (3 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (6 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (7 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (8 : Fin silentConfig04.n)), ((12 : Fin silentConfig04.n), (11 : Fin silentConfig04.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 4. -/
def silentTree04_leaf0 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 4), 2),
    (.pos (.cap 6), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 12]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12]), 1),
    (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 10, 11]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 2), (.pos (.sees 0 2 [3, 10, 11]), 1), (.pos (.sees 0 4 [5, 9, 12]), 1),
    (.pos (.sees 4 0 [1, 7, 8]), 1), (.pos (.sees 4 1 [2, 7, 9]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1),
    (.pos (.sees 6 4 [5, 9, 12]), 1), (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 1)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 4. -/
def silentTree04_leaf1 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {3, 4} [0, 4, 5, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 6), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 5 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 2 [3, 10, 11]), 1), (.pos (.sees 5 0 [1, 7, 8]), 1),
    (.pos (.sees 5 2 [3, 10, 11]), 1), (.pos (.hit 0 8), 1), (.pos (.silent 0 9 [0, 2, 5, 9]), 1)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 4. -/
def silentTree04_leaf2 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.nosilent 0 7 1 2), 1),
    (.pos (.pair 5 6 (none : Option (Fin 13))), 1), (.pos (.sees 0 3 [4, 10, 12]), 1), (.pos (.sees 6 1 [2, 7, 9]), 1),
    (.pos (.sees 6 3 [4, 10, 12]), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 4. -/
def silentTree04_leaf3 : List (Row 13 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 2, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig04_plain : silentConfig04.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig04_inj : Function.Injective silentConfig04.lab := by
  decide +kernel

end Erdos151
