import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 16 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 16. -/
def silentConfig16 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {2, 5}, {3, 4}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig16_nz : NeZero silentConfig16.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig16_unknowns : silentConfig16.unknownList =
    [((0 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (11 : Fin silentConfig16.n)), ((0 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (11 : Fin silentConfig16.n)), ((1 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (11 : Fin silentConfig16.n)), ((2 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((3 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((4 : Fin silentConfig16.n), (11 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((5 : Fin silentConfig16.n), (11 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((6 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((7 : Fin silentConfig16.n), (11 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((8 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((9 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((10 : Fin silentConfig16.n), (11 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (4 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (5 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (7 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (10 : Fin silentConfig16.n)), ((11 : Fin silentConfig16.n), (12 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (0 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (1 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (2 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (3 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (6 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (8 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (9 : Fin silentConfig16.n)), ((12 : Fin silentConfig16.n), (11 : Fin silentConfig16.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 16. -/
def silentTree16_leaf0 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 5), (.pos (.cap 2), 2), (.pos (.cap 3), 1),
    (.pos (.cap 4), 1), (.pos (.cap 5), 2), (.pos (.cap 6), 2),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8]), 1), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 12]), 2), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 10]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 1),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12]), 1), (.pos (.floor {0, 1, 4, 5} [0, 1, 2, 5, 6, 7, 8]), 1), (.pos (.contact 0 1), 3),
    (.pos (.sees 0 2 [3, 9, 11]), 2), (.pos (.sees 0 3 [4, 10, 12]), 2), (.pos (.sees 2 0 [1, 7, 8]), 1),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 3 [4, 10, 12]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 4 2 [3, 9, 11]), 1), (.pos (.sees 5 2 [3, 9, 11]), 1), (.pos (.sees 6 3 [4, 10, 12]), 1),
    (.pos (.hit 0 7), 3), (.pos (.hit 0 8), 3)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 16. -/
def silentTree16_leaf1 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 6), 1), (.pos (.floor {2, 5} [0, 3, 6, 11]), 1),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 5), 1), (.pos (.pair 4 6 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 3 [4, 10, 12]), 1), (.pos (.sees 6 1 [2, 9, 10]), 1), (.pos (.sees 6 4 [5, 7, 12]), 1),
    (.pos (.hit 0 7), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 16. -/
def silentTree16_leaf2 : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 11), (.pos (.cap 1), 4),
    (.pos (.cap 2), 2), (.pos (.cap 3), 4), (.pos (.cap 4), 2),
    (.pos (.cap 5), 5), (.pos (.cap 6), 2), (.pos (.cap 8), 1),
    (.pos (.cap 9), 1), (.pos (.cap 11), 1), (.pos (.cap 12), 1),
    (.pos (.paircap 7 9), 1), (.pos (.paircap 7 10), 2), (.pos (.paircap 7 11), 1),
    (.pos (.paircap 8 10), 1), (.pos (.paircap 10 11), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8]), 1),
    (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 11]), 3), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 11]), 1),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 12]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 12]), 3), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12]), 1),
    (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 9, 10]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 5),
    (.pos (.contact 0 3), 2), (.pos (.pair 1 2 (none : Option (Fin 13))), 2), (.pos (.pair 1 3 (none : Option (Fin 13))), 2),
    (.pos (.pair 1 4 (none : Option (Fin 13))), 2), (.pos (.pair 3 5 (none : Option (Fin 13))), 2), (.pos (.sees 0 2 [3, 9, 11]), 1),
    (.pos (.sees 0 3 [4, 10, 12]), 5), (.pos (.sees 0 5 [6, 8, 11]), 5), (.pos (.sees 1 3 [4, 10, 12]), 1),
    (.pos (.sees 4 5 [6, 8, 11]), 1), (.pos (.sees 5 1 [2, 9, 10]), 2), (.pos (.sees 5 5 [6, 8, 11]), 4),
    (.pos (.silent 0 7 [0, 1, 5, 7]), 7)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig16_plain : silentConfig16.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig16_inj : Function.Injective silentConfig16.lab := by
  decide +kernel

end Erdos151
