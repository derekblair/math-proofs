import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 17 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 17. -/
def silentConfig17 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 4}],
   [6, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig17_nz : NeZero silentConfig17.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig17_unknowns : silentConfig17.unknownList =
    [((0 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (10 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (11 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (12 : Fin silentConfig17.n)), ((0 : Fin silentConfig17.n), (13 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (10 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (11 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (12 : Fin silentConfig17.n)), ((1 : Fin silentConfig17.n), (13 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (10 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (11 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (12 : Fin silentConfig17.n)), ((2 : Fin silentConfig17.n), (13 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((3 : Fin silentConfig17.n), (13 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (11 : Fin silentConfig17.n)), ((4 : Fin silentConfig17.n), (12 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (10 : Fin silentConfig17.n)), ((5 : Fin silentConfig17.n), (12 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (10 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (11 : Fin silentConfig17.n)), ((6 : Fin silentConfig17.n), (13 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (10 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (11 : Fin silentConfig17.n)), ((7 : Fin silentConfig17.n), (13 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (11 : Fin silentConfig17.n)), ((8 : Fin silentConfig17.n), (12 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (10 : Fin silentConfig17.n)), ((9 : Fin silentConfig17.n), (12 : Fin silentConfig17.n)), ((10 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((10 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((10 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((10 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((10 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((10 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((10 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((11 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((11 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((11 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((11 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((11 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((11 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((11 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (4 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (5 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (8 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (9 : Fin silentConfig17.n)), ((12 : Fin silentConfig17.n), (13 : Fin silentConfig17.n)), ((13 : Fin silentConfig17.n), (0 : Fin silentConfig17.n)), ((13 : Fin silentConfig17.n), (1 : Fin silentConfig17.n)), ((13 : Fin silentConfig17.n), (2 : Fin silentConfig17.n)), ((13 : Fin silentConfig17.n), (3 : Fin silentConfig17.n)), ((13 : Fin silentConfig17.n), (6 : Fin silentConfig17.n)), ((13 : Fin silentConfig17.n), (7 : Fin silentConfig17.n)), ((13 : Fin silentConfig17.n), (12 : Fin silentConfig17.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 17. -/
def silentTree17_leaf0 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 4), (.pos (.cap 0), 22), (.pos (.cap 1), 4),
    (.pos (.cap 2), 4), (.pos (.cap 3), 4), (.pos (.cap 4), 8),
    (.pos (.cap 5), 8), (.pos (.cap 6), 15), (.pos (.cap 7), 4),
    (.pos (.cap 12), 3), (.pos (.cap 13), 4), (.pos (.paircap 8 11), 4),
    (.pos (.paircap 8 12), 1), (.pos (.paircap 9 10), 4), (.pos (.paircap 9 12), 1),
    (.pos (.floor {0, 5} [0, 1, 6, 7]), 4), (.pos (.floor {1, 3} [0, 2, 4, 8]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7]), 2), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 12]), 1), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 7]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7]), 1), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 12]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9, 13]), 4),
    (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8]), 3), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 3), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 13]), 1),
    (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 4), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 4), (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 7, 12]), 2),
    (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 13]), 4), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 13]), 3), (.pos (.contact 0 1), 7),
    (.pos (.contact 0 2), 5), (.pos (.contact 0 3), 1), (.pos (.pair 2 3 (none : Option (Fin 14))), 1),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 5), (.pos (.sees 0 3 [4, 8, 10, 13]), 5), (.pos (.sees 0 4 [5, 9, 11, 13]), 5),
    (.pos (.sees 3 0 [1, 7]), 1), (.pos (.sees 4 0 [1, 7]), 3), (.pos (.sees 5 0 [1, 7]), 3),
    (.pos (.sees 6 1 [2, 8, 9]), 4), (.pos (.sees 6 3 [4, 8, 10, 13]), 4), (.pos (.sees 6 4 [5, 9, 11, 13]), 4),
    (.pos (.hit 0 7), 7), (.pos (.hit 0 8), 5)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 17. -/
def silentTree17_leaf1 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 16), (.pos (.cap 1), 2),
    (.pos (.cap 2), 5), (.pos (.cap 3), 2), (.pos (.cap 4), 4),
    (.pos (.cap 5), 4), (.pos (.cap 6), 10), (.pos (.cap 7), 2),
    (.pos (.cap 12), 2), (.pos (.cap 13), 2), (.pos (.paircap 8 11), 2),
    (.pos (.paircap 9 10), 2), (.pos (.floor {0, 5} [0, 1, 6, 7]), 1), (.pos (.floor {1, 4} [0, 2, 5, 9]), 1),
    (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7]), 5), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7, 12]), 2), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 12]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9, 13]), 2), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9]), 4), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 2),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 2), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 13]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 13]), 2),
    (.pos (.contact 0 1), 6), (.pos (.contact 0 3), 1), (.pos (.contact 0 6), 1),
    (.pos (.pair 4 6 (none : Option (Fin 14))), 2), (.pos (.sees 0 2 [3, 10, 11, 12]), 5), (.pos (.sees 0 3 [4, 8, 10, 13]), 5),
    (.pos (.sees 0 4 [5, 9, 11, 13]), 5), (.pos (.sees 0 5 [6, 7, 12]), 1), (.pos (.sees 2 2 [3, 10, 11, 12]), 3),
    (.pos (.sees 4 0 [1, 7]), 2), (.pos (.sees 5 0 [1, 7]), 2), (.pos (.sees 6 1 [2, 8, 9]), 2),
    (.pos (.sees 6 3 [4, 8, 10, 13]), 4), (.pos (.sees 6 4 [5, 9, 11, 13]), 2), (.pos (.sees 13 1 [2, 8, 9]), 3),
    (.pos (.hit 0 7), 5), (.pos (.silent 0 8 [0, 2, 4, 8]), 5)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 17. -/
def silentTree17_leaf2 : List (Row 14 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 6, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig17_plain : silentConfig17.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig17_inj : Function.Injective silentConfig17.lab := by
  decide +kernel

end Erdos151
