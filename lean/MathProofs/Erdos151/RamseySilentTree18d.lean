import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 18 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 18. -/
def silentConfig18 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 5}],
   [6, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 2, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig18_nz : NeZero silentConfig18.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig18_unknowns : silentConfig18.unknownList =
    [((0 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (8 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (10 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (11 : Fin silentConfig18.n)), ((0 : Fin silentConfig18.n), (12 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (8 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (10 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (11 : Fin silentConfig18.n)), ((1 : Fin silentConfig18.n), (12 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (10 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (11 : Fin silentConfig18.n)), ((2 : Fin silentConfig18.n), (12 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (8 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((3 : Fin silentConfig18.n), (12 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((4 : Fin silentConfig18.n), (11 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (8 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (10 : Fin silentConfig18.n)), ((5 : Fin silentConfig18.n), (12 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (8 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (10 : Fin silentConfig18.n)), ((6 : Fin silentConfig18.n), (11 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (8 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (10 : Fin silentConfig18.n)), ((7 : Fin silentConfig18.n), (11 : Fin silentConfig18.n)), ((8 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((8 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((8 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((8 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((8 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((8 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((8 : Fin silentConfig18.n), (11 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (10 : Fin silentConfig18.n)), ((9 : Fin silentConfig18.n), (12 : Fin silentConfig18.n)), ((10 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((10 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((10 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((10 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((10 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((10 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((10 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (4 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (6 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (7 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (8 : Fin silentConfig18.n)), ((11 : Fin silentConfig18.n), (12 : Fin silentConfig18.n)), ((12 : Fin silentConfig18.n), (0 : Fin silentConfig18.n)), ((12 : Fin silentConfig18.n), (1 : Fin silentConfig18.n)), ((12 : Fin silentConfig18.n), (2 : Fin silentConfig18.n)), ((12 : Fin silentConfig18.n), (3 : Fin silentConfig18.n)), ((12 : Fin silentConfig18.n), (5 : Fin silentConfig18.n)), ((12 : Fin silentConfig18.n), (9 : Fin silentConfig18.n)), ((12 : Fin silentConfig18.n), (11 : Fin silentConfig18.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 18. -/
def silentTree18_leaf0 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 3), (.pos (.cap 2), 1), (.pos (.cap 3), 2),
    (.pos (.cap 6), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7]), 1), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 7]), 1),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 1),
    (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 10, 12]), 1), (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1),
    (.pos (.sees 0 3 [4, 8, 10, 12]), 1), (.pos (.sees 0 4 [5, 9, 11]), 1), (.pos (.sees 3 0 [1, 7]), 1),
    (.pos (.sees 3 1 [2, 8, 9]), 1), (.pos (.sees 6 1 [2, 8, 9]), 1), (.pos (.sees 6 4 [5, 9, 11]), 1),
    (.pos (.hit 0 7), 1), (.pos (.hit 0 8), 1), (.pos (.hit 0 9), 1)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 18. -/
def silentTree18_leaf1 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 1), (.pos (.cap 5), 1), (.pos (.floor {2, 4} [0, 3, 5, 11]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 6), 1), (.pos (.pair 5 6 (none : Option (Fin 13))), 1),
    (.pos (.sees 0 3 [4, 8, 10, 12]), 1), (.pos (.sees 5 0 [1, 7]), 1), (.pos (.sees 5 3 [4, 8, 10, 12]), 1),
    (.pos (.hit 0 7), 1), (.pos (.silent 0 9 [0, 2, 5, 9]), 1)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 18. -/
def silentTree18_leaf2 : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 2), (.pos (.cap 0), 9), (.pos (.cap 1), 2),
    (.pos (.cap 2), 2), (.pos (.cap 3), 2), (.pos (.cap 4), 4),
    (.pos (.cap 5), 4), (.pos (.cap 6), 4), (.pos (.cap 7), 2),
    (.pos (.cap 12), 2), (.pos (.paircap 8 11), 2), (.pos (.paircap 9 10), 2),
    (.pos (.paircap 9 12), 2), (.pos (.floor {1, 4} [0, 2, 5, 9]), 2), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7]), 2),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 2), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 2),
    (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 7, 12]), 2), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 8, 9, 12]), 2), (.pos (.contact 0 1), 5),
    (.pos (.contact 0 2), 1), (.pos (.contact 0 3), 1), (.pos (.pair 2 3 (none : Option (Fin 13))), 2),
    (.pos (.sees 0 2 [3, 10, 11]), 2), (.pos (.sees 0 3 [4, 8, 10, 12]), 1), (.pos (.sees 0 4 [5, 9, 11]), 1),
    (.pos (.sees 0 5 [6, 7, 12]), 1), (.pos (.sees 3 0 [1, 7]), 2), (.pos (.sees 4 0 [1, 7]), 2),
    (.pos (.sees 5 0 [1, 7]), 2), (.pos (.hit 0 7), 4), (.pos (.silent 0 8 [0, 2, 4, 8]), 2)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 18. -/
def silentTree18_leaf3 : List (Row 13 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 6, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig18_plain : silentConfig18.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig18_inj : Function.Injective silentConfig18.lab := by
  decide +kernel

end Erdos151
