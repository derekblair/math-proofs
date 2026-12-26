import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 14 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 14. -/
def silentConfig14 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {2, 3}, {4, 5}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig14_nz : NeZero silentConfig14.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig14_unknowns : silentConfig14.unknownList =
    [((0 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (11 : Fin silentConfig14.n)), ((0 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (11 : Fin silentConfig14.n)), ((1 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (11 : Fin silentConfig14.n)), ((2 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((3 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((4 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((5 : Fin silentConfig14.n), (11 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((6 : Fin silentConfig14.n), (11 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((7 : Fin silentConfig14.n), (11 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((8 : Fin silentConfig14.n), (11 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((9 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((10 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (5 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (6 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (7 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (8 : Fin silentConfig14.n)), ((11 : Fin silentConfig14.n), (12 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (0 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (1 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (2 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (3 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (4 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (9 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (10 : Fin silentConfig14.n)), ((12 : Fin silentConfig14.n), (11 : Fin silentConfig14.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 14. -/
def silentTree14_leaf0 : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 6), (.pos (.cap 0), 18), (.pos (.cap 1), 4),
    (.pos (.cap 2), 10), (.pos (.cap 3), 12), (.pos (.cap 4), 14),
    (.pos (.cap 5), 6), (.pos (.cap 6), 6), (.pos (.cap 9), 4),
    (.pos (.cap 10), 6), (.pos (.cap 11), 8), (.pos (.cap 12), 2),
    (.pos (.paircap 7 9), 3), (.pos (.paircap 7 10), 1), (.pos (.paircap 8 9), 3),
    (.pos (.paircap 8 10), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 12), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 2), (.pos (.floor {0, 1, 2, 4} [0, 1, 2, 3, 5, 7, 9]), 1), (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 8, 9]), 1),
    (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 10]), 1), (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 8, 10]), 1), (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 7, 11]), 2),
    (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 11]), 2), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 12]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12]), 4),
    (.pos (.contact 0 1), 8), (.pos (.contact 0 5), 4), (.pos (.pair 1 2 (none : Option (Fin 13))), 4),
    (.pos (.pair 1 3 (none : Option (Fin 13))), 3), (.pos (.pair 1 4 (none : Option (Fin 13))), 1), (.pos (.pair 2 6 (none : Option (Fin 13))), 2),
    (.pos (.pair 3 6 (none : Option (Fin 13))), 2), (.pos (.pair 4 6 (none : Option (Fin 13))), 2), (.pos (.sees 0 5 [6, 8, 12]), 8),
    (.pos (.sees 1 3 [4, 10, 11]), 2), (.pos (.sees 2 4 [5, 7, 12]), 2), (.pos (.sees 2 5 [6, 8, 12]), 2),
    (.pos (.sees 3 0 [1, 7, 8]), 1), (.pos (.sees 3 4 [5, 7, 12]), 2), (.pos (.sees 3 5 [6, 8, 12]), 2),
    (.pos (.sees 4 0 [1, 7, 8]), 3), (.pos (.sees 4 4 [5, 7, 12]), 2), (.pos (.sees 4 5 [6, 8, 12]), 2),
    (.pos (.sees 5 2 [3, 9, 11]), 1), (.pos (.sees 5 3 [4, 10, 11]), 1), (.pos (.sees 6 1 [2, 9, 10]), 2),
    (.pos (.sees 6 2 [3, 9, 11]), 1), (.pos (.sees 6 3 [4, 10, 11]), 1), (.pos (.hit 0 7), 8)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 14. -/
def silentTree14_leaf1 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 12), (.pos (.cap 2), 3), (.pos (.cap 3), 3),
    (.pos (.cap 4), 3), (.pos (.cap 5), 9), (.pos (.cap 6), 2),
    (.pos (.cap 12), 2), (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8, 12]), 2), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 10, 11]), 3),
    (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9]), 1), (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11]), 1), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12]), 1), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12]), 1),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 12]), 2), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 12]), 2), (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12]), 2),
    (.pos (.contact 0 1), 3), (.pos (.contact 0 2), 5), (.pos (.contact 0 4), 4),
    (.pos (.pair 2 5 (none : Option (Fin 13))), 2), (.pos (.pair 3 5 (none : Option (Fin 13))), 2), (.pos (.pair 4 5 (none : Option (Fin 13))), 2),
    (.pos (.sees 0 2 [3, 9, 11]), 5), (.pos (.sees 0 3 [4, 10, 11]), 1), (.pos (.sees 0 5 [6, 8, 12]), 3),
    (.pos (.sees 2 0 [1, 7, 8]), 3), (.pos (.sees 3 0 [1, 7, 8]), 3), (.pos (.sees 4 0 [1, 7, 8]), 3),
    (.pos (.sees 5 1 [2, 9, 10]), 3), (.pos (.sees 5 2 [3, 9, 11]), 3), (.pos (.sees 5 3 [4, 10, 11]), 3),
    (.pos (.sees 8 4 [5, 7, 12]), 7), (.pos (.silent 0 7 [0, 1, 5, 7]), 7)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig14_plain : silentConfig14.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig14_inj : Function.Injective silentConfig14.lab := by
  decide +kernel

end Erdos151
