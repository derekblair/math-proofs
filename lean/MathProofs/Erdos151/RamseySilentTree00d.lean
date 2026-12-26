import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 0 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 0. -/
def silentConfig00 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 2], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig00_nz : NeZero silentConfig00.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig00_unknowns : silentConfig00.unknownList =
    [((0 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (12 : Fin silentConfig00.n)), ((0 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (12 : Fin silentConfig00.n)), ((1 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (12 : Fin silentConfig00.n)), ((2 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((3 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((4 : Fin silentConfig00.n), (12 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((5 : Fin silentConfig00.n), (12 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((6 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (12 : Fin silentConfig00.n)), ((7 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((8 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (10 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (11 : Fin silentConfig00.n)), ((9 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((10 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((11 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((12 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((12 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((12 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((12 : Fin silentConfig00.n), (4 : Fin silentConfig00.n)), ((12 : Fin silentConfig00.n), (5 : Fin silentConfig00.n)), ((12 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((12 : Fin silentConfig00.n), (13 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (0 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (1 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (2 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (3 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (6 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (7 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (8 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (9 : Fin silentConfig00.n)), ((13 : Fin silentConfig00.n), (12 : Fin silentConfig00.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 0. -/
def silentTree00_leaf0 : List (Row 14 × ℤ) :=
  [
    (.pos (.total), 39964), (.pos (.cap 0), 619444), (.pos (.cap 1), 109901),
    (.pos (.cap 2), 109901), (.pos (.cap 3), 249775), (.pos (.cap 4), 249775),
    (.pos (.cap 5), 249775), (.pos (.cap 6), 229793), (.pos (.cap 7), 39964),
    (.pos (.cap 8), 79928), (.pos (.cap 9), 79928), (.pos (.cap 12), 39964),
    (.pos (.floor {0, 1} [0, 1, 2, 7]), 29973), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 8, 9]), 149865), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 29973),
    (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 11]), 29973), (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 12]), 29973), (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 13]), 29973),
    (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 10]), 29973), (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 11]), 29973), (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9, 12]), 29973),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 13]), 29973), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 13]), 209811), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 109901),
    (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12]), 109901), (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 13]), 109901), (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 10, 12]), 39964),
    (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 8, 11, 12]), 39964), (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 8, 13]), 39964), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 10, 12]), 39964),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 9, 11, 12]), 39964), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 13]), 39964), (.pos (.contact 0 1), 269757),
    (.pos (.contact 0 2), 269757), (.pos (.contact 0 4), 59946), (.pos (.contact 0 5), 59946),
    (.pos (.nosilent 0 7 1 2), 439604), (.pos (.pair 1 3 (none : Option (Fin 14))), 49955), (.pos (.pair 1 4 (none : Option (Fin 14))), 79928),
    (.pos (.pair 1 5 (none : Option (Fin 14))), 29973), (.pos (.pair 2 4 (none : Option (Fin 14))), 29973), (.pos (.pair 2 5 (none : Option (Fin 14))), 79928),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 59946), (.pos (.sees 0 3 [4, 10, 13]), 59946), (.pos (.sees 0 4 [5, 11, 13]), 59946),
    (.pos (.sees 0 5 [6, 8, 9, 12]), 29973), (.pos (.sees 3 0 [1, 7, 8]), 99910), (.pos (.sees 3 1 [2, 7, 9]), 149865),
    (.pos (.sees 4 0 [1, 7, 8]), 99910), (.pos (.sees 4 1 [2, 7, 9]), 149865), (.pos (.sees 4 5 [6, 8, 9, 12]), 59946),
    (.pos (.sees 5 0 [1, 7, 8]), 149865), (.pos (.sees 5 1 [2, 7, 9]), 99910), (.pos (.sees 5 5 [6, 8, 9, 12]), 59946),
    (.pos (.sees 7 5 [6, 8, 9, 12]), 39964), (.pos (.hit 0 8), 329703), (.pos (.hit 0 9), 329703)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 0. -/
def silentTree00_leaf1 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 6), (.pos (.cap 2), 2), (.pos (.cap 4), 2),
    (.pos (.cap 6), 2), (.pos (.floor {0, 1} [0, 1, 2, 7]), 2), (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 8]), 2),
    (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 13]), 2), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 2), (.pos (.contact 0 1), 2),
    (.pos (.contact 0 3), 1), (.pos (.contact 0 4), 1), (.pos (.contact 0 5), 1),
    (.pos (.nosilent 0 7 1 2), 4), (.pos (.sees 0 2 [3, 10, 11, 12]), 3), (.pos (.sees 0 3 [4, 10, 13]), 1),
    (.pos (.sees 0 4 [5, 11, 13]), 3), (.pos (.sees 2 2 [3, 10, 11, 12]), 2), (.pos (.sees 4 1 [2, 7, 9]), 2),
    (.pos (.sees 6 4 [5, 11, 13]), 2), (.pos (.sees 8 1 [2, 7, 9]), 2), (.pos (.sees 11 3 [4, 10, 13]), 2),
    (.pos (.hit 0 8), 4), (.pos (.silent 0 9 [0, 2, 6, 9]), 4)
  ]

/-- The rows and integer multipliers of leaf 2 of configuration 0. -/
def silentTree00_leaf2 : List (Row 14 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 4), 1), (.pos (.cap 6), 1),
    (.pos (.floor {3, 4} [0, 4, 5, 13]), 1), (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 12]), 1),
    (.pos (.contact 0 1), 1), (.pos (.contact 0 2), 1), (.pos (.nosilent 0 7 1 2), 2),
    (.pos (.sees 0 2 [3, 10, 11, 12]), 1), (.pos (.sees 0 4 [5, 11, 13]), 1), (.pos (.sees 4 0 [1, 7, 8]), 1),
    (.pos (.sees 6 4 [5, 11, 13]), 1), (.pos (.sees 11 3 [4, 10, 13]), 1), (.pos (.silent 0 8 [0, 1, 6, 8]), 1)
  ]

/-- The rows and integer multipliers of leaf 3 of configuration 0. -/
def silentTree00_leaf3 : List (Row 14 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 2, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig00_plain : silentConfig00.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig00_inj : Function.Injective silentConfig00.lab := by
  decide +kernel

end Erdos151
