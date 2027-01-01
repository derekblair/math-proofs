import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 12 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 12. -/
def silentConfig12 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 5}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 4}],
   [6, 4, 4, 3, 3, 3, 3, 2, 1, 1, 2, 1, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig12_nz : NeZero silentConfig12.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig12_unknowns : silentConfig12.unknownList =
    [((0 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (8 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (9 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (11 : Fin silentConfig12.n)), ((0 : Fin silentConfig12.n), (12 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (8 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (9 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (11 : Fin silentConfig12.n)), ((1 : Fin silentConfig12.n), (12 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (11 : Fin silentConfig12.n)), ((2 : Fin silentConfig12.n), (12 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (8 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (9 : Fin silentConfig12.n)), ((3 : Fin silentConfig12.n), (12 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (8 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (9 : Fin silentConfig12.n)), ((4 : Fin silentConfig12.n), (11 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (9 : Fin silentConfig12.n)), ((5 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (8 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (11 : Fin silentConfig12.n)), ((6 : Fin silentConfig12.n), (12 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (8 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (11 : Fin silentConfig12.n)), ((7 : Fin silentConfig12.n), (12 : Fin silentConfig12.n)), ((8 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((8 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((8 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((8 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((8 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((8 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((8 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (10 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (11 : Fin silentConfig12.n)), ((9 : Fin silentConfig12.n), (12 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (5 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (8 : Fin silentConfig12.n)), ((10 : Fin silentConfig12.n), (9 : Fin silentConfig12.n)), ((11 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((11 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((11 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((11 : Fin silentConfig12.n), (4 : Fin silentConfig12.n)), ((11 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((11 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((11 : Fin silentConfig12.n), (9 : Fin silentConfig12.n)), ((12 : Fin silentConfig12.n), (0 : Fin silentConfig12.n)), ((12 : Fin silentConfig12.n), (1 : Fin silentConfig12.n)), ((12 : Fin silentConfig12.n), (2 : Fin silentConfig12.n)), ((12 : Fin silentConfig12.n), (3 : Fin silentConfig12.n)), ((12 : Fin silentConfig12.n), (6 : Fin silentConfig12.n)), ((12 : Fin silentConfig12.n), (7 : Fin silentConfig12.n)), ((12 : Fin silentConfig12.n), (9 : Fin silentConfig12.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 12. -/
def silentTree12_leaf0 : List (Row 13 × ℤ) :=
  [
    (.pos (.total), 40000), (.pos (.cap 0), 320001), (.pos (.cap 1), 40000),
    (.pos (.cap 2), 90000), (.pos (.cap 3), 120000), (.pos (.cap 4), 90000),
    (.pos (.cap 5), 110000), (.pos (.cap 6), 220000), (.pos (.cap 7), 40000),
    (.pos (.cap 9), 90000), (.pos (.cap 11), 30000), (.pos (.paircap 8 10), 40000),
    (.pos (.floor {0, 5} [0, 1, 6, 7]), 100000), (.pos (.floor {1, 4} [0, 2, 5, 8]), 30000), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 9]), 90000),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11, 12]), 70000), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10]), 50000), (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11]), 10000),
    (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12]), 40000), (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 7, 11]), 30000), (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 10]), 50000),
    (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 9, 11]), 80000), (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 8, 9, 12]), 50000), (.pos (.contact 0 1), 100000),
    (.pos (.contact 0 2), 70000), (.pos (.contact 0 3), 55000), (.pos (.contact 0 4), 55000),
    (.pos (.contact 0 5), 15000), (.pos (.pair 1 3 (none : Option (Fin 13))), 40000), (.pos (.pair 1 4 (none : Option (Fin 13))), 40000),
    (.pos (.pair 1 5 (none : Option (Fin 13))), 30000), (.pos (.pair 2 3 (none : Option (Fin 13))), 40000), (.pos (.pair 2 4 (none : Option (Fin 13))), 40000),
    (.pos (.sees 0 2 [3, 10, 11]), 55000), (.pos (.sees 0 3 [4, 10, 12]), 55000), (.pos (.sees 0 4 [5, 8, 11, 12]), 65000),
    (.pos (.sees 3 0 [1, 7]), 50000), (.pos (.sees 3 5 [6, 7, 9]), 40000), (.pos (.sees 4 0 [1, 7]), 50000),
    (.pos (.sees 4 5 [6, 7, 9]), 40000), (.pos (.sees 5 0 [1, 7]), 50000), (.pos (.sees 5 5 [6, 7, 9]), 30000),
    (.pos (.sees 6 2 [3, 10, 11]), 40000), (.pos (.sees 6 3 [4, 10, 12]), 40000), (.pos (.sees 6 4 [5, 8, 11, 12]), 50000),
    (.pos (.sees 11 3 [4, 10, 12]), 10000), (.pos (.sees 12 2 [3, 10, 11]), 10000), (.pos (.hit 0 7), 100000)
  ]

/-- The rows and integer multipliers of leaf 1 of configuration 12. -/
def silentTree12_leaf1 : List (Row 13 × ℤ) :=
  [
    (.pos (.impossibleSilent 0 7 [0, 1, 6, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig12_plain : silentConfig12.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig12_inj : Function.Injective silentConfig12.lab := by
  decide +kernel

end Erdos151
