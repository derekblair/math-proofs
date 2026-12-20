import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 2 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 2. -/
def silentConfig02 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 5}, {1, 4}, {2, 3}, {4, 5}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 3, 2], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig02_nz : NeZero silentConfig02.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig02_unknowns : silentConfig02.unknownList =
    [((0 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (7 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (8 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (9 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((0 : Fin silentConfig02.n), (11 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (9 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((1 : Fin silentConfig02.n), (11 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (8 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((2 : Fin silentConfig02.n), (11 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (7 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (8 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (9 : Fin silentConfig02.n)), ((3 : Fin silentConfig02.n), (11 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (7 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (8 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (9 : Fin silentConfig02.n)), ((4 : Fin silentConfig02.n), (11 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (7 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (8 : Fin silentConfig02.n)), ((5 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (7 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (9 : Fin silentConfig02.n)), ((6 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((7 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((7 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((7 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((7 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((7 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((7 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((7 : Fin silentConfig02.n), (11 : Fin silentConfig02.n)), ((8 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((8 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((8 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((8 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((8 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((8 : Fin silentConfig02.n), (9 : Fin silentConfig02.n)), ((8 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((9 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((9 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((9 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((9 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((9 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((9 : Fin silentConfig02.n), (8 : Fin silentConfig02.n)), ((9 : Fin silentConfig02.n), (10 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (5 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (6 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (7 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (8 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (9 : Fin silentConfig02.n)), ((10 : Fin silentConfig02.n), (11 : Fin silentConfig02.n)), ((11 : Fin silentConfig02.n), (0 : Fin silentConfig02.n)), ((11 : Fin silentConfig02.n), (1 : Fin silentConfig02.n)), ((11 : Fin silentConfig02.n), (2 : Fin silentConfig02.n)), ((11 : Fin silentConfig02.n), (3 : Fin silentConfig02.n)), ((11 : Fin silentConfig02.n), (4 : Fin silentConfig02.n)), ((11 : Fin silentConfig02.n), (7 : Fin silentConfig02.n)), ((11 : Fin silentConfig02.n), (10 : Fin silentConfig02.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 2. -/
def silentTree02_leaf0 : List (Row 12 × ℤ) :=
  [
    (.pos (.cap 0), 2), (.pos (.cap 1), 1), (.pos (.cap 5), 1),
    (.pos (.paircap 3 4), 2), (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 10]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 8, 11]), 1), (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10]), 1), (.pos (.contact 0 2), 1),
    (.pos (.nosilent 0 7 1 2), 1), (.pos (.sees 0 5 [6, 8, 11]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig02_plain : silentConfig02.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig02_inj : Function.Injective silentConfig02.lab := by
  decide +kernel

end Erdos151
