import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 8 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels, the sizes of their classes and the ordered edge total of
configuration 8. -/
def silentConfig08 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 4}, {0, 5}, {1, 4}, {1, 5}, {2, 3}, {4, 5}],
   [6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 3, 1], 264⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig08_nz : NeZero silentConfig08.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig08_unknowns : silentConfig08.unknownList =
    [((0 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (7 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (8 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (9 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (10 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((0 : Fin silentConfig08.n), (12 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (9 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (10 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((1 : Fin silentConfig08.n), (12 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (7 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (8 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((2 : Fin silentConfig08.n), (12 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (7 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (8 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (9 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (10 : Fin silentConfig08.n)), ((3 : Fin silentConfig08.n), (12 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (7 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (8 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (9 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (10 : Fin silentConfig08.n)), ((4 : Fin silentConfig08.n), (12 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (8 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (10 : Fin silentConfig08.n)), ((5 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (7 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (9 : Fin silentConfig08.n)), ((6 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((7 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((7 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((7 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((7 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((7 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((7 : Fin silentConfig08.n), (10 : Fin silentConfig08.n)), ((7 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((8 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((8 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((8 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((8 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((8 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((8 : Fin silentConfig08.n), (9 : Fin silentConfig08.n)), ((8 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((9 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((9 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((9 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((9 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((9 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((9 : Fin silentConfig08.n), (8 : Fin silentConfig08.n)), ((9 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((10 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((10 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((10 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((10 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((10 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((10 : Fin silentConfig08.n), (7 : Fin silentConfig08.n)), ((10 : Fin silentConfig08.n), (11 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (5 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (6 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (7 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (8 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (9 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (10 : Fin silentConfig08.n)), ((11 : Fin silentConfig08.n), (12 : Fin silentConfig08.n)), ((12 : Fin silentConfig08.n), (0 : Fin silentConfig08.n)), ((12 : Fin silentConfig08.n), (1 : Fin silentConfig08.n)), ((12 : Fin silentConfig08.n), (2 : Fin silentConfig08.n)), ((12 : Fin silentConfig08.n), (3 : Fin silentConfig08.n)), ((12 : Fin silentConfig08.n), (4 : Fin silentConfig08.n)), ((12 : Fin silentConfig08.n), (11 : Fin silentConfig08.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 8. -/
def silentTree08_leaf0 : List (Row 13 × ℤ) :=
  [
    (.pos (.cap 0), 4), (.pos (.cap 1), 1), (.pos (.cap 2), 1),
    (.pos (.cap 5), 1), (.pos (.cap 6), 1), (.pos (.paircap 3 4), 4),
    (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 9]), 1), (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 8, 10]), 1), (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 11]), 1),
    (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 7, 8, 12]), 1), (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 11]), 1), (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10, 12]), 1),
    (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11]), 1), (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11]), 1), (.pos (.contact 0 1), 1),
    (.pos (.contact 0 2), 1), (.pos (.sees 0 4 [5, 7, 9, 12]), 1), (.pos (.sees 0 5 [6, 8, 10, 12]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only the blank, singletons and labels of at least two marks, and
gives a positive size to every class. -/
theorem silentConfig08_plain : silentConfig08.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig08_inj : Function.Injective silentConfig08.lab := by
  decide +kernel

end Erdos151
