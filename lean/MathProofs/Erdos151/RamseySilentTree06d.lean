import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 6 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels and double labels of configuration 6. -/
def silentConfig06 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 4}, {2, 5}, {3, 4}, {3, 5}],
   [{0, 1}, {0, 1}, {2, 4}, {2, 5}, {2, 5}, {3, 4}, {3, 4}, {3, 5}]⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig06_nz : NeZero silentConfig06.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig06_unknowns : silentConfig06.unknownList =
    [((0 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (8 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (9 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (10 : Fin silentConfig06.n)), ((0 : Fin silentConfig06.n), (11 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (8 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (9 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (10 : Fin silentConfig06.n)), ((1 : Fin silentConfig06.n), (11 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (8 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (9 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (10 : Fin silentConfig06.n)), ((2 : Fin silentConfig06.n), (11 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (10 : Fin silentConfig06.n)), ((3 : Fin silentConfig06.n), (11 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (8 : Fin silentConfig06.n)), ((4 : Fin silentConfig06.n), (9 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (9 : Fin silentConfig06.n)), ((5 : Fin silentConfig06.n), (11 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (8 : Fin silentConfig06.n)), ((6 : Fin silentConfig06.n), (10 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (8 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (9 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (10 : Fin silentConfig06.n)), ((7 : Fin silentConfig06.n), (11 : Fin silentConfig06.n)), ((8 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((8 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((8 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((8 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((8 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((8 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((8 : Fin silentConfig06.n), (11 : Fin silentConfig06.n)), ((9 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((9 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((9 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((9 : Fin silentConfig06.n), (4 : Fin silentConfig06.n)), ((9 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((9 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((9 : Fin silentConfig06.n), (10 : Fin silentConfig06.n)), ((10 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((10 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((10 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((10 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((10 : Fin silentConfig06.n), (6 : Fin silentConfig06.n)), ((10 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((10 : Fin silentConfig06.n), (9 : Fin silentConfig06.n)), ((11 : Fin silentConfig06.n), (0 : Fin silentConfig06.n)), ((11 : Fin silentConfig06.n), (1 : Fin silentConfig06.n)), ((11 : Fin silentConfig06.n), (2 : Fin silentConfig06.n)), ((11 : Fin silentConfig06.n), (3 : Fin silentConfig06.n)), ((11 : Fin silentConfig06.n), (5 : Fin silentConfig06.n)), ((11 : Fin silentConfig06.n), (7 : Fin silentConfig06.n)), ((11 : Fin silentConfig06.n), (8 : Fin silentConfig06.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 6. -/
def silentTree06_leaf0 : List (Row 12 × ℤ) :=
  [
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only pairs of marks as double labels, and lists each of them
among its labels. -/
theorem silentConfig06_plain : silentConfig06.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig06_inj : Function.Injective silentConfig06.lab := by
  decide +kernel

end Erdos151
