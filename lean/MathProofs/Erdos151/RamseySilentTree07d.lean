import MathProofs.Erdos151.RamseyClassRows

/-! Configuration 7 of the double labels at (6, 20, 36) with 132 edges.
The labels are referred to by their positions in `labels`: the blank, the
six singletons and the distinct double labels. This file holds the
configuration, its unknowns and the rows of every leaf of its tree. -/

open Erdos151

namespace Erdos151

/-- The labels and double labels of configuration 7. -/
def silentConfig07 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 5}, {3, 4}],
   [{0, 1}, {0, 1}, {2, 5}, {2, 5}, {2, 5}, {3, 4}, {3, 4}, {3, 4}]⟩

/-- The numerals of the statements below refer to this order. -/
instance silentConfig07_nz : NeZero silentConfig07.n := ⟨by decide⟩

/-- The unknowns: the pairs of positions with disjoint labels. -/
theorem silentConfig07_unknowns : silentConfig07.unknownList =
    [((0 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (7 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (8 : Fin silentConfig07.n)), ((0 : Fin silentConfig07.n), (9 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (8 : Fin silentConfig07.n)), ((1 : Fin silentConfig07.n), (9 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (8 : Fin silentConfig07.n)), ((2 : Fin silentConfig07.n), (9 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (7 : Fin silentConfig07.n)), ((3 : Fin silentConfig07.n), (9 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (7 : Fin silentConfig07.n)), ((4 : Fin silentConfig07.n), (8 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (7 : Fin silentConfig07.n)), ((5 : Fin silentConfig07.n), (8 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (7 : Fin silentConfig07.n)), ((6 : Fin silentConfig07.n), (9 : Fin silentConfig07.n)), ((7 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((7 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((7 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((7 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((7 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((7 : Fin silentConfig07.n), (8 : Fin silentConfig07.n)), ((7 : Fin silentConfig07.n), (9 : Fin silentConfig07.n)), ((8 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((8 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((8 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((8 : Fin silentConfig07.n), (4 : Fin silentConfig07.n)), ((8 : Fin silentConfig07.n), (5 : Fin silentConfig07.n)), ((8 : Fin silentConfig07.n), (7 : Fin silentConfig07.n)), ((8 : Fin silentConfig07.n), (9 : Fin silentConfig07.n)), ((9 : Fin silentConfig07.n), (0 : Fin silentConfig07.n)), ((9 : Fin silentConfig07.n), (1 : Fin silentConfig07.n)), ((9 : Fin silentConfig07.n), (2 : Fin silentConfig07.n)), ((9 : Fin silentConfig07.n), (3 : Fin silentConfig07.n)), ((9 : Fin silentConfig07.n), (6 : Fin silentConfig07.n)), ((9 : Fin silentConfig07.n), (7 : Fin silentConfig07.n)), ((9 : Fin silentConfig07.n), (8 : Fin silentConfig07.n))] := by
  decide +kernel

/-- The rows and integer multipliers of leaf 0 of configuration 7. -/
def silentTree07_leaf0 : List (Row 10 × ℤ) :=
  [
    (.pos (.impossibleFloor {0, 1} [0, 1, 2, 7]), 1)
  ]

/-- The configuration lists the blank and the six singletons, lists no label
twice, lists only pairs of marks as double labels, and lists each of them
among its labels. -/
theorem silentConfig07_plain : silentConfig07.plain := by
  decide +kernel

/-- The labels of the configuration are distinct. -/
theorem silentConfig07_inj : Function.Injective silentConfig07.lab := by
  decide +kernel

end Erdos151
