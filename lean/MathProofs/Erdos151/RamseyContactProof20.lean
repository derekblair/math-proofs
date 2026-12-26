import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15798. A private group that is empty is not listed. -/
def contact15798 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15798_nz : NeZero contact15798.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15798_plainE : contact15798.plainE := by
  decide +kernel

def contact15798Leaf0 : List (Contact.Entry contact15798.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 152),
    (.basic (.pos (.cap 2)), 76),
    (.basic (.pos (.cap 3)), 40),
    (.basic (.pos (.cap 6)), 40),
    (.basic (.pos (.floor {5} [0, 6])), 64),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 31),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 39),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 4),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 4),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 40),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 4),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14])), 4),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 13])), 32),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12, 14])), 36),
    (.basic (.pos (.contact 0 1)), 76),
    (.basic (.pos (.contact 0 3)), 68),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 4),
    (.basic (.pos (.nosilent 0 8 1 3)), 112),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 72),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 72),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 40),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 40),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 36),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 10, 13])), 4),
    (.basic (.pos (.sees 6 2 [3, 8, 13, 14])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 36),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 1),
    (.line 0 13 [0, 2, 3, 4, 9, 13] 1 (-5) (38), 8) ]

theorem contact15798Leaf0_closed : Contact.Closed contact15798 [] :=
  Contact.leaf contact15798Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15798_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (40, 1), (48, 1), (14, 1), (52, 1)] :=
  Contact.dead contact15798_plainE (by decide +kernel) contact15798Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 40, 48, 14, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
