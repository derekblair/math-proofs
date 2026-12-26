import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15800. A private group that is empty is not listed. -/
def contact15800 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {3, 5}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15800_nz : NeZero contact15800.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15800_plainE : contact15800.plainE := by
  decide +kernel

def contact15800Leaf0 : List (Contact.Entry contact15800.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 32),
    (.basic (.pos (.cap 2)), 16),
    (.basic (.pos (.cap 3)), 10),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.floor {2} [0, 3])), 6),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 7),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 7),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 13])), 8),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12, 14])), 8),
    (.basic (.pos (.contact 0 1)), 14),
    (.basic (.pos (.contact 0 3)), 6),
    (.basic (.pos (.contact 0 6)), 20),
    (.basic (.pos (.nosilent 0 7 1 2)), 16),
    (.basic (.pos (.nosilent 0 8 1 3)), 18),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 12),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 12),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13, 14])), 8),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10])), 2),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 10])), 4),
    (.basic (.pos (.sees 6 2 [3, 8, 13, 14])), 2),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 2),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 2),
    (.line 0 13 [0, 3, 4, 6, 11, 13] 1 (-5) (38), 2),
    (.line 0 14 [0, 3, 5, 6, 12, 14] 1 (-5) (38), 2) ]

theorem contact15800Leaf0_closed : Contact.Closed contact15800 [] :=
  Contact.leaf contact15800Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15800_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (40, 1), (48, 1), (44, 1), (52, 1)] :=
  Contact.dead contact15800_plainE (by decide +kernel) contact15800Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 40, 48, 44, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
