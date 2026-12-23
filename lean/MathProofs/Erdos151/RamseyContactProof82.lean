import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15860. A private group that is empty is not listed. -/
def contact15860 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 5}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15860_nz : NeZero contact15860.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15860_plainE : contact15860.plainE := by
  decide +kernel

def contact15860Leaf0 : List (Contact.Entry contact15860.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 40),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 16),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 15),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 8),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 10),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 14),
    (.basic (.pos (.contact 0 1)), 36),
    (.basic (.pos (.contact 0 2)), 8),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 4)), 16),
    (.basic (.pos (.contact 0 6)), 24),
    (.basic (.pos (.nosilent 0 7 1 2)), 36),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 16),
    (.basic (.pos (.sees 2 3 [4, 9, 11, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13, 14])), 16),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 10])), 8),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 5),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 4),
    (.line 0 13 [0, 1, 4, 6, 11, 13] 0 (-1) (1), 40),
    (.line 0 14 [0, 2, 5, 6, 12, 14] 1 (-5) (38), 4) ]

theorem contact15860Leaf0_closed : Contact.Closed contact15860 [] :=
  Contact.leaf contact15860Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15860_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (41, 1), (50, 1)] :=
  Contact.dead contact15860_plainE (by decide +kernel) contact15860Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 41, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
