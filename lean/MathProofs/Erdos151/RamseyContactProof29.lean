import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15807. A private group that is empty is not listed. -/
def contact15807 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 5}, {1, 2, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15807_nz : NeZero contact15807.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15807_plainE : contact15807.plainE := by
  decide +kernel

def contact15807Leaf0 : List (Contact.Entry contact15807.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 76),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 36),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 8),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 28),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 4),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 5),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 19),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 26),
    (.basic (.pos (.floor {4, 5} [0, 5, 6])), 4),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 8),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 11])), 4),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11])), 4),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 14])), 4),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 12, 13])), 4),
    (.basic (.pos (.contact 0 1)), 60),
    (.basic (.pos (.contact 0 2)), 20),
    (.basic (.pos (.contact 0 5)), 24),
    (.basic (.pos (.contact 0 6)), 16),
    (.basic (.pos (.nosilent 0 7 1 2)), 68),
    (.basic (.pos (.nosilent 0 8 1 3)), 16),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 32),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 52),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 12),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 11, 14])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12, 14])), 4),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 32),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 8),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 9),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 6),
    (.line 0 14 [0, 4, 5, 6, 11, 12, 14] 0 (-1) (1), 60) ]

theorem contact15807Leaf0_closed : Contact.Closed contact15807 [] :=
  Contact.leaf contact15807Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15807_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (24, 1), (40, 1), (38, 1), (56, 1)] :=
  Contact.dead contact15807_plainE (by decide +kernel) contact15807Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 24, 40, 38, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
