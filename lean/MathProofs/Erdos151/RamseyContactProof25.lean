import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15803. A private group that is empty is not listed. -/
def contact15803 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {4, 5}, {1, 3, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15803_nz : NeZero contact15803.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15803_plainE : contact15803.plainE := by
  decide +kernel

def contact15803Leaf0 : List (Contact.Entry contact15803.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 120),
    (.basic (.pos (.cap 4)), 80),
    (.basic (.pos (.cap 5)), 30),
    (.basic (.pos (.cap 6)), 40),
    (.basic (.pos (.floor {3, 5} [0, 4, 6])), 10),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 11])), 20),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 12])), 12),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9])), 40),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 30),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 13])), 24),
    (.basic (.pos (.contact 0 1)), 120),
    (.basic (.pos (.contact 0 2)), 40),
    (.basic (.pos (.contact 0 3)), 40),
    (.basic (.pos (.contact 0 4)), 30),
    (.basic (.pos (.contact 0 5)), 20),
    (.basic (.pos (.nosilent 0 7 1 2)), 120),
    (.basic (.pos (.nosilent 0 8 1 3)), 120),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 80),
    (.basic (.pos (.sees 4 4 [5, 11, 12])), 50),
    (.basic (.pos (.sees 4 5 [6, 11, 13])), 30),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 30),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 40),
    (.basic (.pos (.sees 12 5 [6, 11, 13])), 40),
    (.basic (.pos (.sees 13 4 [5, 11, 12])), 30),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 10),
    (.line 0 10 [0, 3, 4, 10] 1 (-4) (26), 10),
    (.line 0 11 [0, 5, 6, 11] 1 (-2) (30), 25),
    (.line 0 12 [0, 2, 4, 5, 9, 12] 1 (-5) (38), 18),
    (.line 0 13 [0, 3, 4, 6, 10, 13] 1 (-5) (38), 16) ]

theorem contact15803Leaf0_closed : Contact.Closed contact15803 [] :=
  Contact.leaf contact15803Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15803_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (12, 1), (48, 2), (26, 1), (44, 1)] :=
  Contact.dead contact15803_plainE (by decide +kernel) contact15803Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 12, 48, 26, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
