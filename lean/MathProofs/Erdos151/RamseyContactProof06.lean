import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15784. A private group that is empty is not listed. -/
def contact15784 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15784_nz : NeZero contact15784.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15784_plainE : contact15784.plainE := by
  decide +kernel

def contact15784Leaf0 : List (Contact.Entry contact15784.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 360),
    (.basic (.pos (.cap 1)), 100),
    (.basic (.pos (.cap 2)), 100),
    (.basic (.pos (.cap 3)), 100),
    (.basic (.pos (.cap 4)), 60),
    (.basic (.pos (.cap 5)), 50),
    (.basic (.pos (.cap 6)), 50),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 100),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 100),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 25),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 25),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 25),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 25),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9])), 100),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 13])), 16),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 50),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 60),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 40),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 11, 12, 14])), 50),
    (.basic (.pos (.contact 0 1)), 160),
    (.basic (.pos (.contact 0 2)), 10),
    (.basic (.pos (.contact 0 3)), 10),
    (.basic (.pos (.contact 0 4)), 110),
    (.basic (.pos (.contact 0 5)), 30),
    (.basic (.pos (.contact 0 6)), 110),
    (.basic (.pos (.nosilent 0 7 1 2)), 160),
    (.basic (.pos (.nosilent 0 8 1 3)), 160),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 50),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 75),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 75),
    (.basic (.pos (.sees 0 3 [4, 10, 11, 13])), 80),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 170),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 90),
    (.basic (.pos (.sees 1 3 [4, 10, 11, 13])), 50),
    (.basic (.pos (.sees 1 4 [5, 10, 12, 14])), 50),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 50),
    (.basic (.pos (.sees 2 3 [4, 10, 11, 13])), 50),
    (.basic (.pos (.sees 3 4 [5, 10, 12, 14])), 40),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 60),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 60),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 25),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13, 14])), 25),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 13])), 25),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 25),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13, 14])), 25),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 13])), 25),
    (.basic (.pos (.sees 13 0 [1, 7, 8])), 50),
    (.basic (.pos (.sees 14 3 [4, 10, 11, 13])), 10),
    (.line 0 9 [0, 2, 3, 9] 1 (-4) (26), 40),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 20),
    (.line 0 13 [0, 2, 3, 4, 9, 13] 1 (-5) (38), 44) ]

theorem contact15784Leaf0_closed : Contact.Closed contact15784 [] :=
  Contact.leaf contact15784Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15784_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (6, 1), (24, 1), (40, 1), (48, 1), (14, 1), (50, 1)] :=
  Contact.dead contact15784_plainE (by decide +kernel) contact15784Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 6, 24, 40, 48, 14, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
