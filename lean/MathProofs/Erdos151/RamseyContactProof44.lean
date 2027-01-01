import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15822. A private group that is empty is not listed. -/
def contact15822 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15822_nz : NeZero contact15822.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15822_plainE : contact15822.plainE := by
  decide +kernel

def contact15822Leaf0 : List (Contact.Entry contact15822.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 160),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 4)), 80),
    (.basic (.pos (.cap 5)), 20),
    (.basic (.pos (.cap 6)), 40),
    (.basic (.pos (.cap 11)), 20),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 20),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 45),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 35),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 5),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 5),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 13])), 20),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 20),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 32),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 40),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 13])), 20),
    (.basic (.pos (.contact 0 1)), 120),
    (.basic (.pos (.contact 0 2)), 40),
    (.basic (.pos (.contact 0 6)), 60),
    (.basic (.pos (.nosilent 0 7 1 2)), 140),
    (.basic (.pos (.nosilent 0 8 1 3)), 20),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 40),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 20),
    (.basic (.pos (.sees 0 2 [3, 8, 13, 14])), 80),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 40),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 20),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 40),
    (.basic (.pos (.sees 4 2 [3, 8, 13, 14])), 40),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 20),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 20),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 20),
    (.basic (.pos (.sees 6 2 [3, 8, 13, 14])), 20),
    (.basic (.pos (.sees 11 0 [1, 7, 8])), 20),
    (.basic (.pos (.sees 13 3 [4, 9, 10, 11, 14])), 20),
    (.basic (.pos (.sees 14 4 [5, 10, 12, 13])), 20),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 20),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 15),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 15),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 15),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 8) ]

theorem contact15822Leaf0_closed : Contact.Closed contact15822 [] :=
  Contact.leaf contact15822Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15822_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (24, 1), (40, 1), (48, 1), (22, 1), (44, 1)] :=
  Contact.dead contact15822_plainE (by decide +kernel) contact15822Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 24, 40, 48, 22, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
