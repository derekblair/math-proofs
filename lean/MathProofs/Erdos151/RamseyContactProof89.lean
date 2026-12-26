import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15867. A private group that is empty is not listed. -/
def contact15867 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 4}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15867_nz : NeZero contact15867.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15867_plainE : contact15867.plainE := by
  decide +kernel

def contact15867Leaf0 : List (Contact.Entry contact15867.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 220),
    (.basic (.pos (.cap 2)), 40),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 4)), 100),
    (.basic (.pos (.cap 5)), 40),
    (.basic (.pos (.cap 6)), 40),
    (.basic (.pos (.paircap 9 12)), 60),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 20),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 35),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 20),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 75),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 13])), 40),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 40),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 40),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10])), 20),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 20),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14])), 8),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 40),
    (.basic (.pos (.contact 0 1)), 180),
    (.basic (.pos (.contact 0 2)), 100),
    (.basic (.pos (.contact 0 5)), 40),
    (.basic (.pos (.nosilent 0 7 1 2)), 180),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 60),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 20),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 14])), 80),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 60),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 40),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 20),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 40),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 60),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 14])), 20),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 20),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 13])), 20),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 14])), 20),
    (.basic (.pos (.sees 12 3 [4, 9, 10, 11])), 60),
    (.basic (.pos (.sees 14 3 [4, 9, 10, 11])), 100),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 20),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 20),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 5),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 20),
    (.line 0 13 [0, 1, 2, 5, 7, 13] 0 (-1) (1), 180),
    (.line 0 14 [0, 3, 5, 6, 12, 14] 1 (-5) (38), 12) ]

theorem contact15867Leaf0_closed : Contact.Closed contact15867 [] :=
  Contact.leaf contact15867Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15867_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (19, 1), (52, 1)] :=
  Contact.dead contact15867_plainE (by decide +kernel) contact15867Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 19, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
