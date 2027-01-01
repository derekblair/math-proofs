import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15799. A private group that is empty is not listed. -/
def contact15799 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {3, 5}, {4, 5}, {2, 3, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15799_nz : NeZero contact15799.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15799_plainE : contact15799.plainE := by
  decide +kernel

def contact15799Leaf0 : List (Contact.Entry contact15799.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 67),
    (.basic (.pos (.cap 2)), 26),
    (.basic (.pos (.cap 3)), 16),
    (.basic (.pos (.cap 4)), 15),
    (.basic (.pos (.cap 5)), 15),
    (.basic (.pos (.cap 6)), 15),
    (.basic (.pos (.floor {4} [0, 5])), 3),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 1),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 9),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 12),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 14),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 3),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 15),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 11),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10, 12])), 11),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12])), 1),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 13])), 15),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14])), 15),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 4)), 20),
    (.basic (.pos (.contact 0 5)), 5),
    (.basic (.pos (.nosilent 0 7 1 2)), 19),
    (.basic (.pos (.nosilent 0 8 1 3)), 30),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 2 [3, 8, 13, 14])), 21),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13, 14])), 2),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 14),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 23),
    (.basic (.pos (.sees 2 2 [3, 8, 13, 14])), 11),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 15),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10])), 1),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 15),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 15),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 11),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 10])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 11),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 3),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 1) ]

theorem contact15799Leaf0_closed : Contact.Closed contact15799 [] :=
  Contact.leaf contact15799Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15799_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (40, 1), (48, 1), (28, 1), (44, 1)] :=
  Contact.dead contact15799_plainE (by decide +kernel) contact15799Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 40, 48, 28, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
