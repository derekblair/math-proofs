import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15786. A private group that is empty is not listed. -/
def contact15786 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 3}, {4, 5}, {0, 4, 5}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15786_nz : NeZero contact15786.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15786_plainE : contact15786.plainE := by
  decide +kernel

def contact15786Leaf0 : List (Contact.Entry contact15786.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 41),
    (.basic (.pos (.cap 1)), 1),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 3)), 16),
    (.basic (.pos (.cap 5)), 1),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 10),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 5),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 5),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 6),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 1),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 10),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10])), 1),
    (.basic (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 12, 13])), 1),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11])), 10),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 10),
    (.basic (.pos (.contact 0 1)), 13),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 13),
    (.basic (.pos (.contact 0 5)), 13),
    (.basic (.pos (.nosilent 0 7 1 2)), 20),
    (.basic (.pos (.nosilent 0 8 1 3)), 10),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 1),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 40),
    (.basic (.pos (.sees 1 3 [4, 9, 11, 14])), 1),
    (.basic (.pos (.sees 2 5 [6, 12, 13, 14])), 20),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10])), 6),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 16),
    (.basic (.pos (.sees 5 2 [3, 8, 11, 14])), 1),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 7),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 3, 4, 11] 1 (-4) (26), 6) ]

theorem contact15786Leaf0_closed : Contact.Closed contact15786 [] :=
  Contact.leaf contact15786Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15786_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (12, 1), (48, 1), (49, 1), (44, 1)] :=
  Contact.dead contact15786_plainE (by decide +kernel) contact15786Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 12, 48, 49, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
