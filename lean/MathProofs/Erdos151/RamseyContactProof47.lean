import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15825. A private group that is empty is not listed. -/
def contact15825 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {0, 1, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15825_nz : NeZero contact15825.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15825_plainE : contact15825.plainE := by
  decide +kernel

def contact15825Leaf0 : List (Contact.Entry contact15825.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 28),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 10),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 4),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 6),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 5),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 4),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 4),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 11])), 4),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11])), 4),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 12, 14])), 4),
    (.basic (.pos (.contact 0 1)), 20),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.contact 0 6)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 14])), 20),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 12),
    (.basic (.pos (.sees 3 3 [4, 9, 12, 14])), 12),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 24) ]

theorem contact15825Leaf0_closed : Contact.Closed contact15825 [] :=
  Contact.leaf contact15825Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15825_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (36, 1), (24, 1), (35, 1), (56, 1)] :=
  Contact.dead contact15825_plainE (by decide +kernel) contact15825Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 36, 24, 35, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
