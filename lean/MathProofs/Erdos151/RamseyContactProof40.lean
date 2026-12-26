import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15818. A private group that is empty is not listed. -/
def contact15818 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 4}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15818_nz : NeZero contact15818.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15818_plainE : contact15818.plainE := by
  decide +kernel

def contact15818Leaf0 : List (Contact.Entry contact15818.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 17),
    (.basic (.pos (.cap 3)), 7),
    (.basic (.pos (.cap 5)), 2),
    (.basic (.pos (.cap 6)), 7),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 2),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 2),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 7),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 7),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12, 14])), 7),
    (.basic (.pos (.contact 0 1)), 10),
    (.basic (.pos (.contact 0 2)), 1),
    (.basic (.pos (.contact 0 3)), 1),
    (.basic (.pos (.contact 0 5)), 6),
    (.basic (.pos (.contact 0 6)), 1),
    (.basic (.pos (.nosilent 0 7 1 2)), 10),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 7),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 10),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 7),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 2),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 13])), 2),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 7),
    (.basic (.pos (.sees 13 5 [6, 11, 12, 14])), 7),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 5),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 2),
    (.line 0 14 [0, 3, 5, 6, 10, 12, 14] 0 (-1) (1), 10) ]

theorem contact15818Leaf0_closed : Contact.Closed contact15818 [] :=
  Contact.leaf contact15818Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15818_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (26, 1), (52, 1)] :=
  Contact.dead contact15818_plainE (by decide +kernel) contact15818Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 26, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
