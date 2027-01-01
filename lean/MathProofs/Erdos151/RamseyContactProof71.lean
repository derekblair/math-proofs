import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15849. A private group that is empty is not listed. -/
def contact15849 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 3}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15849_nz : NeZero contact15849.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15849_plainE : contact15849.plainE := by
  decide +kernel

def contact15849Leaf0 : List (Contact.Entry contact15849.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 15),
    (.basic (.pos (.cap 3)), 7),
    (.basic (.pos (.cap 6)), 3),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 5),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 3),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 5),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 5),
    (.basic (.pos (.contact 0 1)), 15),
    (.basic (.pos (.contact 0 2)), 5),
    (.basic (.pos (.contact 0 3)), 1),
    (.basic (.pos (.contact 0 4)), 5),
    (.basic (.pos (.contact 0 5)), 5),
    (.basic (.pos (.contact 0 6)), 9),
    (.basic (.pos (.nosilent 0 7 1 2)), 15),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 7),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 7),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 3),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 10])), 3),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 2),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 2, 4, 7, 13] 0 (-1) (1), 15),
    (.line 0 14 [0, 1, 5, 6, 12, 14] 0 (-1) (1), 15) ]

theorem contact15849Leaf0_closed : Contact.Closed contact15849 [] :=
  Contact.leaf contact15849Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15849_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (11, 1), (49, 1)] :=
  Contact.dead contact15849_plainE (by decide +kernel) contact15849Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 11, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
