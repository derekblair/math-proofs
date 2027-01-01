import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15873. A private group that is empty is not listed. -/
def contact15873 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 5}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15873_nz : NeZero contact15873.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15873_plainE : contact15873.plainE := by
  decide +kernel

def contact15873Leaf0 : List (Contact.Entry contact15873.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 11),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 3),
    (.basic (.pos (.cap 5)), 3),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8])), 3),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7, 9])), 3),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8])), 3),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 11])), 1),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9])), 3),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10])), 1),
    (.basic (.pos (.contact 0 1)), 11),
    (.basic (.pos (.contact 0 2)), 2),
    (.basic (.pos (.contact 0 3)), 2),
    (.basic (.pos (.contact 0 4)), 1),
    (.basic (.pos (.contact 0 5)), 1),
    (.basic (.pos (.contact 0 6)), 5),
    (.basic (.pos (.pair 1 2 (none : Option (Fin 14)))), 3),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 14)))), 3),
    (.basic (.pos (.sees 2 0 [1, 12, 13])), 1),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12, 13])), 3),
    (.basic (.pos (.sees 3 0 [1, 12, 13])), 1),
    (.basic (.pos (.sees 3 5 [6, 10, 11, 12, 13])), 3),
    (.basic (.pos (.sees 4 0 [1, 12, 13])), 3),
    (.basic (.pos (.sees 5 0 [1, 12, 13])), 3),
    (.line 0 7 [0, 2, 3, 7] 0 (-1) (1), 1),
    (.line 0 7 [0, 2, 3, 7] 1 (-2) (30), 1),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 3, 5, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 4, 6, 10] 1 (-4) (26), 2),
    (.line 0 11 [0, 5, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 1, 4, 6, 10, 12] 0 (-1) (1), 11),
    (.line 0 13 [0, 1, 5, 6, 11, 13] 0 (-1) (1), 11) ]

theorem contact15873Leaf0_closed : Contact.Closed contact15873 [] :=
  Contact.leaf contact15873Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15873_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 2), (10, 1), (20, 1), (40, 1), (48, 1), (41, 1), (49, 1)] :=
  Contact.dead contact15873_plainE (by decide +kernel) contact15873Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 20, 40, 48, 41, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
