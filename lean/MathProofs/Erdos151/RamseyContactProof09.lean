import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15787. A private group that is empty is not listed. -/
def contact15787 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 3}, {4, 5}, {1, 3, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15787_nz : NeZero contact15787.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15787_plainE : contact15787.plainE := by
  decide +kernel

def contact15787Leaf0 : List (Contact.Entry contact15787.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 6)), 3),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 2),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 4),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 1),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14])), 3),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 13])), 3),
    (.basic (.pos (.contact 0 1)), 4),
    (.basic (.pos (.contact 0 4)), 3),
    (.basic (.pos (.contact 0 5)), 1),
    (.basic (.pos (.nosilent 0 7 1 2)), 4),
    (.basic (.pos (.nosilent 0 8 1 3)), 4),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 5),
    (.basic (.pos (.sees 2 5 [6, 12, 13, 14])), 4),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 1),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 3),
    (.basic (.pos (.sees 10 5 [6, 12, 13, 14])), 3),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 3, 4, 11] 1 (-4) (26), 1) ]

theorem contact15787Leaf0_closed : Contact.Closed contact15787 [] :=
  Contact.leaf contact15787Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15787_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (12, 1), (48, 1), (42, 1), (52, 1)] :=
  Contact.dead contact15787_plainE (by decide +kernel) contact15787Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 12, 48, 42, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
