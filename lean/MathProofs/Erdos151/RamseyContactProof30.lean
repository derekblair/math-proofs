import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15808. A private group that is empty is not listed. -/
def contact15808 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 5}, {1, 3, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15808_nz : NeZero contact15808.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15808_plainE : contact15808.plainE := by
  decide +kernel

def contact15808Leaf0 : List (Contact.Entry contact15808.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 36),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.paircap 6 9)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 5),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 4),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 14),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 8),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 8),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12, 13])), 8),
    (.basic (.pos (.contact 0 1)), 28),
    (.basic (.pos (.contact 0 2)), 8),
    (.basic (.pos (.contact 0 3)), 20),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 28),
    (.basic (.pos (.nosilent 0 8 1 3)), 28),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 12),
    (.basic (.pos (.sees 2 4 [5, 10, 11, 14])), 8),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 8),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 14])), 16),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 11 5 [6, 12, 13, 14])), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 4),
    (.line 0 13 [0, 2, 4, 6, 9, 12, 13] 0 (-1) (1), 28),
    (.line 0 14 [0, 3, 5, 6, 10, 14] 1 (-5) (38), 4) ]

theorem contact15808Leaf0_closed : Contact.Closed contact15808 [] :=
  Contact.leaf contact15808Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15808_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (24, 1), (40, 1), (42, 1), (52, 1)] :=
  Contact.dead contact15808_plainE (by decide +kernel) contact15808Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 24, 40, 42, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
