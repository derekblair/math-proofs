import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15851. A private group that is empty is not listed. -/
def contact15851 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {0, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15851_nz : NeZero contact15851.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15851_plainE : contact15851.plainE := by
  decide +kernel

def contact15851Leaf0 : List (Contact.Entry contact15851.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 128),
    (.basic (.pos (.cap 1)), 4),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 3)), 48),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 32),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 59),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 30),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 30),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 28),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 14),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12])), 14),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 12),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12])), 12),
    (.basic (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 7, 8, 13])), 4),
    (.basic (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 9, 10, 14])), 4),
    (.basic (.pos (.contact 0 1)), 92),
    (.basic (.pos (.contact 0 2)), 24),
    (.basic (.pos (.contact 0 6)), 56),
    (.basic (.pos (.nosilent 0 7 1 2)), 96),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 32),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 52),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 52),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 2 3 [4, 9, 11, 14])), 14),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 14),
    (.basic (.pos (.sees 3 0 [1, 7, 13, 14])), 12),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 32),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 4),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 13])), 4),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 10])), 20),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 32),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 13),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 6),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 10),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 10),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 96),
    (.line 0 14 [0, 1, 4, 5, 14] 1 (-4) (38), 4) ]

theorem contact15851Leaf0_closed : Contact.Closed contact15851 [] :=
  Contact.leaf contact15851Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15851_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (35, 1), (25, 1)] :=
  Contact.dead contact15851_plainE (by decide +kernel) contact15851Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 35, 25]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
