import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15809. A private group that is empty is not listed. -/
def contact15809 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 5}, {1, 4, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15809_nz : NeZero contact15809.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15809_plainE : contact15809.plainE := by
  decide +kernel

def contact15809Leaf0 : List (Contact.Entry contact15809.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 128),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 48),
    (.basic (.pos (.cap 5)), 32),
    (.basic (.pos (.cap 6)), 20),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 43),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 8),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 50),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 43),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 13])), 12),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 13, 14])), 8),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 13])), 20),
    (.basic (.pos (.contact 0 1)), 108),
    (.basic (.pos (.contact 0 3)), 80),
    (.basic (.pos (.contact 0 5)), 20),
    (.basic (.pos (.nosilent 0 7 1 2)), 44),
    (.basic (.pos (.nosilent 0 8 1 3)), 120),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 48),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 40),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 13, 14])), 8),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 40),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 12),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 8),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 14])), 48),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 20),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 20),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 12])), 28),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 12),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 20),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 10),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 5),
    (.line 0 14 [0, 3, 5, 6, 10, 14] 1 (-5) (38), 12) ]

theorem contact15809Leaf0_closed : Contact.Closed contact15809 [] :=
  Contact.leaf contact15809Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15809_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (24, 1), (40, 1), (50, 1), (52, 1)] :=
  Contact.dead contact15809_plainE (by decide +kernel) contact15809Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 24, 40, 50, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
