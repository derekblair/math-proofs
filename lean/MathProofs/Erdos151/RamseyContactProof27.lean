import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15805. A private group that is empty is not listed. -/
def contact15805 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 5}, {0, 2, 5}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15805_nz : NeZero contact15805.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15805_plainE : contact15805.plainE := by
  decide +kernel

def contact15805Leaf0 : List (Contact.Entry contact15805.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 228),
    (.basic (.pos (.cap 1)), 24),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 100),
    (.basic (.pos (.cap 5)), 28),
    (.basic (.pos (.cap 6)), 28),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 40),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 71),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 92),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 89),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 12),
    (.basic (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 8, 13])), 28),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 14])), 28),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 12])), 4),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 28),
    (.basic (.pos (.contact 0 1)), 172),
    (.basic (.pos (.contact 0 2)), 28),
    (.basic (.pos (.contact 0 3)), 168),
    (.basic (.pos (.nosilent 0 7 1 2)), 144),
    (.basic (.pos (.nosilent 0 8 1 3)), 200),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 100),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 14])), 32),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 68),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 72),
    (.basic (.pos (.sees 1 3 [4, 9, 11, 12])), 12),
    (.basic (.pos (.sees 1 4 [5, 10, 11, 14])), 12),
    (.basic (.pos (.sees 1 5 [6, 12, 13, 14])), 12),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 28),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 14])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 100),
    (.basic (.pos (.sees 5 0 [1, 7, 8, 13])), 28),
    (.basic (.pos (.sees 14 3 [4, 9, 11, 12])), 72),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 17),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 32),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 7),
    (.line 0 13 [0, 1, 3, 6, 8, 13] 0 (-1) (1), 128) ]

theorem contact15805Leaf0_closed : Contact.Closed contact15805 [] :=
  Contact.leaf contact15805Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15805_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (24, 1), (40, 1), (37, 1), (50, 1)] :=
  Contact.dead contact15805_plainE (by decide +kernel) contact15805Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 24, 40, 37, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
