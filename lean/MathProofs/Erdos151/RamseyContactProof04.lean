import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15782. A private group that is empty is not listed. -/
def contact15782 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 3}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15782_nz : NeZero contact15782.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15782_plainE : contact15782.plainE := by
  decide +kernel

def contact15782Leaf0 : List (Contact.Entry contact15782.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 120),
    (.basic (.pos (.cap 1)), 28),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 3)), 28),
    (.basic (.pos (.cap 4)), 28),
    (.basic (.pos (.cap 5)), 19),
    (.basic (.pos (.cap 6)), 9),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 8),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 40),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9])), 28),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 13])), 28),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9])), 3),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 9])), 9),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 28),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14])), 28),
    (.basic (.pos (.contact 0 1)), 64),
    (.basic (.pos (.contact 0 2)), 28),
    (.basic (.pos (.contact 0 3)), 28),
    (.basic (.pos (.contact 0 4)), 36),
    (.basic (.pos (.contact 0 6)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 64),
    (.basic (.pos (.nosilent 0 8 1 3)), 8),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 14),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 22),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 14),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 45),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 47),
    (.basic (.pos (.sees 1 3 [4, 10, 11, 13])), 14),
    (.basic (.pos (.sees 1 4 [5, 10, 12, 14])), 14),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 14),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 28),
    (.basic (.pos (.sees 3 3 [4, 10, 11, 13])), 28),
    (.basic (.pos (.sees 4 2 [3, 8, 9, 14])), 28),
    (.basic (.pos (.sees 5 0 [1, 7, 8, 13])), 11),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13])), 8),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 14])), 8),
    (.basic (.pos (.sees 6 0 [1, 7, 8, 13])), 9),
    (.basic (.pos (.sees 10 5 [6, 11, 12, 14])), 9),
    (.basic (.pos (.sees 11 4 [5, 10, 12, 14])), 19),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 28),
    (.line 0 9 [0, 2, 3, 9] 1 (-4) (26), 16),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 7),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 9),
    (.line 0 13 [0, 1, 2, 4, 7, 13] 0 (-1) (1), 92) ]

theorem contact15782Leaf0_closed : Contact.Closed contact15782 [] :=
  Contact.leaf contact15782Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15782_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (6, 1), (24, 1), (40, 1), (48, 1), (11, 1), (52, 1)] :=
  Contact.dead contact15782_plainE (by decide +kernel) contact15782Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 6, 24, 40, 48, 11, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
