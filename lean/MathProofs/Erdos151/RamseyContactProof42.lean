import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15820. A private group that is empty is not listed. -/
def contact15820 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15820_nz : NeZero contact15820.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15820_plainE : contact15820.plainE := by
  decide +kernel

def contact15820Leaf0 : List (Contact.Entry contact15820.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 384),
    (.basic (.pos (.cap 2)), 72),
    (.basic (.pos (.cap 3)), 72),
    (.basic (.pos (.cap 4)), 172),
    (.basic (.pos (.cap 5)), 40),
    (.basic (.pos (.cap 6)), 40),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 28),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 93),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 36),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 36),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 123),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 123),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 13])), 72),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 44),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10])), 36),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 36),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 4),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 4),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14])), 24),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 14])), 40),
    (.basic (.pos (.contact 0 1)), 312),
    (.basic (.pos (.contact 0 2)), 40),
    (.basic (.pos (.contact 0 3)), 232),
    (.basic (.pos (.nosilent 0 7 1 2)), 312),
    (.basic (.pos (.nosilent 0 8 1 3)), 312),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 124),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 40),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 40),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 136),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 136),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 36),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 36),
    (.basic (.pos (.sees 3 3 [4, 9, 10, 11])), 28),
    (.basic (.pos (.sees 4 0 [1, 7, 8, 13])), 48),
    (.basic (.pos (.sees 4 2 [3, 8, 13, 14])), 124),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13])), 4),
    (.basic (.pos (.sees 5 2 [3, 8, 13, 14])), 36),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 4),
    (.basic (.pos (.sees 6 2 [3, 8, 13, 14])), 36),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 35),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 9),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 9),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 8),
    (.line 0 13 [0, 1, 2, 3, 7, 8, 13] 0 (-1) (2), 312),
    (.line 0 14 [0, 3, 5, 6, 12, 14] 1 (-5) (38), 8) ]

theorem contact15820Leaf0_closed : Contact.Closed contact15820 [] :=
  Contact.leaf contact15820Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15820_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (24, 1), (40, 1), (48, 1), (7, 1), (52, 1)] :=
  Contact.dead contact15820_plainE (by decide +kernel) contact15820Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 24, 40, 48, 7, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
