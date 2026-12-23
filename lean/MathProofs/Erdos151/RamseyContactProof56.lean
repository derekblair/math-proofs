import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15834. A private group that is empty is not listed. -/
def contact15834 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15834_nz : NeZero contact15834.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15834_plainE : contact15834.plainE := by
  decide +kernel

def contact15834Leaf0 : List (Contact.Entry contact15834.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 288),
    (.basic (.pos (.cap 1)), 28),
    (.basic (.pos (.cap 2)), 124),
    (.basic (.pos (.cap 3)), 28),
    (.basic (.pos (.cap 4)), 28),
    (.basic (.pos (.cap 5)), 40),
    (.basic (.pos (.cap 6)), 40),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 124),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 37),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 37),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 12),
    (.basic (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 13])), 24),
    (.basic (.pos (.floor {0, 4, 5} [0, 1, 5, 6, 12, 14])), 28),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 40),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 40),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 40),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 40),
    (.basic (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 13])), 28),
    (.basic (.pos (.contact 0 1)), 108),
    (.basic (.pos (.contact 0 5)), 128),
    (.basic (.pos (.contact 0 6)), 140),
    (.basic (.pos (.nosilent 0 7 1 2)), 136),
    (.basic (.pos (.pair 2 5 (none : Option (Fin 15)))), 32),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 108),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 108),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 40),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 84),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 28),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 28),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 40),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 40),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 9])), 96),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 7),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 7),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 28),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 28),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 52),
    (.line 0 13 [0, 1, 3, 4, 13] 1 (-4) (38), 4),
    (.line 0 14 [0, 1, 5, 6, 12, 14] 0 (-1) (1), 260) ]

theorem contact15834Leaf0_closed : Contact.Closed contact15834 [] :=
  Contact.leaf contact15834Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15834_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (13, 1), (49, 1)] :=
  Contact.dead contact15834_plainE (by decide +kernel) contact15834Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 13, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
