import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15861. A private group that is empty is not listed. -/
def contact15861 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15861_nz : NeZero contact15861.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15861_plainE : contact15861.plainE := by
  decide +kernel

def contact15861Leaf0 : List (Contact.Entry contact15861.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 40),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 7),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 4),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 4),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 11),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 7),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 4),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10])), 4),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 4),
    (.basic (.pos (.contact 0 1)), 36),
    (.basic (.pos (.contact 0 2)), 28),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 5)), 12),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 36),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13, 14])), 4),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 16),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 13])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 13])), 4),
    (.basic (.pos (.sees 10 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 11 4 [5, 10, 12, 14])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 8),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 5),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 8),
    (.line 0 13 [0, 1, 2, 3, 7, 8, 13] 0 (-1) (2), 40),
    (.line 0 14 [0, 1, 5, 6, 12, 14] 0 (-1) (1), 40) ]

theorem contact15861Leaf0_closed : Contact.Closed contact15861 [] :=
  Contact.leaf contact15861Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15861_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (7, 1), (49, 1)] :=
  Contact.dead contact15861_plainE (by decide +kernel) contact15861Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 7, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
