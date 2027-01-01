import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15832. A private group that is empty is not listed. -/
def contact15832 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15832_nz : NeZero contact15832.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15832_plainE : contact15832.plainE := by
  decide +kernel

def contact15832Leaf0 : List (Contact.Entry contact15832.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 36),
    (.basic (.pos (.cap 2)), 12),
    (.basic (.pos (.cap 4)), 12),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 2),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 12),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 9),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 2),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 6),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 12),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 14])), 12),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 3)), 16),
    (.basic (.pos (.contact 0 4)), 10),
    (.basic (.pos (.contact 0 5)), 10),
    (.basic (.pos (.contact 0 6)), 6),
    (.basic (.pos (.nosilent 0 7 1 2)), 24),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.pair 2 6 (none : Option (Fin 15)))), 6),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 14),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 6),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 6),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 12),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 12),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9, 13])), 2),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 6),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 6),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 2),
    (.line 0 13 [0, 1, 2, 3, 7, 8, 13] 0 (-1) (2), 36),
    (.line 0 14 [0, 4, 5, 6, 11, 12, 14] 0 (-1) (1), 10) ]

theorem contact15832Leaf0_closed : Contact.Closed contact15832 [] :=
  Contact.leaf contact15832Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15832_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (7, 1), (56, 1)] :=
  Contact.dead contact15832_plainE (by decide +kernel) contact15832Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 7, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
