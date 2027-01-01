import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15874. A private group that is empty is not listed. -/
def contact15874 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15874_nz : NeZero contact15874.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15874_plainE : contact15874.plainE := by
  decide +kernel

def contact15874Leaf0 : List (Contact.Entry contact15874.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 92),
    (.basic (.pos (.cap 2)), 40),
    (.basic (.pos (.cap 4)), 30),
    (.basic (.pos (.cap 5)), 14),
    (.basic (.pos (.cap 6)), 14),
    (.basic (.pos (.cap 8)), 6),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 17),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 14),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5])), 14),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8])), 6),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9])), 20),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10])), 20),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 9, 10, 11])), 12),
    (.basic (.pos (.contact 0 1)), 78),
    (.basic (.pos (.contact 0 3)), 52),
    (.basic (.pos (.contact 0 4)), 16),
    (.basic (.pos (.contact 0 5)), 32),
    (.basic (.pos (.contact 0 6)), 32),
    (.basic (.pos (.pair 1 2 (none : Option (Fin 14)))), 26),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 14)))), 24),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 14)))), 14),
    (.basic (.pos (.sees 2 4 [5, 9, 11, 13])), 20),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 13])), 20),
    (.basic (.pos (.sees 4 0 [1, 12, 13])), 6),
    (.basic (.pos (.sees 4 2 [3, 7, 12])), 24),
    (.basic (.pos (.sees 5 2 [3, 7, 12])), 14),
    (.basic (.pos (.sees 6 2 [3, 7, 12])), 14),
    (.basic (.pos (.sees 8 0 [1, 12, 13])), 6),
    (.basic (.pos (.sees 9 5 [6, 10, 11, 13])), 2),
    (.basic (.pos (.sees 10 4 [5, 9, 11, 13])), 2),
    (.basic (.pos (.sees 11 3 [4, 8, 9, 10])), 6),
    (.line 0 7 [0, 2, 3, 7] 0 (-1) (1), 18),
    (.line 0 7 [0, 2, 3, 7] 1 (-2) (30), 17),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 7),
    (.line 0 9 [0, 4, 5, 9] 1 (-4) (26), 12),
    (.line 0 10 [0, 4, 6, 10] 1 (-4) (26), 12),
    (.line 0 11 [0, 5, 6, 11] 1 (-4) (26), 16),
    (.line 0 12 [0, 1, 2, 3, 7, 12] 0 (-1) (2), 92),
    (.line 0 13 [0, 1, 5, 6, 11, 13] 0 (-1) (1), 92) ]

theorem contact15874Leaf0_closed : Contact.Closed contact15874 [] :=
  Contact.leaf contact15874Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15874_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 2), (10, 1), (24, 1), (40, 1), (48, 1), (7, 1), (49, 1)] :=
  Contact.dead contact15874_plainE (by decide +kernel) contact15874Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 24, 40, 48, 7, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
