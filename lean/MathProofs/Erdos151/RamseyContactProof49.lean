import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15827. A private group that is empty is not listed. -/
def contact15827 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {0, 3, 5}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15827_nz : NeZero contact15827.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15827_plainE : contact15827.plainE := by
  decide +kernel

def contact15827Leaf0 : List (Contact.Entry contact15827.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 360),
    (.basic (.pos (.cap 2)), 168),
    (.basic (.pos (.cap 3)), 176),
    (.basic (.pos (.cap 8)), 80),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 88),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 85),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 4),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 4),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 95),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 95),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 80),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 80),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 80),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 11])), 80),
    (.basic (.pos (.contact 0 1)), 192),
    (.basic (.pos (.contact 0 4)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 192),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 13])), 180),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 180),
    (.basic (.pos (.sees 0 5 [6, 11, 13, 14])), 180),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 84),
    (.basic (.pos (.sees 2 5 [6, 11, 13, 14])), 84),
    (.basic (.pos (.sees 3 0 [1, 7, 13, 14])), 80),
    (.basic (.pos (.sees 3 3 [4, 9, 12, 13])), 96),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 9])), 80),
    (.basic (.pos (.sees 14 2 [3, 8, 10, 11])), 80),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 24),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 1) ]

theorem contact15827Leaf0_closed : Contact.Closed contact15827 [] :=
  Contact.leaf contact15827Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15827_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (36, 1), (24, 1), (41, 1), (49, 1)] :=
  Contact.dead contact15827_plainE (by decide +kernel) contact15827Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 36, 24, 41, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
