import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15862. A private group that is empty is not listed. -/
def contact15862 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15862_nz : NeZero contact15862.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15862_plainE : contact15862.plainE := by
  decide +kernel

def contact15862Leaf0 : List (Contact.Entry contact15862.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 224),
    (.basic (.pos (.cap 2)), 48),
    (.basic (.pos (.cap 4)), 100),
    (.basic (.pos (.cap 5)), 24),
    (.basic (.pos (.cap 6)), 24),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 48),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 4),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 65),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 4),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 75),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 79),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 4),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 20),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 20),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 24),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 11, 12, 14])), 24),
    (.basic (.pos (.contact 0 1)), 176),
    (.basic (.pos (.contact 0 2)), 84),
    (.basic (.pos (.contact 0 3)), 76),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.nosilent 0 7 1 2)), 176),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 76),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 24),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 24),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 80),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 96),
    (.basic (.pos (.sees 2 3 [4, 9, 10, 11])), 4),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 24),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13, 14])), 76),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 13])), 24),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 13, 14])), 4),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 13])), 20),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 44),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 31),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 2, 3, 7, 8, 13] 0 (-1) (2), 224) ]

theorem contact15862Leaf0_closed : Contact.Closed contact15862 [] :=
  Contact.leaf contact15862Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15862_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (7, 1), (50, 1)] :=
  Contact.dead contact15862_plainE (by decide +kernel) contact15862Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 7, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
