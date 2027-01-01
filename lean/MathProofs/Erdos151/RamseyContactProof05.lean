import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15783. A private group that is empty is not listed. -/
def contact15783 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}, {0, 3, 4}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15783_nz : NeZero contact15783.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15783_plainE : contact15783.plainE := by
  decide +kernel

def contact15783Leaf0 : List (Contact.Entry contact15783.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 596),
    (.basic (.pos (.cap 1)), 116),
    (.basic (.pos (.cap 2)), 116),
    (.basic (.pos (.cap 3)), 116),
    (.basic (.pos (.cap 4)), 106),
    (.basic (.pos (.cap 5)), 106),
    (.basic (.pos (.cap 6)), 30),
    (.basic (.pos (.paircap 6 9)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 116),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 116),
    (.basic (.pos (.floor {1, 3} [0, 2, 4])), 61),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 61),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 61),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 61),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9])), 116),
    (.basic (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 10, 13])), 116),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 100),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12])), 100),
    (.basic (.pos (.contact 0 1)), 248),
    (.basic (.pos (.contact 0 2)), 142),
    (.basic (.pos (.contact 0 3)), 90),
    (.basic (.pos (.contact 0 4)), 232),
    (.basic (.pos (.contact 0 5)), 232),
    (.basic (.pos (.nosilent 0 7 1 2)), 364),
    (.basic (.pos (.nosilent 0 8 1 3)), 312),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 53),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 53),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 14])), 52),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 316),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 116),
    (.basic (.pos (.sees 2 3 [4, 10, 11, 13])), 8),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 108),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 3 3 [4, 10, 11, 13])), 108),
    (.basic (.pos (.sees 3 4 [5, 10, 12, 13])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 8, 13])), 53),
    (.basic (.pos (.sees 4 1 [2, 7, 9, 14])), 53),
    (.basic (.pos (.sees 4 2 [3, 8, 9, 14])), 53),
    (.basic (.pos (.sees 5 0 [1, 7, 8, 13])), 53),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 14])), 53),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 14])), 53),
    (.basic (.pos (.sees 6 0 [1, 7, 8, 13])), 30),
    (.basic (.pos (.sees 11 4 [5, 10, 12, 13])), 106),
    (.basic (.pos (.sees 12 3 [4, 10, 11, 13])), 106),
    (.line 0 9 [0, 2, 3, 9] 1 (-4) (26), 78),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 96),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 36),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 36),
    (.line 0 13 [0, 1, 4, 5, 10, 13] 0 (-1) (1), 480),
    (.line 0 14 [0, 2, 3, 6, 9, 14] 1 (-5) (38), 38) ]

theorem contact15783Leaf0_closed : Contact.Closed contact15783 [] :=
  Contact.leaf contact15783Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15783_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (6, 1), (24, 1), (40, 1), (48, 1), (25, 1), (38, 1)] :=
  Contact.dead contact15783_plainE (by decide +kernel) contact15783Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 6, 24, 40, 48, 25, 38]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
