import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15842. A private group that is empty is not listed. -/
def contact15842 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 4, 5}, {1, 2, 3}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15842_nz : NeZero contact15842.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15842_plainE : contact15842.plainE := by
  decide +kernel

def contact15842Leaf0 : List (Contact.Entry contact15842.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 640),
    (.basic (.pos (.cap 2)), 144),
    (.basic (.pos (.cap 3)), 192),
    (.basic (.pos (.cap 4)), 192),
    (.basic (.pos (.cap 5)), 60),
    (.basic (.pos (.cap 6)), 68),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 8),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 60),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 84),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9, 14])), 192),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 60),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 68),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 95),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 97),
    (.basic (.pos (.contact 0 1)), 496),
    (.basic (.pos (.contact 0 2)), 16),
    (.basic (.pos (.contact 0 3)), 207),
    (.basic (.pos (.contact 0 4)), 209),
    (.basic (.pos (.contact 0 5)), 260),
    (.basic (.pos (.contact 0 6)), 236),
    (.basic (.pos (.nosilent 0 7 1 2)), 208),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 95),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 97),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 84),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 60),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 97),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 95),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 95),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 13])), 97),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 60),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 60),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 68),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 68),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 144),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 76),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 76),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 97),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 95),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 128),
    (.line 0 13 [0, 1, 5, 6, 12, 13] 0 (-1) (1), 640),
    (.line 0 14 [0, 2, 3, 4, 8, 9, 14] 0 (-1) (1), 448) ]

theorem contact15842Leaf0_closed : Contact.Closed contact15842 [] :=
  Contact.leaf contact15842Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15842_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (49, 1), (14, 1)] :=
  Contact.dead contact15842_plainE (by decide +kernel) contact15842Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 49, 14]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
