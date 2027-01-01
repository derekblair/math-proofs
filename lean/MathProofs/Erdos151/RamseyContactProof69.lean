import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15847. A private group that is empty is not listed. -/
def contact15847 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {0, 4, 5}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15847_nz : NeZero contact15847.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15847_plainE : contact15847.plainE := by
  decide +kernel

def contact15847Leaf0 : List (Contact.Entry contact15847.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 728),
    (.basic (.pos (.cap 2)), 92),
    (.basic (.pos (.cap 3)), 244),
    (.basic (.pos (.cap 4)), 244),
    (.basic (.pos (.cap 5)), 244),
    (.basic (.pos (.cap 6)), 92),
    (.basic (.pos (.paircap 8 13)), 92),
    (.basic (.pos (.paircap 9 13)), 152),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 92),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 113),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 92),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 92),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 131),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 92),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 11])), 244),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 12])), 92),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 14])), 92),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 11, 12, 14])), 92),
    (.basic (.pos (.contact 0 1)), 552),
    (.basic (.pos (.contact 0 2)), 64),
    (.basic (.pos (.contact 0 3)), 88),
    (.basic (.pos (.contact 0 4)), 88),
    (.basic (.pos (.contact 0 5)), 156),
    (.basic (.pos (.nosilent 0 7 1 2)), 400),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 152),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 152),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 68),
    (.basic (.pos (.sees 0 1 [2, 7, 8, 14])), 236),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 308),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 92),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 152),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 92),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 152),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 92),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 152),
    (.basic (.pos (.sees 5 5 [6, 12, 13, 14])), 68),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 14])), 92),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 12])), 152),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 39),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 60),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 60),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 60),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 21),
    (.line 0 13 [0, 1, 5, 6, 13] 1 (-4) (38), 84) ]

theorem contact15847Leaf0_closed : Contact.Closed contact15847 [] :=
  Contact.leaf contact15847Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15847_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (24, 1), (40, 1), (49, 1), (50, 1)] :=
  Contact.dead contact15847_plainE (by decide +kernel) contact15847Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 24, 40, 49, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
