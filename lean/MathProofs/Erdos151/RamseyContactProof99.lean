import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15877. A private group that is empty is not listed. -/
def contact15877 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15877_nz : NeZero contact15877.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15877_plainE : contact15877.plainE := by
  decide +kernel

def contact15877Leaf0 : List (Contact.Entry contact15877.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 56),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 4)), 20),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.paircap 7 12)), 4),
    (.basic (.pos (.paircap 9 11)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 3),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 2),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 10])), 3),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 6),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 10])), 20),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7, 9])), 8),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9])), 12),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8])), 4),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 12),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11])), 4),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12])), 8),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 7, 9, 11, 12])), 4),
    (.basic (.pos (.contact 0 1)), 52),
    (.basic (.pos (.contact 0 2)), 8),
    (.basic (.pos (.contact 0 5)), 12),
    (.basic (.pos (.pair 1 2 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 3 [4, 8, 10, 14])), 12),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 24),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 16),
    (.basic (.pos (.sees 3 0 [1, 13, 14])), 20),
    (.basic (.pos (.sees 4 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 4 4 [5, 9, 12, 13])), 8),
    (.basic (.pos (.sees 4 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 5 0 [1, 13, 14])), 12),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 4),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 3, 4, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 4),
    (.line 0 13 [0, 1, 2, 5, 9, 13] 0 (-1) (1), 56),
    (.line 0 14 [0, 1, 4, 6, 14] 1 (-4) (38), 4) ]

theorem contact15877Leaf0_closed : Contact.Closed contact15877 [] :=
  Contact.leaf contact15877Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15877_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 1), (10, 1), (18, 1), (12, 1), (36, 1), (48, 1), (19, 1), (41, 1)] :=
  Contact.dead contact15877_plainE (by decide +kernel) contact15877Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 18, 12, 36, 48, 19, 41]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
