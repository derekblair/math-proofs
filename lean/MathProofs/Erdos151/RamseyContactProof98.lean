import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15876. A private group that is empty is not listed. -/
def contact15876 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {0, 1, 3}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15876_nz : NeZero contact15876.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15876_plainE : contact15876.plainE := by
  decide +kernel

def contact15876Leaf0 : List (Contact.Entry contact15876.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 132),
    (.basic (.pos (.cap 2)), 48),
    (.basic (.pos (.cap 3)), 44),
    (.basic (.pos (.cap 4)), 36),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 24),
    (.basic (.pos (.paircap 7 12)), 12),
    (.basic (.pos (.paircap 9 11)), 12),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 27),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 18),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 9),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 10])), 36),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 11])), 12),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9])), 12),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8])), 24),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 12),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 10, 11])), 24),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 7, 9, 11, 12])), 12),
    (.basic (.pos (.contact 0 1)), 132),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 4)), 40),
    (.basic (.pos (.contact 0 5)), 48),
    (.basic (.pos (.contact 0 6)), 40),
    (.basic (.pos (.pair 1 2 (none : Option (Fin 15)))), 24),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 32),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 36),
    (.basic (.pos (.sees 0 2 [3, 7, 10, 11])), 20),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 24),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 24),
    (.basic (.pos (.sees 3 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 3 4 [5, 9, 12, 14])), 32),
    (.basic (.pos (.sees 4 4 [5, 9, 12, 14])), 24),
    (.basic (.pos (.sees 4 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 5 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 24),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 5),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 12),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 18),
    (.line 0 10 [0, 3, 4, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 11),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 24),
    (.line 0 13 [0, 1, 2, 4, 8, 13] 0 (-1) (1), 132),
    (.line 0 14 [0, 1, 5, 6, 12, 14] 0 (-1) (1), 132) ]

theorem contact15876Leaf0_closed : Contact.Closed contact15876 [] :=
  Contact.leaf contact15876Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15876_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 1), (10, 1), (18, 1), (12, 1), (36, 1), (48, 1), (11, 1), (49, 1)] :=
  Contact.dead contact15876_plainE (by decide +kernel) contact15876Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 18, 12, 36, 48, 11, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
