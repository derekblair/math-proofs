import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15837. A private group that is empty is not listed. -/
def contact15837 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15837_nz : NeZero contact15837.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15837_plainE : contact15837.plainE := by
  decide +kernel

def contact15837Leaf0 : List (Contact.Entry contact15837.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 28),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.paircap 8 11)), 4),
    (.basic (.pos (.paircap 10 11)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 5),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 3),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 4),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 4),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 1),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 4),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 4),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 11, 14])), 4),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 14])), 4),
    (.basic (.pos (.contact 0 1)), 20),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 5)), 12),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 4),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 12),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 8),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 28) ]

theorem contact15837Leaf0_closed : Contact.Closed contact15837 [] :=
  Contact.leaf contact15837Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15837_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (21, 1), (44, 1)] :=
  Contact.dead contact15837_plainE (by decide +kernel) contact15837Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 21, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
