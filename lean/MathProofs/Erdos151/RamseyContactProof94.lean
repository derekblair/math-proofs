import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15872. A private group that is empty is not listed. -/
def contact15872 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 4, 5}, {1, 2, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15872_nz : NeZero contact15872.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15872_plainE : contact15872.plainE := by
  decide +kernel

def contact15872Leaf0 : List (Contact.Entry contact15872.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 81),
    (.basic (.pos (.cap 2)), 15),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 26),
    (.basic (.pos (.cap 5)), 26),
    (.basic (.pos (.cap 6)), 23),
    (.basic (.pos (.cap 10)), 3),
    (.basic (.pos (.paircap 8 10)), 12),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 15),
    (.basic (.pos (.floor {1, 3} [0, 2, 4])), 9),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 9),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 8),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 8),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 14])), 10),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 3),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12])), 3),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 12),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12])), 12),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 26),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 15),
    (.basic (.pos (.contact 0 1)), 66),
    (.basic (.pos (.contact 0 4)), 12),
    (.basic (.pos (.contact 0 5)), 12),
    (.basic (.pos (.contact 0 6)), 24),
    (.basic (.pos (.nosilent 0 7 1 2)), 47),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 11),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 1 [2, 7, 8, 14])), 19),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 14])), 31),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 12),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 12),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 15),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 11),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 26),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 11),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 14])), 12),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 14])), 11),
    (.basic (.pos (.sees 10 0 [1, 7, 13])), 3),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 8),
    (.line 0 13 [0, 1, 5, 6, 12, 13] 0 (-1) (1), 81),
    (.line 0 14 [0, 2, 3, 5, 8, 14] 1 (-5) (38), 1) ]

theorem contact15872Leaf0_closed : Contact.Closed contact15872 [] :=
  Contact.leaf contact15872Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15872_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (49, 1), (22, 1)] :=
  Contact.dead contact15872_plainE (by decide +kernel) contact15872Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 49, 22]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
