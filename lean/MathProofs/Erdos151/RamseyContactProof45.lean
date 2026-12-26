import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15823. A private group that is empty is not listed. -/
def contact15823 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 4}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15823_nz : NeZero contact15823.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15823_plainE : contact15823.plainE := by
  decide +kernel

def contact15823Leaf0 : List (Contact.Entry contact15823.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 1360),
    (.basic (.pos (.cap 2)), 292),
    (.basic (.pos (.cap 3)), 292),
    (.basic (.pos (.cap 4)), 588),
    (.basic (.pos (.cap 5)), 324),
    (.basic (.pos (.cap 6)), 324),
    (.basic (.pos (.paircap 9 12)), 264),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 292),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 211),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 16),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 222),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 292),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 292),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 324),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 13])), 292),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 12, 13, 14])), 292),
    (.basic (.pos (.contact 0 1)), 776),
    (.basic (.pos (.contact 0 2)), 32),
    (.basic (.pos (.contact 0 4)), 152),
    (.basic (.pos (.contact 0 5)), 296),
    (.basic (.pos (.nosilent 0 7 1 2)), 344),
    (.basic (.pos (.nosilent 0 8 1 3)), 584),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 296),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 32),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.pair 3 6 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 140),
    (.basic (.pos (.sees 0 2 [3, 8, 13, 14])), 484),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13, 14])), 152),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 432),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 292),
    (.basic (.pos (.sees 4 2 [3, 8, 13, 14])), 296),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 292),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13])), 32),
    (.basic (.pos (.sees 5 2 [3, 8, 13, 14])), 32),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 308),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 16),
    (.basic (.pos (.sees 6 2 [3, 8, 13, 14])), 16),
    (.basic (.pos (.sees 12 3 [4, 9, 10, 11])), 264),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 292),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 85),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 74),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 32) ]

theorem contact15823Leaf0_closed : Contact.Closed contact15823 [] :=
  Contact.leaf contact15823Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15823_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (24, 1), (40, 1), (48, 1), (22, 1), (52, 1)] :=
  Contact.dead contact15823_plainE (by decide +kernel) contact15823Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 24, 40, 48, 22, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
