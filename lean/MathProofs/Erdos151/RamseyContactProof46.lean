import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15824. A private group that is empty is not listed. -/
def contact15824 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 3}, {2, 4}, {4, 5}, {0, 4, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15824_nz : NeZero contact15824.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15824_plainE : contact15824.plainE := by
  decide +kernel

def contact15824Leaf0 : List (Contact.Entry contact15824.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 432),
    (.basic (.pos (.cap 2)), 144),
    (.basic (.pos (.cap 3)), 144),
    (.basic (.pos (.cap 4)), 144),
    (.basic (.pos (.cap 5)), 76),
    (.basic (.pos (.cap 6)), 32),
    (.basic (.pos (.paircap 10 12)), 32),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 10])), 32),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 11])), 15),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9, 10])), 144),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 11])), 76),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 32),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 76),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9])), 32),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11])), 44),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12, 14])), 60),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 14])), 32),
    (.basic (.pos (.contact 0 1)), 288),
    (.basic (.pos (.contact 0 3)), 76),
    (.basic (.pos (.contact 0 4)), 76),
    (.basic (.pos (.contact 0 5)), 136),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 112),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 44),
    (.basic (.pos (.pair 2 5 (none : Option (Fin 15)))), 36),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 292),
    (.basic (.pos (.sees 2 4 [5, 11, 12, 13, 14])), 32),
    (.basic (.pos (.sees 2 5 [6, 12, 13, 14])), 112),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 32),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 112),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 100),
    (.basic (.pos (.sees 4 5 [6, 12, 13, 14])), 44),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 76),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 32),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 144),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 36),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 36),
    (.line 0 10 [0, 3, 4, 10] 1 (-4) (26), 36),
    (.line 0 11 [0, 3, 5, 11] 1 (-4) (26), 53),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 8),
    (.line 0 13 [0, 1, 5, 6, 12, 13] 0 (-1) (1), 140),
    (.line 0 14 [0, 4, 5, 6, 12, 14] 1 (-5) (38), 8) ]

theorem contact15824Leaf0_closed : Contact.Closed contact15824 [] :=
  Contact.leaf contact15824Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15824_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (12, 1), (20, 1), (48, 1), (49, 1), (56, 1)] :=
  Contact.dead contact15824_plainE (by decide +kernel) contact15824Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 12, 20, 48, 49, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
