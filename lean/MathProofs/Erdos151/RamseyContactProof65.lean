import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15843. A private group that is empty is not listed. -/
def contact15843 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 4, 5}, {2, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15843_nz : NeZero contact15843.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15843_plainE : contact15843.plainE := by
  decide +kernel

def contact15843Leaf0 : List (Contact.Entry contact15843.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 72),
    (.basic (.pos (.cap 2)), 32),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 20),
    (.basic (.pos (.cap 5)), 20),
    (.basic (.pos (.cap 9)), 16),
    (.basic (.pos (.paircap 9 10)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 15),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 20),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 4),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 7),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 16),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 12),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 20),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 5)), 24),
    (.basic (.pos (.contact 0 6)), 32),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 14])), 32),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 20),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13, 14])), 12),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 20),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 20),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 16),
    (.basic (.pos (.sees 12 3 [4, 9, 11, 14])), 16),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 16),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 13),
    (.line 0 13 [0, 1, 5, 6, 12, 13] 0 (-1) (1), 72) ]

theorem contact15843Leaf0_closed : Contact.Closed contact15843 [] :=
  Contact.leaf contact15843Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15843_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (49, 1), (28, 1)] :=
  Contact.dead contact15843_plainE (by decide +kernel) contact15843Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 49, 28]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
