import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15844. A private group that is empty is not listed. -/
def contact15844 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {0, 1, 5}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15844_nz : NeZero contact15844.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15844_plainE : contact15844.plainE := by
  decide +kernel

def contact15844Leaf0 : List (Contact.Entry contact15844.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.paircap 5 9)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 4),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 4),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 11])), 4),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 8),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 4),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 4),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 4),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 4) ]

theorem contact15844Leaf0_closed : Contact.Closed contact15844 [] :=
  Contact.leaf contact15844Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15844_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (24, 1), (40, 1), (35, 1), (49, 1)] :=
  Contact.dead contact15844_plainE (by decide +kernel) contact15844Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 24, 40, 35, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
