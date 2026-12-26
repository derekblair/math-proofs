import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15845. A private group that is empty is not listed. -/
def contact15845 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {0, 1, 5}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15845_nz : NeZero contact15845.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15845_plainE : contact15845.plainE := by
  decide +kernel

def contact15845Leaf0 : List (Contact.Entry contact15845.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 152),
    (.basic (.pos (.cap 2)), 32),
    (.basic (.pos (.cap 3)), 68),
    (.basic (.pos (.cap 4)), 68),
    (.basic (.pos (.cap 5)), 32),
    (.basic (.pos (.cap 6)), 32),
    (.basic (.pos (.paircap 5 9)), 36),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 32),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 23),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 32),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 32),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 11])), 68),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 12])), 32),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 14])), 32),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 11, 12, 14])), 32),
    (.basic (.pos (.contact 0 1)), 120),
    (.basic (.pos (.contact 0 2)), 20),
    (.basic (.pos (.contact 0 3)), 16),
    (.basic (.pos (.contact 0 4)), 16),
    (.basic (.pos (.contact 0 6)), 16),
    (.basic (.pos (.nosilent 0 7 1 2)), 120),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 36),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 36),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 52),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 36),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 32),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 36),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 32),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13, 14])), 36),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 32),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 32),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 13),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 4),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 4),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 116) ]

theorem contact15845Leaf0_closed : Contact.Closed contact15845 [] :=
  Contact.leaf contact15845Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15845_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (24, 1), (40, 1), (35, 1), (50, 1)] :=
  Contact.dead contact15845_plainE (by decide +kernel) contact15845Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 24, 40, 35, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
