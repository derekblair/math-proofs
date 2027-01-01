import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15846. A private group that is empty is not listed. -/
def contact15846 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {0, 3, 5}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15846_nz : NeZero contact15846.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15846_plainE : contact15846.plainE := by
  decide +kernel

def contact15846Leaf0 : List (Contact.Entry contact15846.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 56),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 4)), 20),
    (.basic (.pos (.cap 5)), 20),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 8),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 5),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 12),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 12),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 11),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 8),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 11])), 20),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 12])), 8),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 14])), 8),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 11, 12, 14])), 8),
    (.basic (.pos (.contact 0 1)), 48),
    (.basic (.pos (.contact 0 2)), 20),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 48),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 16),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 24),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 12),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 12),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 12),
    (.basic (.pos (.sees 5 5 [6, 12, 13, 14])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 8),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 7),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 4),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 4, 6, 12, 13] 0 (-1) (1), 32) ]

theorem contact15846Leaf0_closed : Contact.Closed contact15846 [] :=
  Contact.leaf contact15846Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15846_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (24, 1), (40, 1), (41, 1), (50, 1)] :=
  Contact.dead contact15846_plainE (by decide +kernel) contact15846Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 24, 40, 41, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
