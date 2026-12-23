import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15804. A private group that is empty is not listed. -/
def contact15804 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 5}, {0, 1, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15804_nz : NeZero contact15804.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15804_plainE : contact15804.plainE := by
  decide +kernel

def contact15804Leaf0 : List (Contact.Entry contact15804.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.floor {5} [0, 6])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 3),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 4),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 3),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 8),
    (.basic (.pos (.nosilent 0 8 1 3)), 4),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 14])), 4),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 14])), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 8) ]

theorem contact15804Leaf0_closed : Contact.Closed contact15804 [] :=
  Contact.leaf contact15804Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15804_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (24, 1), (40, 1), (35, 1), (52, 1)] :=
  Contact.dead contact15804_plainE (by decide +kernel) contact15804Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 24, 40, 35, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
