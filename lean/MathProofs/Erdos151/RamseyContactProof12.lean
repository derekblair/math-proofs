import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15790. A private group that is empty is not listed. -/
def contact15790 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 3}, {4, 5}, {2, 4, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15790_nz : NeZero contact15790.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15790_plainE : contact15790.plainE := by
  decide +kernel

def contact15790Leaf0 : List (Contact.Entry contact15790.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 48),
    (.basic (.pos (.cap 2)), 24),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 12),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 6),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 6),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 11])), 1),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 8),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 12),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 11])), 12),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 12),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 16),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.nosilent 0 7 1 2)), 24),
    (.basic (.pos (.nosilent 0 8 1 3)), 28),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 48),
    (.basic (.pos (.sees 2 5 [6, 12, 13, 14])), 24),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10])), 8),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 20),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 6),
    (.line 0 11 [0, 3, 4, 11] 1 (-4) (26), 7) ]

theorem contact15790Leaf0_closed : Contact.Closed contact15790 [] :=
  Contact.leaf contact15790Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15790_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (12, 1), (48, 1), (52, 1), (56, 1)] :=
  Contact.dead contact15790_plainE (by decide +kernel) contact15790Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 12, 48, 52, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
