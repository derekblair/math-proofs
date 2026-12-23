import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15788. A private group that is empty is not listed. -/
def contact15788 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 3}, {4, 5}, {2, 3, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15788_nz : NeZero contact15788.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15788_plainE : contact15788.plainE := by
  decide +kernel

def contact15788Leaf0 : List (Contact.Entry contact15788.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 48),
    (.basic (.pos (.cap 2)), 24),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 12),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 6),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 6),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 11])), 1),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 8),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 12),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 13])), 12),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12, 14])), 12),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 16),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.nosilent 0 7 1 2)), 24),
    (.basic (.pos (.nosilent 0 8 1 3)), 28),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 36),
    (.basic (.pos (.sees 2 5 [6, 12, 13, 14])), 12),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10])), 8),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 8),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 12),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 6),
    (.line 0 11 [0, 3, 4, 11] 1 (-4) (26), 7) ]

theorem contact15788Leaf0_closed : Contact.Closed contact15788 [] :=
  Contact.leaf contact15788Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15788_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (12, 1), (48, 1), (44, 1), (52, 1)] :=
  Contact.dead contact15788_plainE (by decide +kernel) contact15788Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 12, 48, 44, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
