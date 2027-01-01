import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15778. A private group that is empty is not listed. -/
def contact15778 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 4}, {2, 4}, {3, 5}, {1, 3, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15778_nz : NeZero contact15778.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15778_plainE : contact15778.plainE := by
  decide +kernel

def contact15778Leaf0 : List (Contact.Entry contact15778.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 1)), 10),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 1),
    (.basic (.pos (.floor {0, 3} [0, 1, 4, 9])), 10),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 12),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10])), 9),
    (.basic (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 11])), 9),
    (.basic (.pos (.contact 0 1)), 4),
    (.basic (.pos (.contact 0 2)), 11),
    (.basic (.pos (.contact 0 3)), 11),
    (.basic (.pos (.contact 0 4)), 2),
    (.basic (.pos (.nosilent 0 7 1 2)), 14),
    (.basic (.pos (.nosilent 0 8 1 3)), 12),
    (.basic (.pos (.nosilent 0 9 1 4)), 14),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 1),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 24),
    (.basic (.pos (.sees 1 4 [5, 10, 11, 14])), 1),
    (.basic (.pos (.sees 1 5 [6, 12, 13, 14])), 9),
    (.basic (.pos (.sees 5 0 [1, 7, 8, 9])), 3),
    (.basic (.pos (.sees 5 5 [6, 12, 13, 14])), 12),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 1),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 3, 5, 11] 1 (-4) (26), 3) ]

theorem contact15778Leaf0_closed : Contact.Closed contact15778 [] :=
  Contact.leaf contact15778Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15778_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (9, 1), (18, 1), (20, 1), (40, 1), (42, 1), (52, 1)] :=
  Contact.dead contact15778_plainE (by decide +kernel) contact15778Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 9, 18, 20, 40, 42, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
