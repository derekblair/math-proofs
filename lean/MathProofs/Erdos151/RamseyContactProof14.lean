import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15792. A private group that is empty is not listed. -/
def contact15792 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {2, 3, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15792_nz : NeZero contact15792.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15792_plainE : contact15792.plainE := by
  decide +kernel

def contact15792Leaf0 : List (Contact.Entry contact15792.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 324),
    (.basic (.pos (.cap 2)), 116),
    (.basic (.pos (.cap 3)), 92),
    (.basic (.pos (.cap 4)), 92),
    (.basic (.pos (.cap 5)), 92),
    (.basic (.pos (.paircap 6 12)), 64),
    (.basic (.pos (.paircap 11 12)), 64),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 44),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 20),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 43),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 22),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 20),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 48),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 72),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 44),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 72),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10, 12])), 92),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 13])), 28),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14])), 64),
    (.basic (.pos (.contact 0 1)), 188),
    (.basic (.pos (.contact 0 3)), 48),
    (.basic (.pos (.contact 0 4)), 68),
    (.basic (.pos (.contact 0 5)), 40),
    (.basic (.pos (.nosilent 0 7 1 2)), 208),
    (.basic (.pos (.nosilent 0 8 1 3)), 232),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 28),
    (.basic (.pos (.sees 0 5 [6, 11, 13, 14])), 232),
    (.basic (.pos (.sees 2 5 [6, 11, 13, 14])), 116),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10])), 20),
    (.basic (.pos (.sees 3 3 [4, 9, 12, 13, 14])), 28),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 92),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 92),
    (.basic (.pos (.sees 5 5 [6, 11, 13, 14])), 28),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 29),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 22),
    (.line 0 12 [0, 4, 5, 12] 1 (-4) (26), 28) ]

theorem contact15792Leaf0_closed : Contact.Closed contact15792 [] :=
  Contact.leaf contact15792Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15792_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (36, 1), (24, 1), (44, 1), (56, 1)] :=
  Contact.dead contact15792_plainE (by decide +kernel) contact15792Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 36, 24, 44, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
