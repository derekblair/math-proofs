import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15830. A private group that is empty is not listed. -/
def contact15830 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {4, 5}, {0, 1, 3}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15830_nz : NeZero contact15830.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15830_plainE : contact15830.plainE := by
  decide +kernel

def contact15830Leaf0 : List (Contact.Entry contact15830.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 180),
    (.basic (.pos (.cap 2)), 84),
    (.basic (.pos (.cap 3)), 88),
    (.basic (.pos (.cap 8)), 40),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 44),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 20),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 4),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 47),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 48),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 40),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 40),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 40),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 11])), 40),
    (.basic (.pos (.contact 0 1)), 96),
    (.basic (.pos (.contact 0 4)), 96),
    (.basic (.pos (.nosilent 0 7 1 2)), 96),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 8),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 88),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 92),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 40),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 44),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 40),
    (.basic (.pos (.sees 3 3 [4, 9, 13, 14])), 48),
    (.basic (.pos (.sees 12 2 [3, 8, 10, 11])), 40),
    (.basic (.pos (.sees 14 2 [3, 8, 10, 11])), 40),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 12),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 24),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 2, 4, 7, 9, 13] 0 (-1) (2), 180) ]

theorem contact15830Leaf0_closed : Contact.Closed contact15830 [] :=
  Contact.leaf contact15830Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15830_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (36, 1), (48, 1), (11, 1), (56, 1)] :=
  Contact.dead contact15830_plainE (by decide +kernel) contact15830Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 36, 48, 11, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
