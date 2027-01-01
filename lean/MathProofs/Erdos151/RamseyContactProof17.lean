import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15795. A private group that is empty is not listed. -/
def contact15795 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {2, 3, 4}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15795_nz : NeZero contact15795.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15795_plainE : contact15795.plainE := by
  decide +kernel

def contact15795Leaf0 : List (Contact.Entry contact15795.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 32),
    (.basic (.pos (.cap 2)), 12),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.cap 5)), 8),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 6),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 4),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 6),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 3),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 10])), 8),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 13])), 8),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14])), 8),
    (.basic (.pos (.contact 0 1)), 20),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.nosilent 0 8 1 3)), 24),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 13, 14])), 4),
    (.basic (.pos (.sees 0 4 [5, 10, 13, 14])), 12),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 2 2 [3, 8, 11, 13])), 4),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 8),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 1) ]

theorem contact15795Leaf0_closed : Contact.Closed contact15795 [] :=
  Contact.leaf contact15795Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15795_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (36, 1), (40, 1), (28, 1), (56, 1)] :=
  Contact.dead contact15795_plainE (by decide +kernel) contact15795Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 36, 40, 28, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
