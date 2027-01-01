import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15859. A private group that is empty is not listed. -/
def contact15859 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 5}, {1, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15859_nz : NeZero contact15859.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15859_plainE : contact15859.plainE := by
  decide +kernel

def contact15859Leaf0 : List (Contact.Entry contact15859.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 12),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 4)), 12),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 12),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 17),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 13),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 17),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 4),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 14])), 12),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 12),
    (.basic (.pos (.contact 0 1)), 48),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 16),
    (.basic (.pos (.contact 0 6)), 36),
    (.basic (.pos (.nosilent 0 7 1 2)), 32),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 20),
    (.basic (.pos (.sees 0 1 [2, 7, 8, 14])), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 16),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 12),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 20),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 12),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 12),
    (.basic (.pos (.sees 14 2 [3, 8, 9, 10])), 8),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 7),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 12),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 8),
    (.line 0 13 [0, 1, 4, 6, 11, 13] 0 (-1) (1), 60) ]

theorem contact15859Leaf0_closed : Contact.Closed contact15859 [] :=
  Contact.leaf contact15859Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15859_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (41, 1), (26, 1)] :=
  Contact.dead contact15859_plainE (by decide +kernel) contact15859Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 41, 26]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
