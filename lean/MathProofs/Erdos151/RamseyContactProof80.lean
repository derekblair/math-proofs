import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15858. A private group that is empty is not listed. -/
def contact15858 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 5}, {1, 2, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15858_nz : NeZero contact15858.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15858_plainE : contact15858.plainE := by
  decide +kernel

def contact15858Leaf0 : List (Contact.Entry contact15858.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 360),
    (.basic (.pos (.cap 2)), 120),
    (.basic (.pos (.cap 3)), 68),
    (.basic (.pos (.cap 4)), 20),
    (.basic (.pos (.cap 5)), 100),
    (.basic (.pos (.cap 6)), 52),
    (.basic (.pos (.paircap 5 8)), 20),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 120),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 5),
    (.basic (.pos (.floor {1, 3} [0, 2, 4])), 20),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 52),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 20),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10, 14])), 120),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12])), 100),
    (.basic (.pos (.contact 0 1)), 240),
    (.basic (.pos (.contact 0 3)), 124),
    (.basic (.pos (.contact 0 4)), 200),
    (.basic (.pos (.contact 0 5)), 140),
    (.basic (.pos (.contact 0 6)), 136),
    (.basic (.pos (.nosilent 0 7 1 2)), 240),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 68),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 100),
    (.basic (.pos (.sees 2 3 [4, 9, 11, 13])), 100),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 20),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 68),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 20),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 20),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 13])), 100),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 52),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 10, 14])), 52),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 43),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 68),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 48),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 72),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 52),
    (.line 0 13 [0, 1, 4, 6, 11, 13] 0 (-1) (1), 360),
    (.line 0 14 [0, 2, 3, 5, 8, 10, 14] 0 (-1) (1), 240) ]

theorem contact15858Leaf0_closed : Contact.Closed contact15858 [] :=
  Contact.leaf contact15858Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15858_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (41, 1), (22, 1)] :=
  Contact.dead contact15858_plainE (by decide +kernel) contact15858Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 41, 22]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
