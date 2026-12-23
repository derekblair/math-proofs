import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15791. A private group that is empty is not listed. -/
def contact15791 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {1, 2, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15791_nz : NeZero contact15791.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15791_plainE : contact15791.plainE := by
  decide +kernel

def contact15791Leaf0 : List (Contact.Entry contact15791.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 260),
    (.basic (.pos (.cap 2)), 80),
    (.basic (.pos (.cap 3)), 68),
    (.basic (.pos (.cap 4)), 32),
    (.basic (.pos (.cap 5)), 32),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 40),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 28),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 60),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 31),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 60),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 60),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 40),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 12),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 11, 13])), 68),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10, 12])), 32),
    (.basic (.pos (.contact 0 1)), 152),
    (.basic (.pos (.contact 0 3)), 60),
    (.basic (.pos (.contact 0 4)), 20),
    (.basic (.pos (.contact 0 5)), 88),
    (.basic (.pos (.nosilent 0 7 1 2)), 180),
    (.basic (.pos (.nosilent 0 8 1 3)), 192),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 14])), 68),
    (.basic (.pos (.sees 0 5 [6, 11, 13, 14])), 192),
    (.basic (.pos (.sees 2 5 [6, 11, 13, 14])), 12),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10, 13])), 28),
    (.basic (.pos (.sees 3 3 [4, 9, 12, 14])), 40),
    (.basic (.pos (.sees 3 4 [5, 10, 12, 14])), 28),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 32),
    (.basic (.pos (.sees 4 5 [6, 11, 13, 14])), 32),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 32),
    (.basic (.pos (.sees 5 5 [6, 11, 13, 14])), 32),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 20),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 37),
    (.line 0 12 [0, 4, 5, 12] 1 (-4) (26), 32) ]

theorem contact15791Leaf0_closed : Contact.Closed contact15791 [] :=
  Contact.leaf contact15791Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15791_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (36, 1), (24, 1), (38, 1), (56, 1)] :=
  Contact.dead contact15791_plainE (by decide +kernel) contact15791Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 36, 24, 38, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
