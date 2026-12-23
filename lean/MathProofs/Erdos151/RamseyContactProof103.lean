import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15881. A private group that is empty is not listed. -/
def contact15881 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15881_nz : NeZero contact15881.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15881_plainE : contact15881.plainE := by
  decide +kernel

def contact15881Leaf0 : List (Contact.Entry contact15881.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 3),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 11])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12])), 4),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 14])), 4),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 4),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 2, 3, 7, 13] 0 (-1) (1), 8) ]

theorem contact15881Leaf0_closed : Contact.Closed contact15881 [] :=
  Contact.leaf contact15881Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15881_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 1), (10, 1), (18, 1), (36, 1), (40, 1), (48, 1), (7, 1), (25, 1)] :=
  Contact.dead contact15881_plainE (by decide +kernel) contact15881Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 18, 36, 40, 48, 7, 25]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
