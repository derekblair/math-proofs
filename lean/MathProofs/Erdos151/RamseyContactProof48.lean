import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15826. A private group that is empty is not listed. -/
def contact15826 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 4}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15826_nz : NeZero contact15826.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15826_plainE : contact15826.plainE := by
  decide +kernel

def contact15826Leaf0 : List (Contact.Entry contact15826.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 10),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 3),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 4),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 7),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 5),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 16),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 14])), 12),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 2 5 [6, 11, 13, 14])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 3 3 [4, 9, 12, 14])), 8),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 2),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 3, 6, 11, 13] 0 (-1) (1), 20) ]

theorem contact15826Leaf0_closed : Contact.Closed contact15826 [] :=
  Contact.leaf contact15826Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15826_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (36, 1), (24, 1), (37, 1), (56, 1)] :=
  Contact.dead contact15826_plainE (by decide +kernel) contact15826Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 36, 24, 37, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
