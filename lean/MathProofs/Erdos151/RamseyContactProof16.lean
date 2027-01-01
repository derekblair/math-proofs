import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15794. A private group that is empty is not listed. -/
def contact15794 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {1, 3, 4}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15794_nz : NeZero contact15794.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15794_plainE : contact15794.plainE := by
  decide +kernel

def contact15794Leaf0 : List (Contact.Entry contact15794.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 1088),
    (.basic (.pos (.cap 2)), 388),
    (.basic (.pos (.cap 3)), 388),
    (.basic (.pos (.cap 4)), 316),
    (.basic (.pos (.cap 5)), 312),
    (.basic (.pos (.paircap 5 9)), 4),
    (.basic (.pos (.floor {2} [0, 3])), 244),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 191),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 24),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 70),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 20),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 388),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 292),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 96),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 10, 13])), 316),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 14])), 292),
    (.basic (.pos (.contact 0 1)), 700),
    (.basic (.pos (.contact 0 3)), 44),
    (.basic (.pos (.contact 0 4)), 340),
    (.basic (.pos (.contact 0 5)), 368),
    (.basic (.pos (.nosilent 0 7 1 2)), 700),
    (.basic (.pos (.nosilent 0 8 1 3)), 700),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 676),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 388),
    (.basic (.pos (.sees 3 3 [4, 9, 12, 13])), 96),
    (.basic (.pos (.sees 3 4 [5, 10, 13, 14])), 292),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 316),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 312),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 96),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 97),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 6),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 24),
    (.line 0 13 [0, 2, 4, 5, 9, 10, 13] 0 (-1) (1), 772),
    (.line 0 14 [0, 3, 5, 6, 11, 14] 1 (-5) (38), 20) ]

theorem contact15794Leaf0_closed : Contact.Closed contact15794 [] :=
  Contact.leaf contact15794Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15794_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (36, 1), (40, 1), (26, 1), (52, 1)] :=
  Contact.dead contact15794_plainE (by decide +kernel) contact15794Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 36, 40, 26, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
