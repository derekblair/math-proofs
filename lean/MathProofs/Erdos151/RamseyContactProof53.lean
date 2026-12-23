import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15831. A private group that is empty is not listed. -/
def contact15831 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {2, 5}, {4, 5}, {0, 3, 4}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15831_nz : NeZero contact15831.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15831_plainE : contact15831.plainE := by
  decide +kernel

def contact15831Leaf0 : List (Contact.Entry contact15831.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 1880),
    (.basic (.pos (.cap 2)), 776),
    (.basic (.pos (.cap 3)), 732),
    (.basic (.pos (.cap 4)), 72),
    (.basic (.pos (.cap 5)), 172),
    (.basic (.pos (.cap 6)), 172),
    (.basic (.pos (.cap 8)), 252),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 524),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 334),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 100),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 147),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 265),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 252),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 324),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 352),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 11])), 424),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9])), 172),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 11, 12])), 100),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 14])), 72),
    (.basic (.pos (.contact 0 1)), 1032),
    (.basic (.pos (.contact 0 3)), 244),
    (.basic (.pos (.contact 0 5)), 760),
    (.basic (.pos (.nosilent 0 7 1 2)), 1104),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 156),
    (.basic (.pos (.sees 0 3 [4, 9, 13, 14])), 960),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13, 14])), 44),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 804),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13, 14])), 424),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 352),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 324),
    (.basic (.pos (.sees 3 3 [4, 9, 13, 14])), 408),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 100),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 72),
    (.basic (.pos (.sees 5 3 [4, 9, 13, 14])), 100),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 172),
    (.basic (.pos (.sees 12 2 [3, 8, 10, 11])), 252),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 9])), 252),
    (.basic (.pos (.sees 14 2 [3, 8, 10, 11])), 252),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 156),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 18),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 233),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 43),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 172),
    (.line 0 13 [0, 1, 4, 5, 13] 1 (-4) (38), 72) ]

theorem contact15831Leaf0_closed : Contact.Closed contact15831 [] :=
  Contact.leaf contact15831Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15831_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (36, 1), (48, 1), (25, 1), (56, 1)] :=
  Contact.dead contact15831_plainE (by decide +kernel) contact15831Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 36, 48, 25, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
