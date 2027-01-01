import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15871. A private group that is empty is not listed. -/
def contact15871 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 3, 4}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15871_nz : NeZero contact15871.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15871_plainE : contact15871.plainE := by
  decide +kernel

def contact15871Leaf0 : List (Contact.Entry contact15871.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 3460),
    (.basic (.pos (.cap 2)), 760),
    (.basic (.pos (.cap 3)), 320),
    (.basic (.pos (.cap 4)), 1656),
    (.basic (.pos (.cap 5)), 864),
    (.basic (.pos (.cap 6)), 925),
    (.basic (.pos (.cap 10)), 320),
    (.basic (.pos (.cap 11)), 440),
    (.basic (.pos (.paircap 8 11)), 320),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 760),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 224),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 320),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 816),
    (.basic (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 10, 13])), 320),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 14])), 165),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 320),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 440),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10])), 320),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12])), 320),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 1245),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 11, 14])), 760),
    (.basic (.pos (.contact 0 1)), 2380),
    (.basic (.pos (.contact 0 2)), 480),
    (.basic (.pos (.contact 0 4)), 364),
    (.basic (.pos (.contact 0 5)), 1036),
    (.basic (.pos (.nosilent 0 7 1 2)), 2104),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 576),
    (.basic (.pos (.sees 0 1 [2, 7, 8, 14])), 596),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 14])), 1164),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 775),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 760),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 320),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 760),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 896),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 544),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 320),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 14])), 544),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 925),
    (.basic (.pos (.sees 10 2 [3, 8, 9, 14])), 320),
    (.basic (.pos (.sees 11 0 [1, 7, 13])), 440),
    (.basic (.pos (.sees 11 4 [5, 10, 12, 13])), 59),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 155),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 80),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 315),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 136),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 224),
    (.line 0 13 [0, 1, 4, 5, 10, 13] 0 (-1) (1), 3140) ]

theorem contact15871Leaf0_closed : Contact.Closed contact15871 [] :=
  Contact.leaf contact15871Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15871_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (25, 1), (38, 1)] :=
  Contact.dead contact15871_plainE (by decide +kernel) contact15871Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 25, 38]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
