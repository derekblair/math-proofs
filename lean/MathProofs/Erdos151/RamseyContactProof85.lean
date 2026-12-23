import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15863. A private group that is empty is not listed. -/
def contact15863 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15863_nz : NeZero contact15863.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15863_plainE : contact15863.plainE := by
  decide +kernel

def contact15863Leaf0 : List (Contact.Entry contact15863.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 540),
    (.basic (.pos (.cap 3)), 140),
    (.basic (.pos (.cap 4)), 260),
    (.basic (.pos (.cap 5)), 140),
    (.basic (.pos (.cap 6)), 140),
    (.basic (.pos (.paircap 9 12)), 20),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 105),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 120),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 135),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8])), 20),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 20),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10])), 120),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 120),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12, 14])), 76),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 120),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11, 12, 14])), 20),
    (.basic (.pos (.contact 0 1)), 540),
    (.basic (.pos (.contact 0 2)), 400),
    (.basic (.pos (.contact 0 3)), 20),
    (.basic (.pos (.contact 0 5)), 60),
    (.basic (.pos (.nosilent 0 7 1 2)), 540),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 260),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 120),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 120),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 60),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 120),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 140),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 260),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 20),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 13])), 120),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 20),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 13])), 120),
    (.basic (.pos (.sees 14 3 [4, 9, 10, 11])), 240),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 100),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 35),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 20),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 5),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 20),
    (.line 0 13 [0, 1, 2, 3, 7, 8, 13] 0 (-1) (2), 540),
    (.line 0 14 [0, 3, 5, 6, 12, 14] 1 (-5) (38), 44) ]

theorem contact15863Leaf0_closed : Contact.Closed contact15863 [] :=
  Contact.leaf contact15863Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15863_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (7, 1), (52, 1)] :=
  Contact.dead contact15863_plainE (by decide +kernel) contact15863Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 7, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
