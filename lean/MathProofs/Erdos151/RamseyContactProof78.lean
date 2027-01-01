import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15856. A private group that is empty is not listed. -/
def contact15856 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 4}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15856_nz : NeZero contact15856.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15856_plainE : contact15856.plainE := by
  decide +kernel

def contact15856Leaf0 : List (Contact.Entry contact15856.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 792),
    (.basic (.pos (.cap 2)), 24),
    (.basic (.pos (.cap 3)), 368),
    (.basic (.pos (.cap 4)), 80),
    (.basic (.pos (.cap 5)), 80),
    (.basic (.pos (.cap 6)), 172),
    (.basic (.pos (.paircap 8 11)), 24),
    (.basic (.pos (.paircap 8 12)), 24),
    (.basic (.pos (.paircap 9 12)), 80),
    (.basic (.pos (.paircap 10 11)), 80),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 24),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 120),
    (.basic (.pos (.floor {1, 3} [0, 2, 4])), 24),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 24),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 24),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 283),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 283),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 38),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 38),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 24),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12])), 24),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 11, 14])), 24),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12, 14])), 24),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11, 12])), 80),
    (.basic (.pos (.contact 0 1)), 688),
    (.basic (.pos (.contact 0 2)), 328),
    (.basic (.pos (.contact 0 6)), 392),
    (.basic (.pos (.nosilent 0 7 1 2)), 768),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 196),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 196),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 368),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 240),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 56),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 56),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 172),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 100),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 37),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 37),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 86),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 86),
    (.line 0 13 [0, 1, 4, 5, 13] 1 (-4) (38), 80),
    (.line 0 14 [0, 2, 3, 6, 8, 14] 1 (-5) (38), 124) ]

theorem contact15856Leaf0_closed : Contact.Closed contact15856 [] :=
  Contact.leaf contact15856Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15856_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (25, 1), (38, 1)] :=
  Contact.dead contact15856_plainE (by decide +kernel) contact15856Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 25, 38]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
