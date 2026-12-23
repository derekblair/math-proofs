import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15841. A private group that is empty is not listed. -/
def contact15841 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15841_nz : NeZero contact15841.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15841_plainE : contact15841.plainE := by
  decide +kernel

def contact15841Leaf0 : List (Contact.Entry contact15841.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 2276),
    (.basic (.pos (.cap 2)), 560),
    (.basic (.pos (.cap 3)), 252),
    (.basic (.pos (.cap 4)), 700),
    (.basic (.pos (.cap 5)), 700),
    (.basic (.pos (.cap 6)), 360),
    (.basic (.pos (.paircap 7 10)), 252),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 250),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 108),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 119),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 196),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 504),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 504),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 56),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 196),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12])), 56),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 14])), 700),
    (.basic (.pos (.contact 0 1)), 1464),
    (.basic (.pos (.contact 0 2)), 292),
    (.basic (.pos (.contact 0 4)), 516),
    (.basic (.pos (.contact 0 5)), 516),
    (.basic (.pos (.contact 0 6)), 856),
    (.basic (.pos (.nosilent 0 7 1 2)), 596),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 504),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 700),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 1016),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 56),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13, 14])), 504),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 56),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13, 14])), 196),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 196),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 504),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 196),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 108),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 252),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 108),
    (.basic (.pos (.sees 7 2 [3, 8, 10, 13])), 252),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 700),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 560),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 112),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 254),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 77),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 304),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 304),
    (.line 0 13 [0, 1, 3, 6, 13] 1 (-4) (38), 252),
    (.line 0 14 [0, 4, 5, 6, 11, 12, 14] 0 (-1) (1), 1576) ]

theorem contact15841Leaf0_closed : Contact.Closed contact15841 [] :=
  Contact.leaf contact15841Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15841_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (37, 1), (56, 1)] :=
  Contact.dead contact15841_plainE (by decide +kernel) contact15841Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 37, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
