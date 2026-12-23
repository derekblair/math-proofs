import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15866. A private group that is empty is not listed. -/
def contact15866 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 4}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15866_nz : NeZero contact15866.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15866_plainE : contact15866.plainE := by
  decide +kernel

def contact15866Leaf0 : List (Contact.Entry contact15866.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 1380),
    (.basic (.pos (.cap 2)), 320),
    (.basic (.pos (.cap 3)), 200),
    (.basic (.pos (.cap 4)), 440),
    (.basic (.pos (.cap 5)), 320),
    (.basic (.pos (.cap 6)), 440),
    (.basic (.pos (.cap 11)), 120),
    (.basic (.pos (.paircap 8 11)), 200),
    (.basic (.pos (.floor {1, 3} [0, 2, 4])), 200),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 200),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 270),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 45),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 13])), 320),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8, 14])), 68),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 120),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12])), 200),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 440),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 11, 14])), 320),
    (.basic (.pos (.contact 0 1)), 1060),
    (.basic (.pos (.contact 0 2)), 340),
    (.basic (.pos (.contact 0 4)), 100),
    (.basic (.pos (.contact 0 5)), 300),
    (.basic (.pos (.contact 0 6)), 160),
    (.basic (.pos (.nosilent 0 7 1 2)), 1060),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 120),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 14])), 540),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 140),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 200),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 120),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 200),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 320),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13, 14])), 120),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 14])), 320),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 440),
    (.basic (.pos (.sees 11 0 [1, 7, 13])), 120),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 80),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 50),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 155),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 120),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 120),
    (.line 0 13 [0, 1, 2, 5, 7, 13] 0 (-1) (1), 1060),
    (.line 0 14 [0, 2, 3, 6, 8, 14] 1 (-5) (38), 52) ]

theorem contact15866Leaf0_closed : Contact.Closed contact15866 [] :=
  Contact.leaf contact15866Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15866_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (19, 1), (38, 1)] :=
  Contact.dead contact15866_plainE (by decide +kernel) contact15866Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 19, 38]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
