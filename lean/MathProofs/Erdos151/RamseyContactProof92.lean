import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15870. A private group that is empty is not listed. -/
def contact15870 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15870_nz : NeZero contact15870.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15870_plainE : contact15870.plainE := by
  decide +kernel

def contact15870Leaf0 : List (Contact.Entry contact15870.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 308),
    (.basic (.pos (.cap 2)), 104),
    (.basic (.pos (.cap 3)), 40),
    (.basic (.pos (.cap 4)), 96),
    (.basic (.pos (.cap 5)), 60),
    (.basic (.pos (.cap 6)), 60),
    (.basic (.pos (.paircap 9 12)), 36),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 2),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 22),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 71),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 80),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 28),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 20),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 16),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 28),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10])), 38),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 2),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 10, 11, 12, 14])), 60),
    (.basic (.pos (.contact 0 1)), 164),
    (.basic (.pos (.contact 0 2)), 24),
    (.basic (.pos (.contact 0 4)), 56),
    (.basic (.pos (.contact 0 5)), 112),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.pair 3 6 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 13])), 108),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 124),
    (.basic (.pos (.sees 2 3 [4, 9, 10, 11])), 24),
    (.basic (.pos (.sees 3 4 [5, 10, 12, 13, 14])), 2),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 38),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 96),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 20),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 40),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 13])), 20),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 44),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 14])), 16),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 13])), 16),
    (.basic (.pos (.sees 12 3 [4, 9, 10, 11])), 36),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 14])), 104),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 102),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 14),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 16),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 38),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 7),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 16),
    (.line 0 13 [0, 1, 3, 5, 13] 1 (-4) (38), 40),
    (.line 0 14 [0, 2, 5, 6, 12, 14] 1 (-5) (38), 16) ]

theorem contact15870Leaf0_closed : Contact.Closed contact15870 [] :=
  Contact.leaf contact15870Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15870_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (21, 1), (50, 1)] :=
  Contact.dead contact15870_plainE (by decide +kernel) contact15870Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 21, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
