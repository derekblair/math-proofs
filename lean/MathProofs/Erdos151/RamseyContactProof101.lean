import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15879. A private group that is empty is not listed. -/
def contact15879 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {4, 5}, {0, 3, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15879_nz : NeZero contact15879.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15879_plainE : contact15879.plainE := by
  decide +kernel

def contact15879Leaf0 : List (Contact.Entry contact15879.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 1080),
    (.basic (.pos (.cap 1)), 60),
    (.basic (.pos (.cap 2)), 360),
    (.basic (.pos (.cap 3)), 360),
    (.basic (.pos (.cap 4)), 336),
    (.basic (.pos (.cap 5)), 152),
    (.basic (.pos (.cap 6)), 124),
    (.basic (.pos (.cap 7)), 24),
    (.basic (.pos (.paircap 7 12)), 36),
    (.basic (.pos (.paircap 9 11)), 60),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 162),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 153),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 10])), 162),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 11])), 153),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 10])), 360),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7, 9])), 116),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 11])), 88),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8])), 60),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12])), 64),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 60),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 11, 12])), 92),
    (.basic (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 8, 9, 13])), 60),
    (.basic (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 10, 11, 14])), 60),
    (.basic (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 12, 13, 14])), 60),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 7, 9, 11, 12])), 60),
    (.basic (.pos (.contact 0 1)), 804),
    (.basic (.pos (.contact 0 2)), 108),
    (.basic (.pos (.contact 0 3)), 108),
    (.basic (.pos (.contact 0 5)), 84),
    (.basic (.pos (.pair 1 2 (none : Option (Fin 15)))), 212),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 184),
    (.basic (.pos (.sees 0 3 [4, 8, 10, 13, 14])), 168),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 13])), 332),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 472),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 148),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 212),
    (.basic (.pos (.sees 3 0 [1, 13, 14])), 176),
    (.basic (.pos (.sees 3 4 [5, 9, 12, 13])), 184),
    (.basic (.pos (.sees 4 0 [1, 13, 14])), 60),
    (.basic (.pos (.sees 4 4 [5, 9, 12, 13])), 124),
    (.basic (.pos (.sees 4 5 [6, 11, 12, 14])), 152),
    (.basic (.pos (.sees 5 3 [4, 8, 10, 13, 14])), 92),
    (.basic (.pos (.sees 6 3 [4, 8, 10, 13, 14])), 64),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 9])), 24),
    (.basic (.pos (.sees 14 2 [3, 7, 10, 11])), 24),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 96),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 54),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 59),
    (.line 0 10 [0, 3, 4, 10] 1 (-4) (26), 54),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 31),
    (.line 0 13 [0, 1, 4, 5, 13] 1 (-4) (38), 92),
    (.line 0 14 [0, 1, 4, 6, 14] 1 (-4) (38), 64) ]

theorem contact15879Leaf0_closed : Contact.Closed contact15879 [] :=
  Contact.leaf contact15879Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15879_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 1), (10, 1), (18, 1), (12, 1), (36, 1), (48, 1), (25, 1), (41, 1)] :=
  Contact.dead contact15879_plainE (by decide +kernel) contact15879Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 18, 12, 36, 48, 25, 41]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
