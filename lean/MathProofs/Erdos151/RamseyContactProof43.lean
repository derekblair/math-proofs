import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15821. A private group that is empty is not listed. -/
def contact15821 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15821_nz : NeZero contact15821.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15821_plainE : contact15821.plainE := by
  decide +kernel

def contact15821Leaf0 : List (Contact.Entry contact15821.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 1448),
    (.basic (.pos (.cap 2)), 40),
    (.basic (.pos (.cap 3)), 308),
    (.basic (.pos (.cap 4)), 636),
    (.basic (.pos (.cap 5)), 216),
    (.basic (.pos (.cap 6)), 216),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 40),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 308),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 175),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 88),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 88),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 36),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 36),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 513),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 447),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12])), 40),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 52),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 52),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 9, 10, 13])), 40),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 13])), 40),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 14])), 216),
    (.basic (.pos (.contact 0 1)), 1100),
    (.basic (.pos (.contact 0 2)), 556),
    (.basic (.pos (.contact 0 3)), 656),
    (.basic (.pos (.contact 0 6)), 264),
    (.basic (.pos (.nosilent 0 7 1 2)), 1408),
    (.basic (.pos (.nosilent 0 8 1 3)), 1140),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 316),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 88),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 88),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 472),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 208),
    (.basic (.pos (.sees 2 2 [3, 8, 13, 14])), 40),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 320),
    (.basic (.pos (.sees 4 2 [3, 8, 13, 14])), 316),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 128),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13])), 88),
    (.basic (.pos (.sees 5 2 [3, 8, 13, 14])), 88),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 128),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 88),
    (.basic (.pos (.sees 6 2 [3, 8, 13, 14])), 88),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 193),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 31),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 97),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 84),
    (.line 0 13 [0, 2, 3, 4, 9, 13] 1 (-5) (38), 228),
    (.line 0 14 [0, 3, 5, 6, 12, 14] 1 (-5) (38), 92) ]

theorem contact15821Leaf0_closed : Contact.Closed contact15821 [] :=
  Contact.leaf contact15821Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15821_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (24, 1), (40, 1), (48, 1), (14, 1), (52, 1)] :=
  Contact.dead contact15821_plainE (by decide +kernel) contact15821Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 24, 40, 48, 14, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
