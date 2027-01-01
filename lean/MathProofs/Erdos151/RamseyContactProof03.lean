import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15781. A private group that is empty is not listed. -/
def contact15781 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {3, 4}, {4, 5}, {2, 4, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15781_nz : NeZero contact15781.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15781_plainE : contact15781.plainE := by
  decide +kernel

def contact15781Leaf0 : List (Contact.Entry contact15781.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 132),
    (.basic (.pos (.cap 1)), 20),
    (.basic (.pos (.cap 2)), 40),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 5)), 40),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 20),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 32),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 9),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8, 9])), 20),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 9])), 22),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10, 11])), 17),
    (.basic (.pos (.contact 0 1)), 72),
    (.basic (.pos (.contact 0 3)), 43),
    (.basic (.pos (.contact 0 4)), 69),
    (.basic (.pos (.contact 0 5)), 29),
    (.basic (.pos (.contact 0 6)), 80),
    (.basic (.pos (.nosilent 0 8 1 3)), 92),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 20),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 9),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 20),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 12),
    (.basic (.pos (.sees 1 4 [5, 11, 12, 13, 14])), 20),
    (.basic (.pos (.sees 2 5 [6, 12, 13, 14])), 40),
    (.basic (.pos (.sees 3 3 [4, 10, 11, 14])), 20),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 31),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 10])), 9),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 13])), 9),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 36),
    (.line 0 9 [0, 2, 3, 9] 1 (-4) (26), 18),
    (.line 0 10 [0, 2, 4, 10] 1 (-4) (26), 23),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 23),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 20),
    (.line 0 13 [0, 3, 5, 6, 12, 13] 1 (-5) (38), 20),
    (.line 0 14 [0, 4, 5, 6, 11, 12, 14] 0 (-1) (1), 120) ]

theorem contact15781Leaf0_closed : Contact.Closed contact15781 [] :=
  Contact.leaf contact15781Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15781_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (6, 1), (10, 1), (24, 1), (48, 1), (52, 1), (56, 1)] :=
  Contact.dead contact15781_plainE (by decide +kernel) contact15781Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 6, 10, 24, 48, 52, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
