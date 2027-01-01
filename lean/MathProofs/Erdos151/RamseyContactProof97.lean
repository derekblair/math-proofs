import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15875. A private group that is empty is not listed. -/
def contact15875 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {4, 5}, {0, 2, 3}, {0, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15875_nz : NeZero contact15875.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15875_plainE : contact15875.plainE := by
  decide +kernel

def contact15875Leaf0 : List (Contact.Entry contact15875.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 136),
    (.basic (.pos (.cap 2)), 66),
    (.basic (.pos (.cap 3)), 31),
    (.basic (.pos (.cap 4)), 31),
    (.basic (.pos (.cap 5)), 31),
    (.basic (.pos (.cap 6)), 31),
    (.basic (.pos (.floor {2, 4} [0, 3, 5])), 1),
    (.basic (.pos (.floor {3, 5} [0, 4, 6])), 7),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 7, 8, 11])), 31),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 7, 9])), 31),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 10])), 31),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 8, 9])), 31),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 10])), 31),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 10, 12])), 31),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 11])), 15),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 9),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 12])), 15),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12])), 9),
    (.basic (.pos (.contact 0 1)), 136),
    (.basic (.pos (.pair 3 6 (none : Option (Fin 15)))), 7),
    (.basic (.pos (.pair 4 5 (none : Option (Fin 15)))), 7),
    (.basic (.pos (.pair 4 6 (none : Option (Fin 15)))), 6),
    (.basic (.pos (.sees 0 2 [3, 7, 11, 13])), 23),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 23),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 23),
    (.basic (.pos (.sees 0 5 [6, 10, 12, 14])), 23),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 66),
    (.basic (.pos (.sees 3 0 [1, 13, 14])), 31),
    (.basic (.pos (.sees 4 0 [1, 13, 14])), 31),
    (.basic (.pos (.sees 5 0 [1, 13, 14])), 31),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 31),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 4),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 4),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 2, 6, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 3, 4, 11] 1 (-4) (26), 7),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 7),
    (.line 0 13 [0, 1, 3, 4, 11, 13] 0 (-1) (1), 90),
    (.line 0 14 [0, 1, 5, 6, 12, 14] 0 (-1) (1), 90) ]

theorem contact15875Leaf0_closed : Contact.Closed contact15875 [] :=
  Contact.leaf contact15875Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15875_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 1), (10, 1), (18, 1), (34, 1), (12, 1), (48, 1), (13, 1), (49, 1)] :=
  Contact.dead contact15875_plainE (by decide +kernel) contact15875Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 18, 34, 12, 48, 13, 49]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
