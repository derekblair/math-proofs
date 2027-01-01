import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15852. A private group that is empty is not listed. -/
def contact15852 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15852_nz : NeZero contact15852.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15852_plainE : contact15852.plainE := by
  decide +kernel

def contact15852Leaf0 : List (Contact.Entry contact15852.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 64),
    (.basic (.pos (.cap 2)), 6),
    (.basic (.pos (.cap 3)), 14),
    (.basic (.pos (.cap 4)), 34),
    (.basic (.pos (.cap 5)), 34),
    (.basic (.pos (.cap 6)), 6),
    (.basic (.pos (.paircap 9 12)), 3),
    (.basic (.pos (.paircap 10 11)), 3),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 7),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 7),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 6),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 3),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 3),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 3),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5])), 3),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10, 14])), 31),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12])), 31),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11, 12, 14])), 3),
    (.basic (.pos (.contact 0 1)), 58),
    (.basic (.pos (.contact 0 2)), 41),
    (.basic (.pos (.contact 0 3)), 2),
    (.basic (.pos (.contact 0 4)), 10),
    (.basic (.pos (.contact 0 5)), 10),
    (.basic (.pos (.contact 0 6)), 15),
    (.basic (.pos (.nosilent 0 7 1 2)), 58),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 11),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 31),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 31),
    (.basic (.pos (.sees 2 3 [4, 9, 11, 14])), 3),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 3),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 3),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 3),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 11),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 3),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 31),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 3),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 13])), 31),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 10, 14])), 3),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 11),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 6),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 6),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 58),
    (.line 0 14 [0, 3, 4, 5, 9, 10, 14] 0 (-1) (1), 30) ]

theorem contact15852Leaf0_closed : Contact.Closed contact15852 [] :=
  Contact.leaf contact15852Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15852_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (35, 1), (28, 1)] :=
  Contact.dead contact15852_plainE (by decide +kernel) contact15852Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 35, 28]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
