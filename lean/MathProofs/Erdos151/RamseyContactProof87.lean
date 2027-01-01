import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15865. A private group that is empty is not listed. -/
def contact15865 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 4}, {0, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15865_nz : NeZero contact15865.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15865_plainE : contact15865.plainE := by
  decide +kernel

def contact15865Leaf0 : List (Contact.Entry contact15865.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 568),
    (.basic (.pos (.cap 1)), 20),
    (.basic (.pos (.cap 2)), 124),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 4)), 180),
    (.basic (.pos (.cap 5)), 144),
    (.basic (.pos (.cap 6)), 144),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 1),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 124),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 51),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 119),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 99),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 13])), 144),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 124),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 11])), 124),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 144),
    (.basic (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 9, 11, 14])), 20),
    (.basic (.pos (.contact 0 1)), 404),
    (.basic (.pos (.contact 0 2)), 156),
    (.basic (.pos (.contact 0 4)), 64),
    (.basic (.pos (.contact 0 5)), 100),
    (.basic (.pos (.nosilent 0 7 1 2)), 424),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 56),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 14])), 348),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 100),
    (.basic (.pos (.sees 1 4 [5, 10, 12, 13])), 20),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 124),
    (.basic (.pos (.sees 3 4 [5, 10, 12, 13])), 20),
    (.basic (.pos (.sees 4 0 [1, 7, 13, 14])), 124),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 56),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 14])), 144),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 124),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 13])), 20),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 14])), 124),
    (.basic (.pos (.sees 8 0 [1, 7, 13, 14])), 20),
    (.basic (.pos (.sees 14 1 [2, 7, 8, 13])), 124),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 19),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 61),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 36),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 45),
    (.line 0 13 [0, 1, 2, 5, 7, 13] 0 (-1) (1), 424),
    (.line 0 14 [0, 1, 3, 6, 14] 1 (-4) (38), 20) ]

theorem contact15865Leaf0_closed : Contact.Closed contact15865 [] :=
  Contact.leaf contact15865Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15865_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (19, 1), (37, 1)] :=
  Contact.dead contact15865_plainE (by decide +kernel) contact15865Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 19, 37]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
