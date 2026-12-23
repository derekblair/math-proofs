import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15869. A private group that is empty is not listed. -/
def contact15869 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {1, 2, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15869_nz : NeZero contact15869.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15869_plainE : contact15869.plainE := by
  decide +kernel

def contact15869Leaf0 : List (Contact.Entry contact15869.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 3648),
    (.basic (.pos (.cap 2)), 1076),
    (.basic (.pos (.cap 3)), 460),
    (.basic (.pos (.cap 4)), 1076),
    (.basic (.pos (.cap 5)), 764),
    (.basic (.pos (.cap 6)), 1076),
    (.basic (.pos (.cap 11)), 312),
    (.basic (.pos (.paircap 8 11)), 396),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 1076),
    (.basic (.pos (.floor {1, 3} [0, 2, 4])), 59),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 269),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 396),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 649),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12])), 764),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 9, 11])), 31),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 10, 11, 12])), 1076),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 8, 9, 11, 14])), 708),
    (.basic (.pos (.contact 0 1)), 2112),
    (.basic (.pos (.contact 0 2)), 368),
    (.basic (.pos (.contact 0 3)), 888),
    (.basic (.pos (.contact 0 4)), 952),
    (.basic (.pos (.contact 0 6)), 584),
    (.basic (.pos (.nosilent 0 7 1 2)), 2300),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 368),
    (.basic (.pos (.sees 0 1 [2, 7, 8, 14])), 272),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 1348),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 460),
    (.basic (.pos (.sees 2 3 [4, 9, 10, 11])), 368),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 312),
    (.basic (.pos (.sees 3 4 [5, 10, 12, 13])), 427),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 33),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 708),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 368),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 304),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 427),
    (.basic (.pos (.sees 5 2 [3, 8, 9, 13, 14])), 337),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 1076),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 14])), 1076),
    (.basic (.pos (.sees 13 3 [4, 9, 10, 11])), 312),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 460),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 528),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 115),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 337),
    (.line 0 13 [0, 1, 3, 5, 13] 1 (-4) (38), 460),
    (.line 0 14 [0, 2, 3, 6, 8, 14] 1 (-5) (38), 368) ]

theorem contact15869Leaf0_closed : Contact.Closed contact15869 [] :=
  Contact.leaf contact15869Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15869_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (21, 1), (38, 1)] :=
  Contact.dead contact15869_plainE (by decide +kernel) contact15869Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 21, 38]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
