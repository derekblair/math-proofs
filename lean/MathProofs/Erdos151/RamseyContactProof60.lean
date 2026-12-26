import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15838. A private group that is empty is not listed. -/
def contact15838 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15838_nz : NeZero contact15838.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15838_plainE : contact15838.plainE := by
  decide +kernel

def contact15838Leaf0 : List (Contact.Entry contact15838.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 14),
    (.basic (.pos (.cap 2)), 6),
    (.basic (.pos (.cap 4)), 6),
    (.basic (.pos (.cap 5)), 6),
    (.basic (.pos (.cap 9)), 2),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 3),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 2),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 2),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 4),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 14])), 6),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10])), 2),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 3)), 6),
    (.basic (.pos (.contact 0 4)), 2),
    (.basic (.pos (.contact 0 5)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 8),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.pair 2 5 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 6),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 2),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 2),
    (.basic (.pos (.sees 9 5 [6, 11, 12, 14])), 2),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 9])), 2),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 2),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 14) ]

theorem contact15838Leaf0_closed : Contact.Closed contact15838 [] :=
  Contact.leaf contact15838Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15838_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (21, 1), (56, 1)] :=
  Contact.dead contact15838_plainE (by decide +kernel) contact15838Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 21, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
