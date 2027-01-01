import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15779. A private group that is empty is not listed. -/
def contact15779 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {1, 4}, {2, 5}, {4, 5}, {1, 3, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15779_nz : NeZero contact15779.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15779_plainE : contact15779.plainE := by
  decide +kernel

def contact15779Leaf0 : List (Contact.Entry contact15779.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 180),
    (.basic (.pos (.cap 1)), 90),
    (.basic (.pos (.cap 2)), 14),
    (.basic (.pos (.cap 3)), 14),
    (.basic (.pos (.cap 4)), 14),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.paircap 9 10)), 12),
    (.basic (.pos (.paircap 9 11)), 12),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 76),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 41),
    (.basic (.pos (.floor {0, 3} [0, 1, 4, 9])), 63),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 14),
    (.basic (.pos (.floor {1, 3} [0, 2, 4])), 12),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 12),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 12),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 14),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 2),
    (.basic (.pos (.floor {0, 2, 3} [0, 1, 3, 4, 8, 9])), 2),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 12])), 12),
    (.basic (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 10, 13])), 12),
    (.basic (.pos (.floor {0, 2, 3, 5} [0, 1, 3, 4, 6, 8, 9, 11, 14])), 12),
    (.basic (.pos (.contact 0 3)), 44),
    (.basic (.pos (.contact 0 5)), 86),
    (.basic (.pos (.contact 0 6)), 42),
    (.basic (.pos (.nosilent 0 7 1 2)), 26),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 78),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 1 [2, 7, 10, 13])), 50),
    (.basic (.pos (.sees 0 2 [3, 8, 11, 14])), 6),
    (.basic (.pos (.sees 0 3 [4, 9, 13, 14])), 50),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 56),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 100),
    (.basic (.pos (.sees 1 4 [5, 10, 12, 13])), 12),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 78),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 14),
    (.basic (.pos (.sees 3 4 [5, 10, 12, 13])), 14),
    (.basic (.pos (.sees 5 2 [3, 8, 11, 14])), 12),
    (.basic (.pos (.sees 6 1 [2, 7, 10, 13])), 12),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 35),
    (.line 0 9 [0, 1, 4, 9] 1 (-2) (31), 13),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 12),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 12),
    (.line 0 13 [0, 2, 4, 5, 10, 13] 1 (-5) (38), 2),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 2) ]

theorem contact15779Leaf0_closed : Contact.Closed contact15779 [] :=
  Contact.leaf contact15779Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15779_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (9, 1), (18, 1), (36, 1), (48, 1), (26, 1), (44, 1)] :=
  Contact.dead contact15779_plainE (by decide +kernel) contact15779Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 9, 18, 36, 48, 26, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
