import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15814. A private group that is empty is not listed. -/
def contact15814 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15814_nz : NeZero contact15814.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15814_plainE : contact15814.plainE := by
  decide +kernel

def contact15814Leaf0 : List (Contact.Entry contact15814.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 46),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 3)), 16),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 20),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 16),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 20),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 11),
    (.basic (.pos (.contact 0 1)), 10),
    (.basic (.pos (.contact 0 2)), 6),
    (.basic (.pos (.contact 0 3)), 14),
    (.basic (.pos (.contact 0 4)), 16),
    (.basic (.pos (.contact 0 6)), 10),
    (.basic (.pos (.nosilent 0 7 1 2)), 26),
    (.basic (.pos (.nosilent 0 8 1 3)), 30),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 10),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 10),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 36),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 20),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 20),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 16),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 13 [0, 2, 3, 4, 9, 13] 1 (-5) (38), 16),
    (.basic (.pos (.le 0 13 0)), 60) ]

theorem contact15814Leaf0_closed : Contact.Closed contact15814 (.pos (.le 0 13 0) :: []) :=
  Contact.leaf contact15814Leaf0 (by decide +kernel) (by decide +kernel)

def contact15814Leaf1 : List (Contact.Entry contact15814.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 42),
    (.basic (.pos (.cap 2)), 16),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 2),
    (.basic (.pos (.cap 5)), 8),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 12),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 5),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 13])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 8),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 2),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 11, 13])), 8),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12, 14])), 8),
    (.basic (.pos (.contact 0 1)), 14),
    (.basic (.pos (.contact 0 3)), 10),
    (.basic (.pos (.contact 0 4)), 22),
    (.basic (.pos (.contact 0 5)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 26),
    (.basic (.pos (.nosilent 0 8 1 3)), 30),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 2),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 24),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 2),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 13])), 8),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 14 3 [4, 9, 11, 13])), 2),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.basic (.pos (.ge 0 13 0)), 30) ]

theorem contact15814Leaf1_closed : Contact.Closed contact15814 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15814Leaf1 (by decide +kernel) (by decide +kernel)

def contact15814Leaf2 : List (Contact.Entry contact15814.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 104),
    (.basic (.pos (.cap 2)), 40),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 5)), 24),
    (.basic (.pos (.cap 6)), 16),
    (.basic (.pos (.paircap 10 11)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 40),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 12),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 24),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 21),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 8),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9, 13])), 12),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 8),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 40),
    (.basic (.pos (.contact 0 1)), 52),
    (.basic (.pos (.contact 0 3)), 48),
    (.basic (.pos (.contact 0 4)), 56),
    (.basic (.pos (.contact 0 5)), 20),
    (.basic (.pos (.nosilent 0 7 1 2)), 64),
    (.basic (.pos (.nosilent 0 8 1 3)), 92),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 8),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 56),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 40),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 24),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 13])), 24),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13, 14])), 8),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 8),
    (.basic (.pos (.sees 10 5 [6, 11, 12, 14])), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 16),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 15),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.basic (.pos (.ge 0 13 1)), 92) ]

theorem contact15814Leaf2_closed : Contact.Closed contact15814 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15814Leaf2 (by decide +kernel) (by decide +kernel)

def contact15814Leaf3 : List (Contact.Entry contact15814.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 52),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {2} [0, 3])), 12),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 20),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 8),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 12),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 4),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 20),
    (.basic (.pos (.contact 0 1)), 32),
    (.basic (.pos (.contact 0 3)), 24),
    (.basic (.pos (.contact 0 4)), 28),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.nosilent 0 7 1 2)), 32),
    (.basic (.pos (.nosilent 0 8 1 3)), 52),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 28),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 20),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 12),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 13])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13, 14])), 4),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 8),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 9),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.basic (.pos (.ge 0 13 2)), 52) ]

theorem contact15814Leaf3_closed : Contact.Closed contact15814 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15814Leaf3 (by decide +kernel) (by decide +kernel)

theorem contact15814_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (14, 1), (50, 1)] :=
  Contact.dead contact15814_plainE (by decide +kernel) (Contact.branch 0 13 0 contact15814Leaf0_closed (Contact.branch 0 13 1 contact15814Leaf1_closed (Contact.branch 0 13 2 contact15814Leaf2_closed contact15814Leaf3_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 14, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
