import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15839. A private group that is empty is not listed. -/
def contact15839 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 5}, {0, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15839_nz : NeZero contact15839.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15839_plainE : contact15839.plainE := by
  decide +kernel

def contact15839Leaf0 : List (Contact.Entry contact15839.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 1)), 4),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 3),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 4),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 4),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 4),
    (.basic (.pos (.floor {2, 4, 5} [0, 3, 5, 6, 10, 12])), 4),
    (.basic (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 7, 8, 13])), 4),
    (.basic (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 14])), 4),
    (.basic (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 11, 12, 14])), 4),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 8),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 4),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 3, 6, 13] 1 (-4) (38), 4),
    (.basic (.pos (.le 0 13 0)), 24) ]

theorem contact15839Leaf0_closed : Contact.Closed contact15839 (.pos (.le 0 13 0) :: []) :=
  Contact.leaf contact15839Leaf0 (by decide +kernel) (by decide +kernel)

def contact15839Leaf1 : List (Contact.Entry contact15839.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 116),
    (.basic (.pos (.cap 1)), 12),
    (.basic (.pos (.cap 2)), 44),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 12),
    (.basic (.pos (.cap 5)), 20),
    (.basic (.pos (.cap 6)), 16),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 32),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 9),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 23),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 4),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 16),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 17),
    (.basic (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 13])), 4),
    (.basic (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 14])), 8),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 4),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 16),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 12),
    (.basic (.pos (.floor {0, 1, 2, 5} [0, 1, 2, 3, 6, 7, 8, 13])), 12),
    (.basic (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 14])), 12),
    (.basic (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 10, 12, 13])), 8),
    (.basic (.pos (.floor {0, 3, 4, 5} [0, 1, 4, 5, 6, 11, 12, 14])), 4),
    (.basic (.pos (.contact 0 1)), 48),
    (.basic (.pos (.contact 0 3)), 48),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 6)), 40),
    (.basic (.pos (.nosilent 0 7 1 2)), 60),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 40),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 52),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 28),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 16),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 8),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 4),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 4),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 12),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 12),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 15),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 12),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 7),
    (.basic (.pos (.ge 0 13 0)), 92) ]

theorem contact15839Leaf1_closed : Contact.Closed contact15839 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15839Leaf1 (by decide +kernel) (by decide +kernel)

def contact15839Leaf2 : List (Contact.Entry contact15839.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 68),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 5)), 16),
    (.basic (.pos (.cap 9)), 8),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 2),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 17),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 12),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 11),
    (.basic (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 14])), 8),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 8),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 8),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 8),
    (.basic (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 14])), 8),
    (.basic (.pos (.contact 0 1)), 32),
    (.basic (.pos (.contact 0 3)), 32),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 5)), 4),
    (.basic (.pos (.contact 0 6)), 24),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 20),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 32),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 20),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 8),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 8),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 8),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 12 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 13 1 [2, 7, 8, 9])), 8),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 16),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 20),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 10),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 5),
    (.basic (.pos (.ge 0 13 1)), 68) ]

theorem contact15839Leaf2_closed : Contact.Closed contact15839 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15839Leaf2 (by decide +kernel) (by decide +kernel)

def contact15839Leaf3 : List (Contact.Entry contact15839.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 68),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 5)), 16),
    (.basic (.pos (.cap 9)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 20),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 2),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 18),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 12),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 1),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 8),
    (.basic (.pos (.floor {0, 3, 4} [0, 1, 4, 5, 14])), 6),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 8),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 8),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 8),
    (.basic (.pos (.floor {0, 1, 3, 4} [0, 1, 2, 4, 5, 7, 9, 14])), 8),
    (.basic (.pos (.contact 0 1)), 32),
    (.basic (.pos (.contact 0 3)), 32),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.contact 0 6)), 24),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 24),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 20),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 20),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 8),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 8),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 8),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 12 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 16),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 10),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 7),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 8),
    (.line 0 14 [0, 1, 4, 5, 14] 1 (-4) (38), 2),
    (.basic (.pos (.ge 0 13 2)), 68) ]

theorem contact15839Leaf3_closed : Contact.Closed contact15839 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15839Leaf3 (by decide +kernel) (by decide +kernel)

theorem contact15839_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (37, 1), (25, 1)] :=
  Contact.dead contact15839_plainE (by decide +kernel) (Contact.branch 0 13 0 contact15839Leaf0_closed (Contact.branch 0 13 1 contact15839Leaf1_closed (Contact.branch 0 13 2 contact15839Leaf2_closed contact15839Leaf3_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 37, 25]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
