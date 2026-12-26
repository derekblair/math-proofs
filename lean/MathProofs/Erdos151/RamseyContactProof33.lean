import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15811. A private group that is empty is not listed. -/
def contact15811 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {2, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15811_nz : NeZero contact15811.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15811_plainE : contact15811.plainE := by
  decide +kernel

def contact15811Leaf0 : List (Contact.Entry contact15811.n × ℤ) :=
  [ (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 1),
    (.basic (.pos (.le 0 13 0)), 1) ]

theorem contact15811Leaf0_closed : Contact.Closed contact15811 (.pos (.le 0 13 0) :: []) :=
  Contact.leaf contact15811Leaf0 (by decide +kernel) (by decide +kernel)

def contact15811Leaf1 : List (Contact.Entry contact15811.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 94),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 3)), 16),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 6)), 20),
    (.basic (.pos (.paircap 9 12)), 20),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 16),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 25),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 20),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 8),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 8),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 25),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 11),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 20),
    (.basic (.pos (.contact 0 1)), 58),
    (.basic (.pos (.contact 0 2)), 30),
    (.basic (.pos (.contact 0 3)), 14),
    (.basic (.pos (.contact 0 6)), 30),
    (.basic (.pos (.nosilent 0 7 1 2)), 74),
    (.basic (.pos (.nosilent 0 8 1 3)), 38),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 14])), 40),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 14),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 38),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 20),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 20),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 8),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 8, 13])), 16),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 20),
    (.basic (.pos (.sees 9 5 [6, 11, 12, 13])), 20),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 11),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 11),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 9),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 74),
    (.line 0 14 [0, 3, 4, 5, 10, 14] 1 (-5) (38), 16),
    (.basic (.pos (.le 0 14 0)), 94) ]

theorem contact15811Leaf1_closed : Contact.Closed contact15811 (.pos (.le 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15811Leaf1 (by decide +kernel) (by decide +kernel)

def contact15811Leaf2 : List (Contact.Entry contact15811.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 100),
    (.basic (.pos (.cap 2)), 32),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 6)), 32),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 20),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 10),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 32),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 15),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 32),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 5),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 15),
    (.basic (.pos (.contact 0 1)), 48),
    (.basic (.pos (.contact 0 2)), 36),
    (.basic (.pos (.contact 0 3)), 60),
    (.basic (.pos (.contact 0 4)), 36),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.contact 0 6)), 36),
    (.basic (.pos (.nosilent 0 7 1 2)), 68),
    (.basic (.pos (.nosilent 0 8 1 3)), 80),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 32),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 32),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 15),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 5),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 32),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 17),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 20),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 17),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 17),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 68),
    (.basic (.pos (.ge 0 14 0)), 100) ]

theorem contact15811Leaf2_closed : Contact.Closed contact15811 (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])))) :=
  Contact.leaf contact15811Leaf2 (by decide +kernel) (by decide +kernel)

def contact15811Leaf3 : List (Contact.Entry contact15811.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 100),
    (.basic (.pos (.cap 2)), 32),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 6)), 32),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 20),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 32),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 10),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 15),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 32),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 15),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 5),
    (.basic (.pos (.contact 0 1)), 48),
    (.basic (.pos (.contact 0 2)), 36),
    (.basic (.pos (.contact 0 3)), 60),
    (.basic (.pos (.contact 0 4)), 36),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.contact 0 6)), 36),
    (.basic (.pos (.nosilent 0 7 1 2)), 68),
    (.basic (.pos (.nosilent 0 8 1 3)), 80),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 32),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 32),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 5),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 15),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 32),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 17),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 20),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 17),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 17),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 68),
    (.basic (.pos (.ge 0 14 1)), 100) ]

theorem contact15811Leaf3_closed : Contact.Closed contact15811 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))) :=
  Contact.leaf contact15811Leaf3 (by decide +kernel) (by decide +kernel)

def contact15811Leaf4 : List (Contact.Entry contact15811.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 100),
    (.basic (.pos (.cap 2)), 32),
    (.basic (.pos (.cap 3)), 20),
    (.basic (.pos (.cap 6)), 32),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 20),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 10),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 32),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 15),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 32),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 5),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11])), 15),
    (.basic (.pos (.contact 0 1)), 48),
    (.basic (.pos (.contact 0 2)), 36),
    (.basic (.pos (.contact 0 3)), 60),
    (.basic (.pos (.contact 0 4)), 36),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.contact 0 6)), 36),
    (.basic (.pos (.nosilent 0 7 1 2)), 68),
    (.basic (.pos (.nosilent 0 8 1 3)), 80),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 32),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 32),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 15),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 5),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 32),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 17),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 20),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 17),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 17),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 68),
    (.basic (.pos (.ge 0 14 2)), 100) ]

theorem contact15811Leaf4_closed : Contact.Closed contact15811 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))) :=
  Contact.leaf contact15811Leaf4 (by decide +kernel) (by decide +kernel)

def contact15811Leaf5 : List (Contact.Entry contact15811.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 164),
    (.basic (.pos (.cap 2)), 16),
    (.basic (.pos (.cap 3)), 48),
    (.basic (.pos (.cap 4)), 40),
    (.basic (.pos (.cap 6)), 16),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 48),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 24),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 29),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 16),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 24),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 24),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 29),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 16),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 14])), 32),
    (.basic (.pos (.contact 0 1)), 100),
    (.basic (.pos (.contact 0 2)), 68),
    (.basic (.pos (.contact 0 3)), 44),
    (.basic (.pos (.contact 0 4)), 28),
    (.basic (.pos (.contact 0 6)), 68),
    (.basic (.pos (.nosilent 0 7 1 2)), 148),
    (.basic (.pos (.nosilent 0 8 1 3)), 116),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 84),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 16),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 16),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 24),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 24),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 24),
    (.basic (.pos (.sees 4 0 [1, 7, 8, 13])), 40),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 16),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 27),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 27),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 16),
    (.line 0 14 [0, 3, 4, 5, 10, 14] 1 (-5) (38), 8),
    (.basic (.pos (.ge 0 13 1)), 148) ]

theorem contact15811Leaf5_closed : Contact.Closed contact15811 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15811Leaf5 (by decide +kernel) (by decide +kernel)

def contact15811Leaf6 : List (Contact.Entry contact15811.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 168),
    (.basic (.pos (.cap 3)), 48),
    (.basic (.pos (.cap 4)), 60),
    (.basic (.pos (.cap 5)), 16),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 24),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 33),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 16),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 24),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 24),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 33),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 14])), 56),
    (.basic (.pos (.contact 0 1)), 120),
    (.basic (.pos (.contact 0 2)), 68),
    (.basic (.pos (.contact 0 3)), 32),
    (.basic (.pos (.contact 0 4)), 24),
    (.basic (.pos (.contact 0 6)), 68),
    (.basic (.pos (.nosilent 0 7 1 2)), 168),
    (.basic (.pos (.nosilent 0 8 1 3)), 24),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 88),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 24),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 24),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 24),
    (.basic (.pos (.sees 4 0 [1, 7, 8, 13])), 60),
    (.basic (.pos (.sees 5 0 [1, 7, 8, 13])), 16),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 16),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 48),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 27),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 27),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 16),
    (.line 0 14 [0, 3, 4, 5, 10, 14] 1 (-5) (38), 4),
    (.basic (.pos (.ge 0 13 2)), 168) ]

theorem contact15811Leaf6_closed : Contact.Closed contact15811 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15811Leaf6 (by decide +kernel) (by decide +kernel)

theorem contact15811_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (35, 1), (28, 1)] :=
  Contact.dead contact15811_plainE (by decide +kernel) (Contact.branch 0 13 0 contact15811Leaf0_closed (Contact.branch 0 13 1 (Contact.branch 0 14 0 contact15811Leaf1_closed (Contact.branch 0 14 1 contact15811Leaf2_closed (Contact.branch 0 14 2 contact15811Leaf3_closed contact15811Leaf4_closed))) (Contact.branch 0 13 2 contact15811Leaf5_closed contact15811Leaf6_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 35, 28]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
