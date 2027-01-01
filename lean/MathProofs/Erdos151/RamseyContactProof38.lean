import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15816. A private group that is empty is not listed. -/
def contact15816 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 5}, {1, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15816_nz : NeZero contact15816.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15816_plainE : contact15816.plainE := by
  decide +kernel

def contact15816Leaf0 : List (Contact.Entry contact15816.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 64),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 24),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.paircap 9 12)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 12),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 25),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 17),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 12),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 4),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12, 13])), 4),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 4),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 2)), 8),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 36),
    (.basic (.pos (.nosilent 0 8 1 3)), 36),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13, 14])), 8),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 16),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 32),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 24),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 8),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 12),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 24),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 4),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 20),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 3),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 14 [0, 2, 4, 5, 9, 14] 1 (-5) (38), 20),
    (.basic (.pos (.le 0 14 0)), 100) ]

theorem contact15816Leaf0_closed : Contact.Closed contact15816 (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: [])) :=
  Contact.leaf contact15816Leaf0 (by decide +kernel) (by decide +kernel)

def contact15816Leaf1 : List (Contact.Entry contact15816.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 308),
    (.basic (.pos (.cap 2)), 92),
    (.basic (.pos (.cap 3)), 68),
    (.basic (.pos (.cap 4)), 24),
    (.basic (.pos (.cap 5)), 68),
    (.basic (.pos (.cap 6)), 68),
    (.basic (.pos (.paircap 9 12)), 24),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 68),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 24),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 27),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 40),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 27),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 68),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14])), 44),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 24),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12, 13])), 68),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 24),
    (.basic (.pos (.contact 0 1)), 148),
    (.basic (.pos (.contact 0 2)), 32),
    (.basic (.pos (.contact 0 4)), 124),
    (.basic (.pos (.contact 0 5)), 104),
    (.basic (.pos (.nosilent 0 7 1 2)), 32),
    (.basic (.pos (.nosilent 0 8 1 3)), 136),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 104),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 104),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 24),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 68),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 24),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 68),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 68),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 24),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 44),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 92),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 48),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 17),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 28),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 17),
    (.basic (.pos (.le 0 13 0)), 308),
    (.basic (.pos (.ge 0 14 0)), 240) ]

theorem contact15816Leaf1_closed : Contact.Closed contact15816 (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: []))) :=
  Contact.leaf contact15816Leaf1 (by decide +kernel) (by decide +kernel)

def contact15816Leaf2 : List (Contact.Entry contact15816.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 16),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 1),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 2),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 2),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 2),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 8),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 4)), 8),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 4),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 4),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 4),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 2),
    (.basic (.pos (.ge 0 14 1)), 16) ]

theorem contact15816Leaf2_closed : Contact.Closed contact15816 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15816Leaf2 (by decide +kernel) (by decide +kernel)

def contact15816Leaf3 : List (Contact.Entry contact15816.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 16),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 1),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 2),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 2),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 2),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 8),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 4)), 8),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 4),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 4),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 2),
    (.basic (.pos (.ge 0 14 2)), 16) ]

theorem contact15816Leaf3_closed : Contact.Closed contact15816 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15816Leaf3 (by decide +kernel) (by decide +kernel)

def contact15816Leaf4 : List (Contact.Entry contact15816.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 18),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.cap 5)), 6),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 6),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 3),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14])), 4),
    (.basic (.pos (.contact 0 1)), 18),
    (.basic (.pos (.contact 0 2)), 10),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 5)), 6),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 18),
    (.basic (.pos (.nosilent 0 8 1 3)), 18),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 2),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 6),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 6),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 14 [0, 2, 4, 5, 9, 14] 1 (-5) (38), 2),
    (.basic (.pos (.ge 0 13 0)), 18) ]

theorem contact15816Leaf4_closed : Contact.Closed contact15816 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15816Leaf4 (by decide +kernel) (by decide +kernel)

def contact15816Leaf5 : List (Contact.Entry contact15816.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 18),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.cap 5)), 6),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 6),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 3),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14])), 4),
    (.basic (.pos (.contact 0 1)), 18),
    (.basic (.pos (.contact 0 2)), 10),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 5)), 6),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 18),
    (.basic (.pos (.nosilent 0 8 1 3)), 18),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 2),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 6),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 6),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 14 [0, 2, 4, 5, 9, 14] 1 (-5) (38), 2),
    (.basic (.pos (.ge 0 13 1)), 18) ]

theorem contact15816Leaf5_closed : Contact.Closed contact15816 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15816Leaf5 (by decide +kernel) (by decide +kernel)

def contact15816Leaf6 : List (Contact.Entry contact15816.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 18),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.cap 5)), 6),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 6),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 3),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 14])), 4),
    (.basic (.pos (.contact 0 1)), 18),
    (.basic (.pos (.contact 0 2)), 10),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 5)), 6),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 18),
    (.basic (.pos (.nosilent 0 8 1 3)), 18),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 2),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 6),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 6),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 14 [0, 2, 4, 5, 9, 14] 1 (-5) (38), 2),
    (.basic (.pos (.ge 0 13 2)), 18) ]

theorem contact15816Leaf6_closed : Contact.Closed contact15816 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15816Leaf6 (by decide +kernel) (by decide +kernel)

theorem contact15816_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (38, 1), (26, 1)] :=
  Contact.dead contact15816_plainE (by decide +kernel) (Contact.branch 0 13 0 (Contact.branch 0 14 0 contact15816Leaf0_closed (Contact.branch 0 14 1 contact15816Leaf1_closed (Contact.branch 0 14 2 contact15816Leaf2_closed contact15816Leaf3_closed))) (Contact.branch 0 13 1 contact15816Leaf4_closed (Contact.branch 0 13 2 contact15816Leaf5_closed contact15816Leaf6_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 38, 26]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
