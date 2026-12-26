import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15857. A private group that is empty is not listed. -/
def contact15857 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 4}, {1, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15857_nz : NeZero contact15857.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15857_plainE : contact15857.plainE := by
  decide +kernel

def contact15857Leaf0 : List (Contact.Entry contact15857.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 12),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 4),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 4),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 4),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13, 14])), 4),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 13])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 14 [0, 2, 4, 6, 11, 14] 1 (-5) (38), 4),
    (.basic (.pos (.le 0 14 0)), 20) ]

theorem contact15857Leaf0_closed : Contact.Closed contact15857 (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: [])) :=
  Contact.leaf contact15857Leaf0 (by decide +kernel) (by decide +kernel)

def contact15857Leaf1 : List (Contact.Entry contact15857.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 5),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 6),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 7),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 1),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10])), 4),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 2)), 12),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 20),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 4),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 4, 5, 13] 1 (-4) (38), 4),
    (.basic (.pos (.le 0 13 0)), 20),
    (.basic (.pos (.ge 0 14 0)), 20) ]

theorem contact15857Leaf1_closed : Contact.Closed contact15857 (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: []))) :=
  Contact.leaf contact15857Leaf1 (by decide +kernel) (by decide +kernel)

def contact15857Leaf2 : List (Contact.Entry contact15857.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 1)), 4),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 1),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 6),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 7),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 1),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 4),
    (.basic (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 9, 10, 13])), 4),
    (.basic (.pos (.contact 0 1)), 12),
    (.basic (.pos (.contact 0 2)), 12),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 4),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 4, 5, 13] 1 (-4) (38), 4),
    (.basic (.pos (.le 0 13 0)), 20),
    (.basic (.pos (.ge 0 14 1)), 20) ]

theorem contact15857Leaf2_closed : Contact.Closed contact15857 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15857Leaf2 (by decide +kernel) (by decide +kernel)

def contact15857Leaf3 : List (Contact.Entry contact15857.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 1)), 4),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 1),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 6),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 7),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 1),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 4),
    (.basic (.pos (.floor {0, 2, 3, 4} [0, 1, 3, 4, 5, 9, 10, 13])), 4),
    (.basic (.pos (.contact 0 1)), 12),
    (.basic (.pos (.contact 0 2)), 12),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 14])), 4),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 14])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 4, 5, 13] 1 (-4) (38), 4),
    (.basic (.pos (.le 0 13 0)), 20),
    (.basic (.pos (.ge 0 14 2)), 20) ]

theorem contact15857Leaf3_closed : Contact.Closed contact15857 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15857Leaf3 (by decide +kernel) (by decide +kernel)

def contact15857Leaf4 : List (Contact.Entry contact15857.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.floor {1} [0, 2])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 3),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 5)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 13 0)), 8) ]

theorem contact15857Leaf4_closed : Contact.Closed contact15857 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15857Leaf4 (by decide +kernel) (by decide +kernel)

def contact15857Leaf5 : List (Contact.Entry contact15857.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.floor {4} [0, 5])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 3),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 13 1)), 8) ]

theorem contact15857Leaf5_closed : Contact.Closed contact15857 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15857Leaf5 (by decide +kernel) (by decide +kernel)

def contact15857Leaf6 : List (Contact.Entry contact15857.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.floor {1} [0, 2])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 3),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 3),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 4)), 4),
    (.basic (.pos (.contact 0 5)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 13 2)), 8) ]

theorem contact15857Leaf6_closed : Contact.Closed contact15857 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15857Leaf6 (by decide +kernel) (by decide +kernel)

theorem contact15857_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (25, 1), (42, 1)] :=
  Contact.dead contact15857_plainE (by decide +kernel) (Contact.branch 0 13 0 (Contact.branch 0 14 0 contact15857Leaf0_closed (Contact.branch 0 14 1 contact15857Leaf1_closed (Contact.branch 0 14 2 contact15857Leaf2_closed contact15857Leaf3_closed))) (Contact.branch 0 13 1 contact15857Leaf4_closed (Contact.branch 0 13 2 contact15857Leaf5_closed contact15857Leaf6_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 25, 42]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
