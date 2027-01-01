import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15806. A private group that is empty is not listed. -/
def contact15806 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 5}, {1, 2, 5}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15806_nz : NeZero contact15806.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15806_plainE : contact15806.plainE := by
  decide +kernel

def contact15806Leaf0 : List (Contact.Entry contact15806.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 35),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 16),
    (.basic (.pos (.cap 4)), 10),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 8),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 8),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 8),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11])), 8),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 12, 13])), 8),
    (.basic (.pos (.contact 0 1)), 19),
    (.basic (.pos (.contact 0 3)), 1),
    (.basic (.pos (.contact 0 4)), 7),
    (.basic (.pos (.nosilent 0 7 1 2)), 18),
    (.basic (.pos (.nosilent 0 8 1 3)), 1),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 9),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13, 14])), 2),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 17),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 9),
    (.basic (.pos (.sees 2 4 [5, 10, 11, 14])), 8),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13, 14])), 2),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 8),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 2),
    (.line 0 14 [0, 3, 5, 6, 10, 14] 1 (-5) (38), 8),
    (.basic (.pos (.le 0 13 0)), 41),
    (.basic (.pos (.le 0 14 0)), 41) ]

theorem contact15806Leaf0_closed : Contact.Closed contact15806 (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: [])) :=
  Contact.leaf contact15806Leaf0 (by decide +kernel) (by decide +kernel)

def contact15806Leaf1 : List (Contact.Entry contact15806.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 11),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 5),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 7),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 4),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 4),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 3)), 12),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.nosilent 0 8 1 3)), 16),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 8),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 4),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 8),
    (.basic (.pos (.sees 2 4 [5, 10, 11, 14])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13, 14])), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 14 0)), 12) ]

theorem contact15806Leaf1_closed : Contact.Closed contact15806 (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: []))) :=
  Contact.leaf contact15806Leaf1 (by decide +kernel) (by decide +kernel)

def contact15806Leaf2 : List (Contact.Entry contact15806.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 11),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 5),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 5),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 4),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 4),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 3)), 12),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.contact 0 6)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.nosilent 0 8 1 3)), 16),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 8),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 11, 14])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13, 14])), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 3),
    (.basic (.pos (.ge 0 14 1)), 20) ]

theorem contact15806Leaf2_closed : Contact.Closed contact15806 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15806Leaf2 (by decide +kernel) (by decide +kernel)

def contact15806Leaf3 : List (Contact.Entry contact15806.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 11),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 5),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 5),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 4),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 4),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 3)), 12),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.contact 0 6)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.nosilent 0 8 1 3)), 16),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 8),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 11, 14])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13, 14])), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 3),
    (.basic (.pos (.ge 0 14 2)), 20) ]

theorem contact15806Leaf3_closed : Contact.Closed contact15806 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15806Leaf3 (by decide +kernel) (by decide +kernel)

def contact15806Leaf4 : List (Contact.Entry contact15806.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 48),
    (.basic (.pos (.cap 2)), 8),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 20),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 19),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 14),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 15),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 8),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 11])), 4),
    (.basic (.pos (.floor {1, 2, 3, 5} [0, 2, 3, 4, 6, 9, 12, 13])), 4),
    (.basic (.pos (.contact 0 1)), 36),
    (.basic (.pos (.contact 0 2)), 12),
    (.basic (.pos (.contact 0 3)), 24),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.nosilent 0 8 1 3)), 28),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 20),
    (.basic (.pos (.sees 0 5 [6, 12, 13, 14])), 4),
    (.basic (.pos (.sees 2 4 [5, 10, 11, 14])), 8),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13, 14])), 16),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 5),
    (.line 0 14 [0, 3, 5, 6, 10, 14] 1 (-5) (38), 4),
    (.basic (.pos (.ge 0 13 0)), 32) ]

theorem contact15806Leaf4_closed : Contact.Closed contact15806 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15806Leaf4 (by decide +kernel) (by decide +kernel)

def contact15806Leaf5 : List (Contact.Entry contact15806.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 40),
    (.basic (.pos (.cap 1)), 4),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 6),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 4),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 14),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 11),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 4),
    (.basic (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 12])), 4),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 13])), 4),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 2)), 20),
    (.basic (.pos (.contact 0 3)), 20),
    (.basic (.pos (.contact 0 6)), 16),
    (.basic (.pos (.nosilent 0 7 1 2)), 36),
    (.basic (.pos (.nosilent 0 8 1 3)), 4),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 16),
    (.basic (.pos (.sees 1 4 [5, 10, 11, 14])), 4),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 4),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 4),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 4),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13, 14])), 16),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 4),
    (.basic (.pos (.sees 13 0 [1, 7, 8])), 4),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 12),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 6),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 5),
    (.line 0 14 [0, 3, 5, 6, 10, 14] 1 (-5) (38), 4),
    (.basic (.pos (.ge 0 13 1)), 36) ]

theorem contact15806Leaf5_closed : Contact.Closed contact15806 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15806Leaf5 (by decide +kernel) (by decide +kernel)

def contact15806Leaf6 : List (Contact.Entry contact15806.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 48),
    (.basic (.pos (.cap 1)), 6),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 20),
    (.basic (.pos (.cap 5)), 3),
    (.basic (.pos (.paircap 6 10)), 3),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 3),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 3),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 10),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 5),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 11])), 21),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 12])), 13),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 3),
    (.basic (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10])), 3),
    (.basic (.pos (.contact 0 1)), 34),
    (.basic (.pos (.contact 0 2)), 22),
    (.basic (.pos (.contact 0 3)), 26),
    (.basic (.pos (.contact 0 6)), 25),
    (.basic (.pos (.nosilent 0 7 1 2)), 42),
    (.basic (.pos (.nosilent 0 8 1 3)), 12),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 20),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 3),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 3),
    (.basic (.pos (.sees 0 4 [5, 10, 11, 14])), 17),
    (.basic (.pos (.sees 1 3 [4, 9, 11, 12])), 3),
    (.basic (.pos (.sees 1 4 [5, 10, 11, 14])), 3),
    (.basic (.pos (.sees 1 5 [6, 12, 13, 14])), 3),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 5),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 12])), 3),
    (.basic (.pos (.sees 3 5 [6, 12, 13, 14])), 5),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13, 14])), 20),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13])), 3),
    (.basic (.pos (.sees 13 0 [1, 7, 8])), 3),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 11),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 7),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 5, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 7),
    (.line 0 14 [0, 3, 5, 6, 10, 14] 1 (-5) (38), 3),
    (.basic (.pos (.ge 0 13 2)), 48) ]

theorem contact15806Leaf6_closed : Contact.Closed contact15806 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15806Leaf6 (by decide +kernel) (by decide +kernel)

theorem contact15806_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (24, 1), (40, 1), (38, 1), (52, 1)] :=
  Contact.dead contact15806_plainE (by decide +kernel) (Contact.branch 0 13 0 (Contact.branch 0 14 0 contact15806Leaf0_closed (Contact.branch 0 14 1 contact15806Leaf1_closed (Contact.branch 0 14 2 contact15806Leaf2_closed contact15806Leaf3_closed))) (Contact.branch 0 13 1 contact15806Leaf4_closed (Contact.branch 0 13 2 contact15806Leaf5_closed contact15806Leaf6_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 24, 40, 38, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
