import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15836. A private group that is empty is not listed. -/
def contact15836 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 4}, {0, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15836_nz : NeZero contact15836.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15836_plainE : contact15836.plainE := by
  decide +kernel

def contact15836Leaf0 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 1),
    (.basic (.pos (.le 0 13 0)), 1) ]

theorem contact15836Leaf0_closed : Contact.Closed contact15836 (.pos (.le 0 13 0) :: []) :=
  Contact.leaf contact15836Leaf0 (by decide +kernel) (by decide +kernel)

def contact15836Leaf1 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 1),
    (.basic (.pos (.le 0 14 0)), 1) ]

theorem contact15836Leaf1_closed : Contact.Closed contact15836 (.pos (.le 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15836Leaf1 (by decide +kernel) (by decide +kernel)

def contact15836Leaf2 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.nosilent 0 7 1 2)), 1),
    (.basic (.pos (.le 0 7 0)), 1) ]

theorem contact15836Leaf2_closed : Contact.Closed contact15836 (.pos (.le 0 7 0) :: (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))) :=
  Contact.leaf contact15836Leaf2 (by decide +kernel) (by decide +kernel)

def contact15836Leaf3 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 106),
    (.basic (.pos (.cap 1)), 6),
    (.basic (.pos (.cap 2)), 32),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 6),
    (.basic (.pos (.cap 5)), 6),
    (.basic (.pos (.cap 6)), 20),
    (.basic (.pos (.paircap 7 11)), 6),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 26),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 3),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 36),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 6),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 4),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 6),
    (.basic (.pos (.floor {0, 2, 5} [0, 1, 3, 6])), 6),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 6),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 6),
    (.basic (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 7, 9, 11, 14])), 6),
    (.basic (.pos (.floor {0, 2, 4, 5} [0, 1, 3, 5, 6, 10, 12, 13])), 6),
    (.basic (.pos (.contact 0 1)), 62),
    (.basic (.pos (.contact 0 4)), 48),
    (.basic (.pos (.contact 0 5)), 68),
    (.basic (.pos (.contact 0 6)), 28),
    (.basic (.pos (.nosilent 0 7 1 2)), 68),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 6),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 40),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 32),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 6),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 6),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 13])), 6),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 6),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 10),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 10),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 32),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 17),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 12),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 20),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 20),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 60),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 100),
    (.basic (.pos (.le 0 8 0)), 106) ]

theorem contact15836Leaf3_closed : Contact.Closed contact15836 (.pos (.le 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))))) :=
  Contact.leaf contact15836Leaf3 (by decide +kernel) (by decide +kernel)

def contact15836Leaf4 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 20),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 12),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 3),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 20),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 10),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 8),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 12),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 3)), 28),
    (.basic (.pos (.contact 0 4)), 12),
    (.basic (.pos (.contact 0 5)), 28),
    (.basic (.pos (.contact 0 6)), 12),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 20),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 20),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 12),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 10),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 60),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 40),
    (.basic (.pos (.ge 0 8 0)), 40) ]

theorem contact15836Leaf4_closed : Contact.Closed contact15836 (.pos (.le 0 8 1) :: (.pos (.ge 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])))))))) :=
  Contact.leaf contact15836Leaf4 (by decide +kernel) (by decide +kernel)

def contact15836Leaf5 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 2),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 6),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 2),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 2),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 5),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 3)), 10),
    (.basic (.pos (.contact 0 4)), 10),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 16),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 2),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 2),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 2),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 2),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 2),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 2),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 20),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 20),
    (.basic (.pos (.ge 0 8 1)), 16) ]

theorem contact15836Leaf5_closed : Contact.Closed contact15836 (.pos (.le 0 8 2) :: (.pos (.ge 0 8 1) :: (.pos (.ge 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))))))) :=
  Contact.leaf contact15836Leaf5 (by decide +kernel) (by decide +kernel)

def contact15836Leaf6 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 16),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 5),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 22),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 6),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 6),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 6),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 15),
    (.basic (.pos (.contact 0 1)), 44),
    (.basic (.pos (.contact 0 2)), 16),
    (.basic (.pos (.contact 0 3)), 42),
    (.basic (.pos (.contact 0 4)), 26),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.contact 0 6)), 24),
    (.basic (.pos (.nosilent 0 7 1 2)), 44),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 6),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 6),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 13])), 16),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 16),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 6),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 6),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 6),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 6),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 6),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 6),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 11),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 12),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 12),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 9),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 60),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 60),
    (.basic (.pos (.ge 0 8 2)), 60) ]

theorem contact15836Leaf6_closed : Contact.Closed contact15836 (.pos (.ge 0 8 2) :: (.pos (.ge 0 8 1) :: (.pos (.ge 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))))))) :=
  Contact.leaf contact15836Leaf6 (by decide +kernel) (by decide +kernel)

def contact15836Leaf7 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 6),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 2),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 2),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 2),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 5),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 3)), 10),
    (.basic (.pos (.contact 0 4)), 10),
    (.basic (.pos (.contact 0 5)), 4),
    (.basic (.pos (.contact 0 6)), 8),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 2),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 2),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 2),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 2),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 2),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 2),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 20),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 20),
    (.basic (.pos (.ge 0 7 1)), 16) ]

theorem contact15836Leaf7_closed : Contact.Closed contact15836 (.pos (.le 0 7 2) :: (.pos (.ge 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))))) :=
  Contact.leaf contact15836Leaf7 (by decide +kernel) (by decide +kernel)

def contact15836Leaf8 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 2),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 6),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 2),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 2),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 5),
    (.basic (.pos (.contact 0 1)), 16),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 3)), 10),
    (.basic (.pos (.contact 0 4)), 10),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 2),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 2),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 9])), 2),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 2),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 2),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 2),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 13])), 2),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 4),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 20),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 20),
    (.basic (.pos (.ge 0 7 2)), 16) ]

theorem contact15836Leaf8_closed : Contact.Closed contact15836 (.pos (.ge 0 7 2) :: (.pos (.ge 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))))) :=
  Contact.leaf contact15836Leaf8 (by decide +kernel) (by decide +kernel)

def contact15836Leaf9 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 5)), 8),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.paircap 8 12)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 20),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 2),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 20),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 10),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 12),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 8),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 3)), 12),
    (.basic (.pos (.contact 0 4)), 28),
    (.basic (.pos (.contact 0 5)), 12),
    (.basic (.pos (.contact 0 6)), 28),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 20),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 20),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 8),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 12),
    (.basic (.pos (.sees 8 4 [5, 10, 12, 13])), 8),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 5),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 10),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 12),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 10),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 40),
    (.basic (.pos (.ge 0 14 1)), 60) ]

theorem contact15836Leaf9_closed : Contact.Closed contact15836 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))) :=
  Contact.leaf contact15836Leaf9 (by decide +kernel) (by decide +kernel)

def contact15836Leaf10 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 5)), 8),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 2),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 20),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 10),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 12),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 8),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 3)), 12),
    (.basic (.pos (.contact 0 4)), 28),
    (.basic (.pos (.contact 0 5)), 32),
    (.basic (.pos (.contact 0 6)), 8),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 20),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 20),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 8),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 12),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 20),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 5),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 10),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 12),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 10),
    (.line 0 13 [0, 1, 3, 5, 10, 13] 0 (-1) (1), 40),
    (.basic (.pos (.ge 0 14 2)), 60) ]

theorem contact15836Leaf10_closed : Contact.Closed contact15836 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: []))))) :=
  Contact.leaf contact15836Leaf10 (by decide +kernel) (by decide +kernel)

def contact15836Leaf11 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.paircap 9 12)), 8),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 20),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 2),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 20),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 13),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 8),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 12),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 3)), 28),
    (.basic (.pos (.contact 0 4)), 24),
    (.basic (.pos (.contact 0 5)), 28),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 20),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 8),
    (.basic (.pos (.sees 9 5 [6, 11, 12, 14])), 8),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 10),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 8),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 12),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 7),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 40),
    (.basic (.pos (.ge 0 13 1)), 60) ]

theorem contact15836Leaf11_closed : Contact.Closed contact15836 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15836Leaf11 (by decide +kernel) (by decide +kernel)

def contact15836Leaf12 : List (Contact.Entry contact15836.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 20),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 8),
    (.basic (.pos (.paircap 9 12)), 8),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 2),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 20),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 13),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 8),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 12),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 3)), 28),
    (.basic (.pos (.contact 0 4)), 24),
    (.basic (.pos (.contact 0 5)), 28),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 20),
    (.basic (.pos (.sees 5 0 [1, 7, 13, 14])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 13, 14])), 8),
    (.basic (.pos (.sees 9 5 [6, 11, 12, 14])), 8),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 20),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 10),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 8),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 12),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 8),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 7),
    (.line 0 14 [0, 1, 4, 6, 11, 14] 0 (-1) (1), 40),
    (.basic (.pos (.ge 0 13 2)), 60) ]

theorem contact15836Leaf12_closed : Contact.Closed contact15836 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15836Leaf12 (by decide +kernel) (by decide +kernel)

theorem contact15836_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (21, 1), (41, 1)] :=
  Contact.dead contact15836_plainE (by decide +kernel) (Contact.branch 0 13 0 contact15836Leaf0_closed (Contact.branch 0 13 1 (Contact.branch 0 14 0 contact15836Leaf1_closed (Contact.branch 0 14 1 (Contact.branch 0 7 0 contact15836Leaf2_closed (Contact.branch 0 7 1 (Contact.branch 0 8 0 contact15836Leaf3_closed (Contact.branch 0 8 1 contact15836Leaf4_closed (Contact.branch 0 8 2 contact15836Leaf5_closed contact15836Leaf6_closed))) (Contact.branch 0 7 2 contact15836Leaf7_closed contact15836Leaf8_closed))) (Contact.branch 0 14 2 contact15836Leaf9_closed contact15836Leaf10_closed))) (Contact.branch 0 13 2 contact15836Leaf11_closed contact15836Leaf12_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 21, 41]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
