import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15840. A private group that is empty is not listed. -/
def contact15840 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 5}, {2, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15840_nz : NeZero contact15840.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15840_plainE : contact15840.plainE := by
  decide +kernel

def contact15840Leaf0 : List (Contact.Entry contact15840.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 20),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.paircap 10 11)), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 3),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 2),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 4),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 8),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 4),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 4),
    (.basic (.pos (.contact 0 1)), 12),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 16),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13, 14])), 8),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 4),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 8),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 4),
    (.basic (.pos (.sees 10 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 13 [0, 1, 3, 6, 13] 1 (-4) (38), 4),
    (.line 0 14 [0, 3, 4, 5, 10, 14] 1 (-5) (38), 4),
    (.basic (.pos (.le 0 13 0)), 24),
    (.basic (.pos (.le 0 14 0)), 24) ]

theorem contact15840Leaf0_closed : Contact.Closed contact15840 (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: [])) :=
  Contact.leaf contact15840Leaf0 (by decide +kernel) (by decide +kernel)

def contact15840Leaf1 : List (Contact.Entry contact15840.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 432),
    (.basic (.pos (.cap 2)), 124),
    (.basic (.pos (.cap 3)), 80),
    (.basic (.pos (.cap 4)), 32),
    (.basic (.pos (.cap 5)), 32),
    (.basic (.pos (.cap 6)), 80),
    (.basic (.pos (.paircap 9 10)), 32),
    (.basic (.pos (.paircap 10 11)), 80),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 124),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 67),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 7),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 76),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 32),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 48),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 48),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 48),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12])), 32),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 32),
    (.basic (.pos (.contact 0 1)), 228),
    (.basic (.pos (.contact 0 2)), 28),
    (.basic (.pos (.contact 0 3)), 116),
    (.basic (.pos (.contact 0 4)), 212),
    (.basic (.pos (.contact 0 5)), 164),
    (.basic (.pos (.nosilent 0 7 1 2)), 308),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 32),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 192),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 48),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 76),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 48),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 32),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 32),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 32),
    (.basic (.pos (.sees 10 5 [6, 11, 12, 13])), 80),
    (.basic (.pos (.sees 13 4 [5, 10, 12, 14])), 32),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 80),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 57),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 69),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 80),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 32),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 32),
    (.line 0 13 [0, 1, 3, 6, 13] 1 (-4) (38), 80),
    (.basic (.pos (.le 0 13 0)), 432),
    (.basic (.pos (.ge 0 14 0)), 400) ]

theorem contact15840Leaf1_closed : Contact.Closed contact15840 (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: []))) :=
  Contact.leaf contact15840Leaf1 (by decide +kernel) (by decide +kernel)

def contact15840Leaf2 : List (Contact.Entry contact15840.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 260),
    (.basic (.pos (.cap 2)), 76),
    (.basic (.pos (.cap 3)), 52),
    (.basic (.pos (.cap 6)), 50),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 76),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 65),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 46),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 22),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 30),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 30),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 30),
    (.basic (.pos (.contact 0 1)), 134),
    (.basic (.pos (.contact 0 2)), 10),
    (.basic (.pos (.contact 0 3)), 60),
    (.basic (.pos (.contact 0 4)), 142),
    (.basic (.pos (.contact 0 5)), 112),
    (.basic (.pos (.nosilent 0 7 1 2)), 184),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 130),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 30),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 46),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 2),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 30),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 22),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 20),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 50),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 33),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 46),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 52),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 20),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 20),
    (.line 0 13 [0, 1, 3, 6, 13] 1 (-4) (38), 50),
    (.basic (.pos (.le 0 13 0)), 260),
    (.basic (.pos (.ge 0 14 1)), 260) ]

theorem contact15840Leaf2_closed : Contact.Closed contact15840 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15840Leaf2 (by decide +kernel) (by decide +kernel)

def contact15840Leaf3 : List (Contact.Entry contact15840.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 260),
    (.basic (.pos (.cap 2)), 76),
    (.basic (.pos (.cap 3)), 52),
    (.basic (.pos (.cap 6)), 50),
    (.basic (.pos (.paircap 10 11)), 50),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 76),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 65),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 46),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 22),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 30),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 30),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 30),
    (.basic (.pos (.contact 0 1)), 134),
    (.basic (.pos (.contact 0 2)), 10),
    (.basic (.pos (.contact 0 3)), 60),
    (.basic (.pos (.contact 0 4)), 142),
    (.basic (.pos (.contact 0 5)), 112),
    (.basic (.pos (.nosilent 0 7 1 2)), 184),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 130),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 30),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 46),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 2),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 14])), 30),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 22),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 20),
    (.basic (.pos (.sees 10 5 [6, 11, 12, 13])), 50),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 50),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 33),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 46),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 52),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 20),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 20),
    (.line 0 13 [0, 1, 3, 6, 13] 1 (-4) (38), 50),
    (.basic (.pos (.le 0 13 0)), 260),
    (.basic (.pos (.ge 0 14 2)), 260) ]

theorem contact15840Leaf3_closed : Contact.Closed contact15840 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15840Leaf3 (by decide +kernel) (by decide +kernel)

def contact15840Leaf4 : List (Contact.Entry contact15840.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 280),
    (.basic (.pos (.cap 2)), 112),
    (.basic (.pos (.cap 3)), 24),
    (.basic (.pos (.cap 4)), 64),
    (.basic (.pos (.cap 5)), 60),
    (.basic (.pos (.cap 6)), 20),
    (.basic (.pos (.cap 9)), 40),
    (.basic (.pos (.paircap 9 10)), 20),
    (.basic (.pos (.paircap 10 11)), 20),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 72),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 36),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 21),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 60),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 12),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 20),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 39),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 40),
    (.basic (.pos (.floor {0, 2, 5} [0, 1, 3, 6, 13])), 20),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 4),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 40),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12])), 16),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 60),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 14])), 4),
    (.basic (.pos (.contact 0 1)), 148),
    (.basic (.pos (.contact 0 3)), 104),
    (.basic (.pos (.contact 0 6)), 124),
    (.basic (.pos (.nosilent 0 7 1 2)), 168),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 100),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 116),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 52),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 60),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 20),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 24),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 60),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 40),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 20),
    (.basic (.pos (.sees 10 5 [6, 11, 12, 13])), 16),
    (.basic (.pos (.sees 12 3 [4, 9, 11, 14])), 40),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 40),
    (.basic (.pos (.sees 14 5 [6, 11, 12, 13])), 16),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 36),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 11),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 20),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 24),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 21),
    (.basic (.pos (.ge 0 13 0)), 260) ]

theorem contact15840Leaf4_closed : Contact.Closed contact15840 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15840Leaf4 (by decide +kernel) (by decide +kernel)

def contact15840Leaf5 : List (Contact.Entry contact15840.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 67),
    (.basic (.pos (.cap 2)), 27),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 19),
    (.basic (.pos (.cap 5)), 16),
    (.basic (.pos (.cap 9)), 11),
    (.basic (.pos (.paircap 9 10)), 5),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 2),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 16),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 5),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 8),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 11),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 11),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 14])), 2),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12])), 1),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 16),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 3)), 27),
    (.basic (.pos (.contact 0 6)), 33),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 20),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 23),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 11),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 16),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 16),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 11),
    (.basic (.pos (.sees 12 3 [4, 9, 11, 14])), 11),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 11),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 7),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 7),
    (.line 0 14 [0, 3, 4, 5, 10, 14] 1 (-5) (38), 1),
    (.basic (.pos (.ge 0 13 1)), 67) ]

theorem contact15840Leaf5_closed : Contact.Closed contact15840 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15840Leaf5 (by decide +kernel) (by decide +kernel)

def contact15840Leaf6 : List (Contact.Entry contact15840.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 67),
    (.basic (.pos (.cap 2)), 27),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 19),
    (.basic (.pos (.cap 5)), 16),
    (.basic (.pos (.cap 9)), 11),
    (.basic (.pos (.paircap 9 10)), 5),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 8),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 2),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 16),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 5),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 8),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 11),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 11),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10, 14])), 2),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12])), 1),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 16),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 3)), 27),
    (.basic (.pos (.contact 0 6)), 33),
    (.basic (.pos (.nosilent 0 7 1 2)), 40),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 20),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 23),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 11),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 16),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 8),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 16),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 14])), 11),
    (.basic (.pos (.sees 12 3 [4, 9, 11, 14])), 11),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 11),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 8),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 7),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 7),
    (.line 0 14 [0, 3, 4, 5, 10, 14] 1 (-5) (38), 1),
    (.basic (.pos (.ge 0 13 2)), 67) ]

theorem contact15840Leaf6_closed : Contact.Closed contact15840 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15840Leaf6 (by decide +kernel) (by decide +kernel)

theorem contact15840_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (37, 1), (28, 1)] :=
  Contact.dead contact15840_plainE (by decide +kernel) (Contact.branch 0 13 0 (Contact.branch 0 14 0 contact15840Leaf0_closed (Contact.branch 0 14 1 contact15840Leaf1_closed (Contact.branch 0 14 2 contact15840Leaf2_closed contact15840Leaf3_closed))) (Contact.branch 0 13 1 contact15840Leaf4_closed (Contact.branch 0 13 2 contact15840Leaf5_closed contact15840Leaf6_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 37, 28]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
