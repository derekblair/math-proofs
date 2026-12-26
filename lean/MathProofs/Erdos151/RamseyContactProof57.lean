import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15835. A private group that is empty is not listed. -/
def contact15835 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 3}, {1, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15835_nz : NeZero contact15835.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15835_plainE : contact15835.plainE := by
  decide +kernel

def contact15835Leaf0 : List (Contact.Entry contact15835.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 80),
    (.basic (.pos (.cap 1)), 8),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.cap 5)), 16),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.paircap 8 12)), 4),
    (.basic (.pos (.paircap 9 12)), 8),
    (.basic (.pos (.floor {4} [0, 5])), 4),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 6),
    (.basic (.pos (.floor {0, 4} [0, 1, 5])), 4),
    (.basic (.pos (.floor {0, 5} [0, 1, 6])), 8),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 1),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 7),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 4),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 8),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 8),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 12),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 8),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 4),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 4),
    (.basic (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 13])), 8),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12, 14])), 4),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 8),
    (.basic (.pos (.contact 0 1)), 32),
    (.basic (.pos (.contact 0 5)), 8),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 32),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 28),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 20),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 32),
    (.basic (.pos (.sees 1 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 12),
    (.basic (.pos (.sees 5 3 [4, 9, 11, 13])), 4),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 12),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 22),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1),
    (.line 0 13 [0, 1, 3, 4, 13] 1 (-4) (38), 8),
    (.line 0 14 [0, 2, 5, 6, 12, 14] 1 (-5) (38), 16),
    (.basic (.pos (.le 0 13 0)), 80),
    (.basic (.pos (.le 0 14 0)), 80) ]

theorem contact15835Leaf0_closed : Contact.Closed contact15835 (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: [])) :=
  Contact.leaf contact15835Leaf0 (by decide +kernel) (by decide +kernel)

def contact15835Leaf1 : List (Contact.Entry contact15835.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 796),
    (.basic (.pos (.cap 1)), 84),
    (.basic (.pos (.cap 2)), 308),
    (.basic (.pos (.cap 3)), 84),
    (.basic (.pos (.cap 4)), 84),
    (.basic (.pos (.cap 5)), 212),
    (.basic (.pos (.cap 6)), 120),
    (.basic (.pos (.paircap 8 12)), 60),
    (.basic (.pos (.paircap 9 12)), 60),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 308),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 24),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 60),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 60),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 1),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 152),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 60),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 152),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 60),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 96),
    (.basic (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 13])), 84),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12, 14])), 60),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 60),
    (.basic (.pos (.contact 0 1)), 404),
    (.basic (.pos (.contact 0 5)), 228),
    (.basic (.pos (.contact 0 6)), 320),
    (.basic (.pos (.nosilent 0 7 1 2)), 404),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 84),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 260),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 260),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 84),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 92),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 24),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 24),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 212),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 120),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 36),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 36),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 60),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 83),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 116),
    (.line 0 13 [0, 1, 3, 4, 13] 1 (-4) (38), 84),
    (.basic (.pos (.le 0 13 0)), 796),
    (.basic (.pos (.ge 0 14 0)), 580) ]

theorem contact15835Leaf1_closed : Contact.Closed contact15835 (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: []))) :=
  Contact.leaf contact15835Leaf1 (by decide +kernel) (by decide +kernel)

def contact15835Leaf2 : List (Contact.Entry contact15835.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 80),
    (.basic (.pos (.cap 1)), 12),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 12),
    (.basic (.pos (.cap 6)), 16),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 8),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 9),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 9),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 12),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 2),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 6),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 16),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 16),
    (.basic (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 13])), 12),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 5)), 40),
    (.basic (.pos (.contact 0 6)), 36),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 28),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 28),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 16),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 16),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 20),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 10),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 6),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 16),
    (.line 0 13 [0, 1, 3, 4, 13] 1 (-4) (38), 12),
    (.basic (.pos (.le 0 13 0)), 80),
    (.basic (.pos (.ge 0 14 1)), 80) ]

theorem contact15835Leaf2_closed : Contact.Closed contact15835 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15835Leaf2 (by decide +kernel) (by decide +kernel)

def contact15835Leaf3 : List (Contact.Entry contact15835.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 80),
    (.basic (.pos (.cap 1)), 12),
    (.basic (.pos (.cap 2)), 28),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 12),
    (.basic (.pos (.cap 5)), 16),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 8),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 9),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 9),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 12),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 6),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 2),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 16),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 16),
    (.basic (.pos (.floor {0, 1, 2, 3} [0, 1, 2, 3, 4, 7, 8, 9, 13])), 12),
    (.basic (.pos (.contact 0 1)), 40),
    (.basic (.pos (.contact 0 5)), 24),
    (.basic (.pos (.contact 0 6)), 52),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 2 [3, 8, 10, 13])), 28),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 13])), 28),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 28),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 12),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 16),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 20),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 6),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 10),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 16),
    (.line 0 13 [0, 1, 3, 4, 13] 1 (-4) (38), 12),
    (.basic (.pos (.le 0 13 0)), 80),
    (.basic (.pos (.ge 0 14 2)), 80) ]

theorem contact15835Leaf3_closed : Contact.Closed contact15835 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15835Leaf3 (by decide +kernel) (by decide +kernel)

def contact15835Leaf4 : List (Contact.Entry contact15835.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 540),
    (.basic (.pos (.cap 2)), 180),
    (.basic (.pos (.cap 3)), 40),
    (.basic (.pos (.cap 4)), 68),
    (.basic (.pos (.cap 5)), 72),
    (.basic (.pos (.cap 6)), 108),
    (.basic (.pos (.paircap 8 12)), 40),
    (.basic (.pos (.paircap 9 12)), 68),
    (.basic (.pos (.floor {4} [0, 5])), 20),
    (.basic (.pos (.floor {5} [0, 6])), 124),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 63),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 40),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 68),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 32),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 68),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 4),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 40),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 72),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12, 14])), 40),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 68),
    (.basic (.pos (.contact 0 1)), 360),
    (.basic (.pos (.contact 0 3)), 280),
    (.basic (.pos (.contact 0 4)), 224),
    (.basic (.pos (.contact 0 6)), 36),
    (.basic (.pos (.pair 2 5 (none : Option (Fin 15)))), 36),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 268),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 92),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 40),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 13])), 40),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 68),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 68),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 72),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 108),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 180),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 80),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 73),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 40),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 68),
    (.basic (.pos (.ge 0 13 0)), 540) ]

theorem contact15835Leaf4_closed : Contact.Closed contact15835 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15835Leaf4 (by decide +kernel) (by decide +kernel)

def contact15835Leaf5 : List (Contact.Entry contact15835.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 540),
    (.basic (.pos (.cap 2)), 180),
    (.basic (.pos (.cap 3)), 40),
    (.basic (.pos (.cap 4)), 68),
    (.basic (.pos (.cap 5)), 108),
    (.basic (.pos (.cap 6)), 72),
    (.basic (.pos (.paircap 8 12)), 40),
    (.basic (.pos (.paircap 9 12)), 68),
    (.basic (.pos (.floor {2} [0, 3])), 144),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 63),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 40),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 68),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 68),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 32),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 40),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 72),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12, 14])), 40),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 68),
    (.basic (.pos (.contact 0 1)), 360),
    (.basic (.pos (.contact 0 3)), 136),
    (.basic (.pos (.contact 0 4)), 224),
    (.basic (.pos (.contact 0 5)), 20),
    (.basic (.pos (.contact 0 6)), 160),
    (.basic (.pos (.pair 2 6 (none : Option (Fin 15)))), 36),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 232),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 128),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 40),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 13])), 40),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 68),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 68),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 108),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 72),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 180),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 80),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 73),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 40),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 68),
    (.basic (.pos (.ge 0 13 1)), 540) ]

theorem contact15835Leaf5_closed : Contact.Closed contact15835 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15835Leaf5 (by decide +kernel) (by decide +kernel)

def contact15835Leaf6 : List (Contact.Entry contact15835.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 540),
    (.basic (.pos (.cap 2)), 180),
    (.basic (.pos (.cap 3)), 40),
    (.basic (.pos (.cap 4)), 68),
    (.basic (.pos (.cap 5)), 108),
    (.basic (.pos (.cap 6)), 72),
    (.basic (.pos (.paircap 8 12)), 40),
    (.basic (.pos (.paircap 9 12)), 68),
    (.basic (.pos (.floor {5} [0, 6])), 144),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 63),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 40),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 68),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8, 10])), 68),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 32),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 40),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 11])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 14])), 72),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 8, 10, 12, 14])), 40),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 14])), 68),
    (.basic (.pos (.contact 0 1)), 360),
    (.basic (.pos (.contact 0 3)), 280),
    (.basic (.pos (.contact 0 4)), 224),
    (.basic (.pos (.contact 0 5)), 20),
    (.basic (.pos (.contact 0 6)), 16),
    (.basic (.pos (.pair 2 6 (none : Option (Fin 15)))), 36),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 232),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 128),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 40),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 13])), 40),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 68),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 68),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 108),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 72),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 180),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 80),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 73),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 40),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 68),
    (.basic (.pos (.ge 0 13 2)), 540) ]

theorem contact15835Leaf6_closed : Contact.Closed contact15835 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15835Leaf6 (by decide +kernel) (by decide +kernel)

theorem contact15835_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (10, 1), (20, 1), (40, 1), (48, 1), (13, 1), (50, 1)] :=
  Contact.dead contact15835_plainE (by decide +kernel) (Contact.branch 0 13 0 (Contact.branch 0 14 0 contact15835Leaf0_closed (Contact.branch 0 14 1 contact15835Leaf1_closed (Contact.branch 0 14 2 contact15835Leaf2_closed contact15835Leaf3_closed))) (Contact.branch 0 13 1 contact15835Leaf4_closed (Contact.branch 0 13 2 contact15835Leaf5_closed contact15835Leaf6_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 10, 20, 40, 48, 13, 50]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
