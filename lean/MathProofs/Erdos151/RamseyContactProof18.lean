import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15796. A private group that is empty is not listed. -/
def contact15796 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {2, 4, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15796_nz : NeZero contact15796.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15796_plainE : contact15796.plainE := by
  decide +kernel

def contact15796Leaf0 : List (Contact.Entry contact15796.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 864),
    (.basic (.pos (.cap 2)), 264),
    (.basic (.pos (.cap 3)), 128),
    (.basic (.pos (.cap 4)), 112),
    (.basic (.pos (.cap 5)), 224),
    (.basic (.pos (.cap 6)), 156),
    (.basic (.pos (.paircap 5 11)), 44),
    (.basic (.pos (.paircap 10 12)), 112),
    (.basic (.pos (.floor {5} [0, 6])), 28),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 44),
    (.basic (.pos (.floor {0, 5} [0, 1, 6])), 44),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 130),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 269),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 112),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 44),
    (.basic (.pos (.floor {3, 4} [0, 4, 5])), 112),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 84),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 84),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 68),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 12, 14])), 112),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14])), 112),
    (.basic (.pos (.contact 0 1)), 512),
    (.basic (.pos (.contact 0 6)), 264),
    (.basic (.pos (.nosilent 0 7 1 2)), 240),
    (.basic (.pos (.nosilent 0 8 1 3)), 352),
    (.basic (.pos (.sees 0 2 [3, 8, 11, 13])), 384),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 14])), 288),
    (.basic (.pos (.sees 0 4 [5, 10, 13, 14])), 220),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13, 14])), 132),
    (.basic (.pos (.sees 2 2 [3, 8, 11, 13])), 112),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13, 14])), 152),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 10])), 44),
    (.basic (.pos (.sees 3 4 [5, 10, 13, 14])), 16),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 112),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 224),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 112),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 10])), 44),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 180),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 50),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 39),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 16),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 44),
    (.line 0 13 [0, 3, 5, 6, 11, 13] 1 (-5) (38), 156),
    (.basic (.pos (.le 0 13 0)), 920) ]

theorem contact15796Leaf0_closed : Contact.Closed contact15796 (.pos (.le 0 13 0) :: []) :=
  Contact.leaf contact15796Leaf0 (by decide +kernel) (by decide +kernel)

def contact15796Leaf1 : List (Contact.Entry contact15796.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 68),
    (.basic (.pos (.cap 2)), 24),
    (.basic (.pos (.cap 3)), 8),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.cap 5)), 8),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.paircap 5 12)), 8),
    (.basic (.pos (.paircap 10 12)), 8),
    (.basic (.pos (.floor {4} [0, 5])), 16),
    (.basic (.pos (.floor {5} [0, 6])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 15),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 12),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 12),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 8),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 8),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 8),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 12, 14])), 8),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14])), 8),
    (.basic (.pos (.contact 0 1)), 44),
    (.basic (.pos (.contact 0 3)), 32),
    (.basic (.pos (.contact 0 6)), 32),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.nosilent 0 8 1 3)), 60),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 14])), 32),
    (.basic (.pos (.sees 0 4 [5, 10, 13, 14])), 20),
    (.basic (.pos (.sees 2 2 [3, 8, 11, 13])), 8),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13, 14])), 16),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 12),
    (.basic (.pos (.sees 6 4 [5, 10, 13, 14])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 16),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 12),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 4),
    (.basic (.pos (.ge 0 13 0)), 40) ]

theorem contact15796Leaf1_closed : Contact.Closed contact15796 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15796Leaf1 (by decide +kernel) (by decide +kernel)

def contact15796Leaf2 : List (Contact.Entry contact15796.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 76),
    (.basic (.pos (.cap 1)), 4),
    (.basic (.pos (.cap 2)), 26),
    (.basic (.pos (.cap 3)), 6),
    (.basic (.pos (.cap 4)), 10),
    (.basic (.pos (.cap 5)), 10),
    (.basic (.pos (.cap 6)), 14),
    (.basic (.pos (.paircap 5 12)), 10),
    (.basic (.pos (.paircap 10 12)), 10),
    (.basic (.pos (.floor {4} [0, 5])), 14),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 4),
    (.basic (.pos (.floor {0, 4} [0, 1, 5])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 15),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 6),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 14),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 6),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 4),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10])), 4),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 9])), 6),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10])), 6),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 12, 14])), 10),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 11, 12, 13, 14])), 6),
    (.basic (.pos (.contact 0 1)), 42),
    (.basic (.pos (.contact 0 3)), 36),
    (.basic (.pos (.contact 0 5)), 22),
    (.basic (.pos (.contact 0 6)), 38),
    (.basic (.pos (.nosilent 0 7 1 2)), 14),
    (.basic (.pos (.nosilent 0 8 1 3)), 66),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 4),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 14])), 36),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 13, 14])), 4),
    (.basic (.pos (.sees 2 2 [3, 8, 11, 13])), 10),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13, 14])), 16),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 6),
    (.basic (.pos (.sees 4 2 [3, 8, 11, 13])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 6),
    (.basic (.pos (.sees 5 2 [3, 8, 11, 13])), 4),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 14),
    (.basic (.pos (.sees 6 4 [5, 10, 13, 14])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 16),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 10),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 14),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 4),
    (.line 0 14 [0, 4, 5, 6, 12, 14] 1 (-5) (38), 4),
    (.basic (.pos (.ge 0 13 1)), 70) ]

theorem contact15796Leaf2_closed : Contact.Closed contact15796 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15796Leaf2 (by decide +kernel) (by decide +kernel)

def contact15796Leaf3 : List (Contact.Entry contact15796.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 200),
    (.basic (.pos (.cap 1)), 12),
    (.basic (.pos (.cap 2)), 64),
    (.basic (.pos (.cap 4)), 12),
    (.basic (.pos (.cap 5)), 12),
    (.basic (.pos (.cap 6)), 40),
    (.basic (.pos (.paircap 5 12)), 12),
    (.basic (.pos (.paircap 10 12)), 12),
    (.basic (.pos (.floor {4} [0, 5])), 52),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 52),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 12),
    (.basic (.pos (.floor {0, 4} [0, 1, 5])), 12),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 32),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 30),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 10])), 21),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 40),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 12),
    (.basic (.pos (.floor {0, 1, 4} [0, 1, 2, 5, 7, 10])), 12),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 9, 12])), 20),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 10, 12, 14])), 12),
    (.basic (.pos (.contact 0 1)), 112),
    (.basic (.pos (.contact 0 3)), 116),
    (.basic (.pos (.contact 0 5)), 60),
    (.basic (.pos (.contact 0 6)), 108),
    (.basic (.pos (.nosilent 0 7 1 2)), 124),
    (.basic (.pos (.nosilent 0 8 1 3)), 188),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 12),
    (.basic (.pos (.sees 0 3 [4, 9, 12, 14])), 116),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 13, 14])), 12),
    (.basic (.pos (.sees 2 2 [3, 8, 11, 13])), 32),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13, 14])), 32),
    (.basic (.pos (.sees 4 2 [3, 8, 11, 13])), 12),
    (.basic (.pos (.sees 5 2 [3, 8, 11, 13])), 12),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 40),
    (.basic (.pos (.sees 6 4 [5, 10, 13, 14])), 28),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 2),
    (.line 0 10 [0, 2, 5, 10] 1 (-4) (26), 31),
    (.line 0 11 [0, 3, 6, 11] 1 (-4) (26), 40),
    (.line 0 12 [0, 4, 6, 12] 1 (-4) (26), 8),
    (.line 0 14 [0, 4, 5, 6, 12, 14] 1 (-5) (38), 12),
    (.basic (.pos (.ge 0 13 2)), 200) ]

theorem contact15796Leaf3_closed : Contact.Closed contact15796 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15796Leaf3 (by decide +kernel) (by decide +kernel)

theorem contact15796_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (18, 1), (36, 1), (40, 1), (52, 1), (56, 1)] :=
  Contact.dead contact15796_plainE (by decide +kernel) (Contact.branch 0 13 0 contact15796Leaf0_closed (Contact.branch 0 13 1 contact15796Leaf1_closed (Contact.branch 0 13 2 contact15796Leaf2_closed contact15796Leaf3_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 18, 36, 40, 52, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
