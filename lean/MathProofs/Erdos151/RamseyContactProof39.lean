import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15817. A private group that is empty is not listed. -/
def contact15817 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 3, 4}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15817_nz : NeZero contact15817.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15817_plainE : contact15817.plainE := by
  decide +kernel

def contact15817Leaf0 : List (Contact.Entry contact15817.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 3)), 4),
    (.basic (.pos (.cap 4)), 8),
    (.basic (.pos (.cap 5)), 8),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 4),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 8),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 10),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 5),
    (.basic (.pos (.contact 0 1)), 20),
    (.basic (.pos (.contact 0 4)), 8),
    (.basic (.pos (.contact 0 6)), 8),
    (.basic (.pos (.nosilent 0 7 1 2)), 8),
    (.basic (.pos (.nosilent 0 8 1 3)), 20),
    (.basic (.pos (.sees 0 1 [2, 7, 9, 13])), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 4),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 4),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 13])), 8),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 8),
    (.basic (.pos (.sees 14 4 [5, 10, 12, 13])), 8),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 2),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.line 0 13 [0, 2, 4, 5, 9, 13] 1 (-5) (38), 8),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 4),
    (.basic (.pos (.le 0 13 0)), 44) ]

theorem contact15817Leaf0_closed : Contact.Closed contact15817 (.pos (.le 0 13 0) :: []) :=
  Contact.leaf contact15817Leaf0 (by decide +kernel) (by decide +kernel)

def contact15817Leaf1 : List (Contact.Entry contact15817.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 710),
    (.basic (.pos (.cap 2)), 10),
    (.basic (.pos (.cap 3)), 150),
    (.basic (.pos (.cap 4)), 260),
    (.basic (.pos (.cap 5)), 160),
    (.basic (.pos (.cap 6)), 10),
    (.basic (.pos (.paircap 9 12)), 10),
    (.basic (.pos (.paircap 10 11)), 10),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 10),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 150),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 10),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 10),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 250),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 190),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 10),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 15),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9, 13])), 150),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 10),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 28),
    (.basic (.pos (.floor {1, 3, 4, 5} [0, 2, 4, 5, 6, 9, 11, 12, 13])), 10),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 10, 11, 12, 14])), 10),
    (.basic (.pos (.contact 0 1)), 550),
    (.basic (.pos (.contact 0 2)), 420),
    (.basic (.pos (.contact 0 4)), 180),
    (.basic (.pos (.contact 0 5)), 240),
    (.basic (.pos (.contact 0 6)), 280),
    (.basic (.pos (.nosilent 0 7 1 2)), 700),
    (.basic (.pos (.nosilent 0 8 1 3)), 560),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 10),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 150),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 260),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 13])), 240),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 160),
    (.basic (.pos (.sees 6 0 [1, 7, 8])), 10),
    (.basic (.pos (.sees 14 4 [5, 10, 12, 13])), 150),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 110),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 100),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 110),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 135),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 112),
    (.basic (.pos (.ge 0 13 0)), 550) ]

theorem contact15817Leaf1_closed : Contact.Closed contact15817 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15817Leaf1 (by decide +kernel) (by decide +kernel)

def contact15817Leaf2 : List (Contact.Entry contact15817.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 300),
    (.basic (.pos (.cap 2)), 16),
    (.basic (.pos (.cap 3)), 124),
    (.basic (.pos (.cap 4)), 44),
    (.basic (.pos (.cap 6)), 82),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 124),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 8),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 8),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 8),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 44),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 80),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 69),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 122),
    (.basic (.pos (.contact 0 1)), 160),
    (.basic (.pos (.contact 0 2)), 216),
    (.basic (.pos (.contact 0 4)), 114),
    (.basic (.pos (.contact 0 5)), 86),
    (.basic (.pos (.nosilent 0 7 1 2)), 284),
    (.basic (.pos (.nosilent 0 8 1 3)), 176),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 82),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 166),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 8),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 8),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 124),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 44),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 13])), 44),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 82),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 82),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 60),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 44),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 13),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 2),
    (.basic (.pos (.ge 0 13 1)), 300) ]

theorem contact15817Leaf2_closed : Contact.Closed contact15817 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15817Leaf2 (by decide +kernel) (by decide +kernel)

def contact15817Leaf3 : List (Contact.Entry contact15817.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 300),
    (.basic (.pos (.cap 2)), 16),
    (.basic (.pos (.cap 3)), 124),
    (.basic (.pos (.cap 4)), 44),
    (.basic (.pos (.cap 6)), 82),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 124),
    (.basic (.pos (.floor {1, 2} [0, 2, 3])), 8),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 8),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 8),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 44),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 80),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 69),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 122),
    (.basic (.pos (.contact 0 1)), 160),
    (.basic (.pos (.contact 0 2)), 216),
    (.basic (.pos (.contact 0 4)), 114),
    (.basic (.pos (.contact 0 5)), 86),
    (.basic (.pos (.nosilent 0 7 1 2)), 284),
    (.basic (.pos (.nosilent 0 8 1 3)), 176),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 82),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 166),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 8),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 13])), 8),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 8),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 124),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 44),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 13])), 44),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 82),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 82),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 60),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 44),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 2),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 13),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 2),
    (.basic (.pos (.ge 0 13 2)), 300) ]

theorem contact15817Leaf3_closed : Contact.Closed contact15817 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15817Leaf3 (by decide +kernel) (by decide +kernel)

theorem contact15817_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (26, 1), (44, 1)] :=
  Contact.dead contact15817_plainE (by decide +kernel) (Contact.branch 0 13 0 contact15817Leaf0_closed (Contact.branch 0 13 1 contact15817Leaf1_closed (Contact.branch 0 13 2 contact15817Leaf2_closed contact15817Leaf3_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 26, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
