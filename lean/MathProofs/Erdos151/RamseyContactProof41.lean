import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15819. A private group that is empty is not listed. -/
def contact15819 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 4, 5}, {2, 3, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15819_nz : NeZero contact15819.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15819_plainE : contact15819.plainE := by
  decide +kernel

def contact15819Leaf0 : List (Contact.Entry contact15819.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 52),
    (.basic (.pos (.cap 2)), 16),
    (.basic (.pos (.cap 3)), 16),
    (.basic (.pos (.cap 6)), 20),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 16),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 11),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 11),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 12),
    (.basic (.pos (.contact 0 1)), 20),
    (.basic (.pos (.contact 0 2)), 20),
    (.basic (.pos (.contact 0 3)), 20),
    (.basic (.pos (.contact 0 6)), 32),
    (.basic (.pos (.nosilent 0 7 1 2)), 36),
    (.basic (.pos (.nosilent 0 8 1 3)), 36),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 20),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 13])), 16),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 16),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 16),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 20),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 20),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 5),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 4),
    (.line 0 13 [0, 2, 5, 6, 12, 13] 1 (-5) (38), 16),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 4),
    (.basic (.pos (.le 0 13 0)), 60) ]

theorem contact15819Leaf0_closed : Contact.Closed contact15819 (.pos (.le 0 13 0) :: []) :=
  Contact.leaf contact15819Leaf0 (by decide +kernel) (by decide +kernel)

def contact15819Leaf1 : List (Contact.Entry contact15819.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 188),
    (.basic (.pos (.cap 2)), 48),
    (.basic (.pos (.cap 3)), 64),
    (.basic (.pos (.cap 6)), 76),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 48),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 64),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 9])), 29),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 33),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 12, 13])), 48),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 52),
    (.basic (.pos (.contact 0 1)), 76),
    (.basic (.pos (.contact 0 2)), 92),
    (.basic (.pos (.contact 0 3)), 60),
    (.basic (.pos (.contact 0 5)), 48),
    (.basic (.pos (.contact 0 6)), 112),
    (.basic (.pos (.nosilent 0 7 1 2)), 140),
    (.basic (.pos (.nosilent 0 8 1 3)), 124),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 76),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 64),
    (.basic (.pos (.sees 2 2 [3, 8, 10, 14])), 48),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 64),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 76),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 76),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 19),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 31),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 12),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 28),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 12),
    (.basic (.pos (.ge 0 13 0)), 140) ]

theorem contact15819Leaf1_closed : Contact.Closed contact15819 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15819Leaf1 (by decide +kernel) (by decide +kernel)

def contact15819Leaf2 : List (Contact.Entry contact15819.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 124),
    (.basic (.pos (.cap 3)), 60),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 6)), 48),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 28),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 28),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 29),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 16),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 56),
    (.basic (.pos (.contact 0 1)), 64),
    (.basic (.pos (.contact 0 2)), 108),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.contact 0 6)), 60),
    (.basic (.pos (.nosilent 0 7 1 2)), 124),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 48),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 44),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 60),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 16),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 48),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 48),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 16),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 32),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 16),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 16),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 19),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 4),
    (.basic (.pos (.ge 0 13 1)), 124) ]

theorem contact15819Leaf2_closed : Contact.Closed contact15819 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15819Leaf2 (by decide +kernel) (by decide +kernel)

def contact15819Leaf3 : List (Contact.Entry contact15819.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 124),
    (.basic (.pos (.cap 3)), 60),
    (.basic (.pos (.cap 4)), 16),
    (.basic (.pos (.cap 6)), 48),
    (.basic (.pos (.paircap 8 12)), 60),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 28),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 28),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 29),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 16),
    (.basic (.pos (.floor {2, 3, 5} [0, 3, 4, 6, 11, 14])), 56),
    (.basic (.pos (.contact 0 1)), 64),
    (.basic (.pos (.contact 0 2)), 108),
    (.basic (.pos (.contact 0 3)), 4),
    (.basic (.pos (.contact 0 5)), 16),
    (.basic (.pos (.contact 0 6)), 60),
    (.basic (.pos (.nosilent 0 7 1 2)), 124),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 48),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 44),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 13])), 60),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 16),
    (.basic (.pos (.sees 6 1 [2, 7, 9, 13])), 48),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 48),
    (.basic (.pos (.sees 12 2 [3, 8, 10, 14])), 60),
    (.basic (.pos (.sees 13 3 [4, 9, 11, 14])), 16),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 32),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 16),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 16),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 19),
    (.line 0 14 [0, 3, 4, 6, 11, 14] 1 (-5) (38), 4),
    (.basic (.pos (.ge 0 13 2)), 124) ]

theorem contact15819Leaf3_closed : Contact.Closed contact15819 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15819Leaf3 (by decide +kernel) (by decide +kernel)

theorem contact15819_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (50, 1), (44, 1)] :=
  Contact.dead contact15819_plainE (by decide +kernel) (Contact.branch 0 13 0 contact15819Leaf0_closed (Contact.branch 0 13 1 contact15819Leaf1_closed (Contact.branch 0 13 2 contact15819Leaf2_closed contact15819Leaf3_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 50, 44]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
