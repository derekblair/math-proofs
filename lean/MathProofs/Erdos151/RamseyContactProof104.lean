import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15882. A private group that is empty is not listed. -/
def contact15882 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 5}, {0, 2, 3}, {0, 2, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15882_nz : NeZero contact15882.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15882_plainE : contact15882.plainE := by
  decide +kernel

def contact15882Leaf0 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 2)), 12),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 11),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 11),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 1),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 1),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 1),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 6)), 16),
    (.basic (.pos (.sees 0 2 [3, 7, 10, 13, 14])), 8),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 8),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 8),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 12),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 4),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 12),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 1),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.basic (.pos (.le 0 7 0)), 44) ]

theorem contact15882Leaf0_closed : Contact.Closed contact15882 (.pos (.le 0 7 0) :: (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: []))) :=
  Contact.leaf contact15882Leaf0 (by decide +kernel) (by decide +kernel)

def contact15882Leaf1 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 2)), 12),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 12),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 11),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 1),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 1),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 1),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 6)), 16),
    (.basic (.pos (.sees 0 2 [3, 7, 10, 13, 14])), 8),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 8),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 8),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 12),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 4),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 12),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 3),
    (.basic (.pos (.ge 0 7 0)), 4),
    (.basic (.pos (.le 0 8 0)), 44) ]

theorem contact15882Leaf1_closed : Contact.Closed contact15882 (.pos (.le 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: []))))) :=
  Contact.leaf contact15882Leaf1 (by decide +kernel) (by decide +kernel)

def contact15882Leaf2 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 1),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 11),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 11),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 11),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 2)), 16),
    (.basic (.pos (.sees 0 2 [3, 7, 10, 13, 14])), 8),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 8),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 8),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 12),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 1),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 7 0)), 12),
    (.basic (.pos (.ge 0 8 0)), 12) ]

theorem contact15882Leaf2_closed : Contact.Closed contact15882 (.pos (.le 0 8 1) :: (.pos (.ge 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: [])))))) :=
  Contact.leaf contact15882Leaf2 (by decide +kernel) (by decide +kernel)

def contact15882Leaf3 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 1),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 11),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 9),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 11),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 2)), 16),
    (.basic (.pos (.contact 0 4)), 8),
    (.basic (.pos (.sees 0 2 [3, 7, 10, 13, 14])), 8),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 8),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 12),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 7 0)), 12),
    (.basic (.pos (.ge 0 8 1)), 20) ]

theorem contact15882Leaf3_closed : Contact.Closed contact15882 (.pos (.le 0 8 2) :: (.pos (.ge 0 8 1) :: (.pos (.ge 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: []))))))) :=
  Contact.leaf contact15882Leaf3 (by decide +kernel) (by decide +kernel)

def contact15882Leaf4 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 32),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 16),
    (.basic (.pos (.floor {1} [0, 2])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 4),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 15),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 12),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 15),
    (.basic (.pos (.contact 0 1)), 32),
    (.basic (.pos (.contact 0 2)), 20),
    (.basic (.pos (.contact 0 4)), 12),
    (.basic (.pos (.sees 0 2 [3, 7, 10, 13, 14])), 12),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 12),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 16),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 16),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 4),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 7 0)), 16),
    (.basic (.pos (.ge 0 8 2)), 28) ]

theorem contact15882Leaf4_closed : Contact.Closed contact15882 (.pos (.ge 0 8 2) :: (.pos (.ge 0 8 1) :: (.pos (.ge 0 8 0) :: (.pos (.le 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: []))))))) :=
  Contact.leaf contact15882Leaf4 (by decide +kernel) (by decide +kernel)

def contact15882Leaf5 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 24),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 12),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 1),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 1),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 9),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 11),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 11),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 2)), 16),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 8),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 8),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 12),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 3),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 3),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 3),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 1),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 7 1)), 20) ]

theorem contact15882Leaf5_closed : Contact.Closed contact15882 (.pos (.le 0 7 2) :: (.pos (.ge 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: []))))) :=
  Contact.leaf contact15882Leaf5 (by decide +kernel) (by decide +kernel)

def contact15882Leaf6 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 32),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 16),
    (.basic (.pos (.floor {1} [0, 2])), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 4),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 12),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 15),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 15),
    (.basic (.pos (.contact 0 1)), 32),
    (.basic (.pos (.contact 0 2)), 20),
    (.basic (.pos (.contact 0 3)), 12),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 12),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 12),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 16),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 16),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 4),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 4),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 1),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 7 2)), 28) ]

theorem contact15882Leaf6_closed : Contact.Closed contact15882 (.pos (.ge 0 7 2) :: (.pos (.ge 0 7 1) :: (.pos (.ge 0 7 0) :: (.pos (.le 0 14 0) :: (.pos (.le 0 13 0) :: []))))) :=
  Contact.leaf contact15882Leaf6 (by decide +kernel) (by decide +kernel)

def contact15882Leaf7 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 4} [0, 2, 5, 9])), 2),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 2),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 10])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 11])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12])), 1),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 3)), 3),
    (.basic (.pos (.contact 0 5)), 1),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 4),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 1),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 14 0)), 8) ]

theorem contact15882Leaf7_closed : Contact.Closed contact15882 (.pos (.le 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: []))) :=
  Contact.leaf contact15882Leaf7 (by decide +kernel) (by decide +kernel)

def contact15882Leaf8 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 7])), 2),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 2),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 10])), 1),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 11])), 4),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12])), 3),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 3)), 1),
    (.basic (.pos (.contact 0 5)), 3),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 4),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 1),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 14 1)), 8) ]

theorem contact15882Leaf8_closed : Contact.Closed contact15882 (.pos (.le 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15882Leaf8 (by decide +kernel) (by decide +kernel)

def contact15882Leaf9 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 60),
    (.basic (.pos (.cap 2)), 12),
    (.basic (.pos (.cap 6)), 28),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 5),
    (.basic (.pos (.floor {2, 5} [0, 3, 6, 10])), 20),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 25),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 20),
    (.basic (.pos (.contact 0 1)), 60),
    (.basic (.pos (.contact 0 2)), 36),
    (.basic (.pos (.contact 0 3)), 20),
    (.basic (.pos (.contact 0 5)), 20),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.sees 0 3 [4, 8, 11, 13])), 20),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 12),
    (.basic (.pos (.sees 2 5 [6, 10, 11, 12])), 12),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 28),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 9])), 28),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 12),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 7),
    (.line 0 9 [0, 2, 5, 9] 1 (-4) (26), 12),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 8),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 3),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 8),
    (.basic (.pos (.ge 0 14 2)), 60) ]

theorem contact15882Leaf9_closed : Contact.Closed contact15882 (.pos (.ge 0 14 2) :: (.pos (.ge 0 14 1) :: (.pos (.ge 0 14 0) :: (.pos (.le 0 13 0) :: [])))) :=
  Contact.leaf contact15882Leaf9 (by decide +kernel) (by decide +kernel)

def contact15882Leaf10 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 2),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 2),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 10])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 11])), 1),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12])), 4),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 3)), 3),
    (.basic (.pos (.contact 0 4)), 1),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 4),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 1),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 13 0)), 8) ]

theorem contact15882Leaf10_closed : Contact.Closed contact15882 (.pos (.le 0 13 1) :: (.pos (.ge 0 13 0) :: [])) :=
  Contact.leaf contact15882Leaf10 (by decide +kernel) (by decide +kernel)

def contact15882Leaf11 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 2),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 2),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 10])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 11])), 1),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12])), 4),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 3)), 3),
    (.basic (.pos (.contact 0 4)), 1),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 4),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 1),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 13 1)), 8) ]

theorem contact15882Leaf11_closed : Contact.Closed contact15882 (.pos (.le 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15882Leaf11 (by decide +kernel) (by decide +kernel)

def contact15882Leaf12 : List (Contact.Entry contact15882.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 8),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 6)), 4),
    (.basic (.pos (.floor {1, 3} [0, 2, 4, 8])), 2),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 2),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 7, 10])), 3),
    (.basic (.pos (.floor {1, 3, 5} [0, 2, 4, 6, 8, 11])), 1),
    (.basic (.pos (.floor {1, 4, 5} [0, 2, 5, 6, 9, 12])), 4),
    (.basic (.pos (.contact 0 1)), 8),
    (.basic (.pos (.contact 0 3)), 3),
    (.basic (.pos (.contact 0 4)), 1),
    (.basic (.pos (.sees 0 4 [5, 9, 12, 14])), 4),
    (.basic (.pos (.sees 2 0 [1, 13, 14])), 4),
    (.basic (.pos (.sees 6 0 [1, 13, 14])), 4),
    (.line 0 7 [0, 2, 3, 7] 1 (-4) (26), 1),
    (.line 0 8 [0, 2, 4, 8] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 6, 10] 1 (-4) (26), 1),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 1),
    (.basic (.pos (.ge 0 13 2)), 8) ]

theorem contact15882Leaf12_closed : Contact.Closed contact15882 (.pos (.ge 0 13 2) :: (.pos (.ge 0 13 1) :: (.pos (.ge 0 13 0) :: []))) :=
  Contact.leaf contact15882Leaf12 (by decide +kernel) (by decide +kernel)

theorem contact15882_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (6, 1), (10, 1), (18, 1), (36, 1), (40, 1), (48, 1), (13, 1), (21, 1)] :=
  Contact.dead contact15882_plainE (by decide +kernel) (Contact.branch 0 13 0 (Contact.branch 0 14 0 (Contact.branch 0 7 0 contact15882Leaf0_closed (Contact.branch 0 7 1 (Contact.branch 0 8 0 contact15882Leaf1_closed (Contact.branch 0 8 1 contact15882Leaf2_closed (Contact.branch 0 8 2 contact15882Leaf3_closed contact15882Leaf4_closed))) (Contact.branch 0 7 2 contact15882Leaf5_closed contact15882Leaf6_closed))) (Contact.branch 0 14 1 contact15882Leaf7_closed (Contact.branch 0 14 2 contact15882Leaf8_closed contact15882Leaf9_closed))) (Contact.branch 0 13 1 contact15882Leaf10_closed (Contact.branch 0 13 2 contact15882Leaf11_closed contact15882Leaf12_closed)))
    (ms := [0, 1, 2, 4, 8, 16, 32, 6, 10, 18, 36, 40, 48, 13, 21]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
