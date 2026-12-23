import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15853. A private group that is empty is not listed. -/
def contact15853 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 1, 5}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15853_nz : NeZero contact15853.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15853_plainE : contact15853.plainE := by
  decide +kernel

def contact15853Leaf0 : List (Contact.Entry contact15853.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 388),
    (.basic (.pos (.cap 2)), 36),
    (.basic (.pos (.cap 3)), 80),
    (.basic (.pos (.cap 4)), 208),
    (.basic (.pos (.cap 5)), 208),
    (.basic (.pos (.cap 6)), 36),
    (.basic (.pos (.paircap 9 12)), 24),
    (.basic (.pos (.paircap 10 11)), 24),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 55),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 55),
    (.basic (.pos (.floor {0, 1, 5} [0, 1, 2, 6, 7, 13])), 36),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 24),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5])), 24),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 9, 10])), 160),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 14])), 184),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10])), 24),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11, 12, 14])), 24),
    (.basic (.pos (.contact 0 1)), 352),
    (.basic (.pos (.contact 0 2)), 248),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 64),
    (.basic (.pos (.contact 0 5)), 64),
    (.basic (.pos (.contact 0 6)), 84),
    (.basic (.pos (.nosilent 0 7 1 2)), 352),
    (.basic (.pos (.pair 1 3 (none : Option (Fin 15)))), 56),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 184),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 184),
    (.basic (.pos (.sees 2 3 [4, 9, 11, 14])), 12),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 12),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13, 14])), 12),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 24),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13, 14])), 56),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 24),
    (.basic (.pos (.sees 4 1 [2, 7, 8, 13])), 184),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 24),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 13])), 184),
    (.basic (.pos (.sees 6 2 [3, 8, 9, 10])), 12),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 68),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 25),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 25),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 36),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 36),
    (.line 0 13 [0, 1, 2, 6, 7, 13] 0 (-1) (1), 352),
    (.line 0 14 [0, 4, 5, 6, 11, 12, 14] 0 (-1) (1), 180) ]

theorem contact15853Leaf0_closed : Contact.Closed contact15853 [] :=
  Contact.leaf contact15853Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15853_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (35, 1), (56, 1)] :=
  Contact.dead contact15853_plainE (by decide +kernel) contact15853Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 35, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
