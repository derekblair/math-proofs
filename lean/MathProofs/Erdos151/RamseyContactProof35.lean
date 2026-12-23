import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15813. A private group that is empty is not listed. -/
def contact15813 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 3, 5}, {1, 2, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15813_nz : NeZero contact15813.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15813_plainE : contact15813.plainE := by
  decide +kernel

def contact15813Leaf0 : List (Contact.Entry contact15813.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 796),
    (.basic (.pos (.cap 1)), 296),
    (.basic (.pos (.cap 2)), 32),
    (.basic (.pos (.cap 3)), 36),
    (.basic (.pos (.cap 4)), 364),
    (.basic (.pos (.cap 6)), 32),
    (.basic (.pos (.paircap 7 11)), 16),
    (.basic (.pos (.floor {0, 1} [0, 1, 2, 7])), 16),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 84),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 16),
    (.basic (.pos (.floor {2, 3} [0, 3, 4])), 384),
    (.basic (.pos (.floor {2, 5} [0, 3, 6])), 16),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 11),
    (.basic (.pos (.floor {0, 1, 2} [0, 1, 2, 3, 7, 8])), 16),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 280),
    (.basic (.pos (.floor {0, 3, 5} [0, 1, 4, 6, 11, 13])), 280),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 10, 14])), 12),
    (.basic (.pos (.floor {0, 1, 3, 5} [0, 1, 2, 4, 6, 7, 9, 11, 13])), 16),
    (.basic (.pos (.floor {1, 2, 4, 5} [0, 2, 3, 5, 6, 10, 12, 14])), 16),
    (.basic (.pos (.contact 0 1)), 168),
    (.basic (.pos (.contact 0 2)), 352),
    (.basic (.pos (.contact 0 3)), 64),
    (.basic (.pos (.contact 0 6)), 368),
    (.basic (.pos (.nosilent 0 7 1 2)), 468),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 16),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 744),
    (.basic (.pos (.sees 1 4 [5, 10, 12, 14])), 296),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 16),
    (.basic (.pos (.sees 3 1 [2, 7, 9, 14])), 20),
    (.basic (.pos (.sees 3 3 [4, 9, 11, 13])), 16),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 20),
    (.basic (.pos (.sees 4 0 [1, 7, 8, 13])), 68),
    (.basic (.pos (.sees 4 4 [5, 10, 12, 14])), 364),
    (.basic (.pos (.sees 6 0 [1, 7, 8, 13])), 16),
    (.basic (.pos (.sees 6 2 [3, 8, 10, 14])), 16),
    (.line 0 8 [0, 1, 3, 8] 1 (-2) (31), 232),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 100),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 4),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 100),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 5),
    (.line 0 13 [0, 1, 4, 6, 11, 13] 0 (-1) (1), 500),
    (.line 0 14 [0, 2, 3, 5, 10, 14] 1 (-5) (38), 4) ]

theorem contact15813Leaf0_closed : Contact.Closed contact15813 [] :=
  Contact.leaf contact15813Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15813_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (41, 1), (22, 1)] :=
  Contact.dead contact15813_plainE (by decide +kernel) contact15813Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 41, 22]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
